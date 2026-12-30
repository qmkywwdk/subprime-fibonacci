import Subprime

/- Stage 0 foundation: connect the computational C to its mathematical
   meaning, plus the mod-3 blocking lemma. Pure Lean, no Mathlib. -/

def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

/-- The trial-division result always divides n. -/
theorem aux_dvd (n : Nat) : ∀ fuel d : Nat, subprimeAux n fuel d ∣ n
  | 0, _ => Nat.dvd_refl n
  | fuel + 1, d => by
      unfold subprimeAux
      split
      · exact Nat.dvd_refl n
      · split
        · rename_i hmod
          have hd : d ∣ n := Nat.dvd_of_mod_eq_zero (by
            have : (n % d == 0) = true := hmod
            simp at this; exact this)
          exact Nat.div_dvd_of_dvd hd
        · exact aux_dvd n fuel (d + 1)

theorem C_dvd (n : Nat) : C n ∣ n := by
  unfold C
  split
  · exact Nat.dvd_refl n
  · exact aux_dvd n n 2

theorem C_le (n : Nat) : C n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_refl 0
  · exact Nat.le_of_dvd hn (C_dvd n)

/-- If no d with 2 ≤ d, d*d ≤ n divides n, trial division returns n,
    provided fuel is large enough to reach past sqrt n. -/
theorem aux_eq_of_no_divisor (n : Nat)
    (h : ∀ d : Nat, 2 ≤ d → d * d ≤ n → ¬ d ∣ n) :
    ∀ fuel d : Nat, 2 ≤ d → n ≤ d + fuel → subprimeAux n fuel d = n
  | 0, d, _, hfuel => rfl
  | fuel + 1, d, hd, hfuel => by
      unfold subprimeAux
      split
      · rfl
      · rename_i hsq
        split
        · rename_i hmod
          exfalso
          have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by
            have : (n % d == 0) = true := hmod
            simp at this; exact this)
          exact h d hd (Nat.le_of_not_gt hsq) hdvd
        · exact aux_eq_of_no_divisor n h fuel (d + 1) (by omega) (by omega)

theorem C_eq_self_of_prime {n : Nat} (hn : Prime n) : C n = n := by
  have hn2 : 2 ≤ n := hn.1
  unfold C
  have h2 : ¬ n < 2 := by omega
  rw [if_neg h2]
  refine aux_eq_of_no_divisor n ?_ n 2 (by omega) (by omega)
  intro d hd hsq hdvd
  rcases hn.2 d hdvd with rfl | rfl
  · omega
  · have hmul : d * 2 ≤ d * d := Nat.mul_le_mul_left d hn2
    omega

/-- Even n ≥ 4: least prime factor is 2. -/
theorem C_eq_half {n : Nat} (hn : 4 ≤ n) (heven : n % 2 = 0) : C n = n / 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  unfold C
  rw [if_neg (by omega)]
  unfold subprimeAux
  rw [if_neg (by omega)]
  have : ((m + 1) % 2 == 0) = true := by simp [heven]
  rw [if_pos this]

/-- Odd multiple of 3, at least 9: least prime factor is 3. -/
theorem C_eq_div_three {n : Nat} (hn : 9 ≤ n) (hodd : n % 2 = 1)
    (h3 : n % 3 = 0) : C n = n / 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold C
  rw [if_neg (by omega)]
  unfold subprimeAux
  rw [if_neg (by omega)]
  have h2 : ¬ ((m + 2) % 2 == 0) = true := by simp [hodd]
  rw [if_neg h2]
  unfold subprimeAux
  rw [if_neg (by omega)]
  have h3' : ((m + 2) % 3 == 0) = true := by simp [h3]
  rw [if_pos h3']

/-- Mod-3 blocking: if s odd, t even, neither divisible by 3, and s + t
    is a prime > 3, then the next term is (s + 2t) / 3 — double prime
    growth is impossible. -/
theorem mod3_blocking {s t : Nat} (hs : s % 2 = 1) (ht : t % 2 = 0)
    (hs3 : s % 3 ≠ 0) (ht3 : t % 3 ≠ 0)
    (hprime : Prime (s + t)) (hgt : 3 < s + t) :
    C (t + (s + t)) = (s + 2 * t) / 3 := by
  have hsum3 : (s + t) % 3 ≠ 0 := by
    intro h
    have hdvd : 3 ∣ s + t := Nat.dvd_of_mod_eq_zero h
    rcases hprime.2 3 hdvd with h1 | h2 <;> omega
  have hst : s % 3 = t % 3 := by
    have h1 : s % 3 = 1 ∨ s % 3 = 2 := by omega
    have h2 : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [Nat.add_mod, h1, h2] at hsum3 ⊢ <;> omega
  have htarget : t + (s + t) = s + 2 * t := by omega
  rw [htarget]
  apply C_eq_div_three
  · -- s + 2t ≥ 9: s odd ≥ 1, t even, s+t > 3, s+2t divisible by 3 and odd
    have hodd : (s + 2 * t) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [hs]
    have h3 : (s + 2 * t) % 3 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, hst]; omega
    omega
  · rw [Nat.add_mod, Nat.mul_mod]; simp [hs]
  · rw [Nat.add_mod, Nat.mul_mod, hst]; omega

/-- Common divisors propagate backwards: any d dividing y and C(x+y)
    also divides x. (Coprimality of consecutive terms is preserved.) -/
theorem dvd_prev {d x y : Nat} (hy : d ∣ y) (hc : d ∣ C (x + y)) : d ∣ x := by
  have hsum : d ∣ x + y := Nat.dvd_trans hc (C_dvd (x + y))
  obtain ⟨a, ha⟩ := hsum
  obtain ⟨b, hb⟩ := hy
  refine ⟨a - b, ?_⟩
  have hle : d * b ≤ d * a := by rw [← hb, ← ha]; omega
  rw [Nat.mul_sub]
  omega

#print axioms mod3_blocking
#print axioms C_eq_self_of_prime

/-- Run interior: two odds whose sum has exactly one factor of 2
    average out, and the result does not exceed the max. -/
theorem run_average {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h4 : (x + y) % 4 = 2) (hge : 6 ≤ x + y) :
    C (x + y) = (x + y) / 2 ∧ (x + y) / 2 ≤ max x y := by
  constructor
  · apply C_eq_half
    · omega
    · omega
  · have h : x + y ≤ 2 * max x y := by omega
    exact Nat.div_le_of_le_mul h
