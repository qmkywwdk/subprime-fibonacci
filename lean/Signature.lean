import Basic
/- Signature uniqueness, core determinant argument.

   Two cycles t, u with the same signature s satisfy
     s (i+2) * t (i+2) = t i + t (i+1)   (and same for u).
   The Casorati determinant D i = t i * u (i+1) - t (i+1) * u i
   satisfies s (i+2) * D (i+1) = - D i.  Iterating over one period,
   (product of signature) * D = ± D; since some signature value is
   at least 2 (the divisor 2 at each even term), D = 0: adjacent
   terms of the two cycles are proportional. -/

def Ddet (t u : Nat → Nat) (i : Nat) : Int :=
  (t i : Int) * (u (i + 1) : Int) - (t (i + 1) : Int) * (u i : Int)

theorem Ddet_step {t u s : Nat → Nat} {i : Nat}
    (ht : s (i + 2) * t (i + 2) = t i + t (i + 1))
    (hu : s (i + 2) * u (i + 2) = u i + u (i + 1)) :
    (s (i + 2) : Int) * Ddet t u (i + 1) = - Ddet t u i := by
  have ht' : (s (i + 2) : Int) * (t (i + 2) : Int)
      = (t i : Int) + (t (i + 1) : Int) := by exact_mod_cast ht
  have hu' : (s (i + 2) : Int) * (u (i + 2) : Int)
      = (u i : Int) + (u (i + 1) : Int) := by exact_mod_cast hu
  unfold Ddet
  have key : (s (i + 2) : Int)
      * ((t (i + 1) : Int) * (u (i + 1 + 1) : Int)
         - (t (i + 1 + 1) : Int) * (u (i + 1) : Int))
      = (t (i + 1) : Int) * ((s (i + 2) : Int) * (u (i + 2) : Int))
        - ((s (i + 2) : Int) * (t (i + 2) : Int)) * (u (i + 1) : Int) := by
    rw [Int.mul_sub]; congr 1 <;> ac_rfl
  rw [key, ht', hu', Int.mul_add, Int.add_mul]
  omega

/-- Product of signature values over a window. -/
def sigProd (s : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => sigProd s i m * s (i + 2 + m)

theorem Ddet_iter {t u s : Nat → Nat}
    (ht : ∀ i, s (i + 2) * t (i + 2) = t i + t (i + 1))
    (hu : ∀ i, s (i + 2) * u (i + 2) = u i + u (i + 1))
    (i m : Nat) :
    (sigProd s i m : Int) * Ddet t u (i + m)
      = (-1 : Int) ^ m * Ddet t u i := by
  induction m with
  | zero => simp [sigProd]
  | succ m ih =>
    have step := Ddet_step (t := t) (u := u) (s := s) (i := i + m)
      (ht (i + m)) (hu (i + m))
    have e1 : i + m + 2 = i + 2 + m := by omega
    have e2 : i + (m + 1) = i + m + 1 := by omega
    rw [e2]
    show ((sigProd s i m * s (i + 2 + m) : Nat) : Int) * Ddet t u (i + m + 1)
        = (-1 : Int) ^ (m + 1) * Ddet t u i
    have hcast : ((sigProd s i m * s (i + 2 + m) : Nat) : Int)
        = (sigProd s i m : Int) * (s (i + 2 + m) : Int) := by
      exact_mod_cast rfl
    rw [hcast, Int.mul_assoc, ← e1, step]
    calc (sigProd s i m : Int) * (-Ddet t u (i + m))
        = - ((sigProd s i m : Int) * Ddet t u (i + m)) := by
          rw [Int.mul_neg]
      _ = - ((-1 : Int) ^ m * Ddet t u i) := by rw [ih]
      _ = (-1 : Int) ^ (m + 1) * Ddet t u i := by
          have hpow : (-1 : Int) ^ (m + 1) = - (-1 : Int) ^ m := by rw [Int.pow_succ']; simp
          rw [hpow, Int.neg_mul]

/-- If the determinant is periodic with period m and the signature
    product over one period is at least 2, the determinant vanishes:
    the two cycles are proportional at every adjacent pair. -/
theorem Ddet_eq_zero {t u s : Nat → Nat} {i m : Nat}
    (ht : ∀ i, s (i + 2) * t (i + 2) = t i + t (i + 1))
    (hu : ∀ i, s (i + 2) * u (i + 2) = u i + u (i + 1))
    (hper : Ddet t u (i + m) = Ddet t u i)
    (hprod : 2 ≤ sigProd s i m) :
    Ddet t u i = 0 := by
  have h := Ddet_iter ht hu i m
  rw [hper] at h
  have habs : (sigProd s i m) * (Ddet t u i).natAbs
      = (Ddet t u i).natAbs := by
    have h1 := congrArg Int.natAbs h
    simp [Int.natAbs_mul, Int.natAbs_pow] at h1
    exact h1
  by_cases hne : Ddet t u i = 0
  · exact hne
  · exfalso
    have hpos : 0 < (Ddet t u i).natAbs := Int.natAbs_pos.mpr hne
    have hlt : (Ddet t u i).natAbs
        < sigProd s i m * (Ddet t u i).natAbs := by
      have h2 : 1 * (Ddet t u i).natAbs
          < sigProd s i m * (Ddet t u i).natAbs :=
        (Nat.mul_lt_mul_right hpos).mpr hprod
      simpa using h2
    omega

#print axioms Ddet_eq_zero

/-- Cross equality propagates from adjacent proportionality. -/
theorem cross_all {t u : Nat → Nat}
    (ht : ∀ i, 0 < t i) (hD : ∀ i, Ddet t u i = 0) (j : Nat) :
    t 0 * u j = u 0 * t j := by
  induction j with
  | zero => rw [Nat.mul_comm]
  | succ j ih =>
    have hDj : t j * u (j + 1) = t (j + 1) * u j := by
      have h := hD j
      unfold Ddet at h
      have h' : (t j : Int) * (u (j + 1) : Int)
          = (t (j + 1) : Int) * (u j : Int) := by omega
      exact_mod_cast h'
    apply Nat.eq_of_mul_eq_mul_left (ht j)
    calc t j * (t 0 * u (j + 1)) = t 0 * (t j * u (j + 1)) := by ac_rfl
      _ = t 0 * (t (j + 1) * u j) := by rw [hDj]
      _ = t (j + 1) * (t 0 * u j) := by ac_rfl
      _ = t (j + 1) * (u 0 * t j) := by rw [ih]
      _ = t j * (u 0 * t (j + 1)) := by ac_rfl

/-- Distinct primes (custom Prime from Basic) are coprime. -/
theorem coprime_of_prime_ne {p q : Nat} (hp : Prime p) (hq : Prime q)
    (hne : p ≠ q) : Nat.Coprime p q := by
  unfold Nat.Coprime
  have hdvd : Nat.gcd p q ∣ p := Nat.gcd_dvd_left p q
  rcases hp.2 _ hdvd with h1 | h2
  · exact h1
  · exfalso
    have : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    rcases hq.2 _ this with h3 | h4
    · have := hp.1; omega
    · exact hne h4

/-- Proportional cycles with a common signature-1 index (both terms
    prime there) are equal at that index; with cross_all everywhere. -/
theorem equal_at_prime {t u : Nat → Nat} {a b : Nat}
    (ht : ∀ i, 0 < t i) (hu : ∀ i, 0 < u i)
    (hD : ∀ i, Ddet t u i = 0)
    (hpt : Prime (t 0)) (hpu : Prime (u 0))
    (hsum_t : t a + t b = t 0) (hsum_u : u a + u b = u 0) :
    t 0 = u 0 := by
  by_cases hne : t 0 = u 0
  · exact hne
  · exfalso
    have hcop : Nat.Coprime (u 0) (t 0) :=
      coprime_of_prime_ne hpu hpt (fun h => hne h.symm)
    have hcross_a : t 0 * u a = u 0 * t a := cross_all ht hD a
    have hdvd : u 0 ∣ u a :=
      hcop.dvd_of_dvd_mul_left ⟨t a, hcross_a⟩
    have hle : u 0 ≤ u a := Nat.le_of_dvd (hu a) hdvd
    have hlt : u a < u 0 := by have := hu b; omega
    omega

#print axioms equal_at_prime
