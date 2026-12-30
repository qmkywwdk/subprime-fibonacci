/- No non-trivial 1-run cycle: arithmetic core (GKS Thm onerun).
   Summing the signature equations over a 1-run cycle (node divisors
   s1, s2, all other signature values 2) gives 2(a+b) = s1*a + s2*b
   for node terms a, b.  One divisor is 1 (largest term prime);
   say s1 = 1.  Then a = (s2-2)*b with a prime and b > 1 forces
   s2 = 3 and a = b, contradicting a non-trivial node. -/
import Basic

theorem one_run_core {a b s : Nat} (ha : Prime a) (hb : 1 < b)
    (h : 2 * (a + b) = a + s * b) : a = b ∧ s = 3 := by
  have h1 : a = (s - 2) * b := by
    by_cases hs : s ≥ 2
    · have : (s - 2) * b = s * b - 2 * b := by
        rw [Nat.sub_mul]
      omega
    · have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl <;> simp at h ⊢ <;> omega
  have hdvd : b ∣ a := ⟨s - 2, by rw [h1, Nat.mul_comm]⟩
  rcases ha.2 b hdvd with h2 | h3
  · omega
  · constructor
    · exact h3.symm
    · -- a = b and a = (s-2)*b, b > 0 gives s - 2 = 1
      have hb0 : 0 < b := by omega
      have : (s - 2) * b = 1 * b := by omega
      have := Nat.eq_of_mul_eq_mul_right hb0 this
      omega

theorem one_run_core' {a b s : Nat} (hb : Prime b) (ha : 1 < a)
    (h : 2 * (a + b) = s * a + b) : a = b ∧ s = 3 := by
  have h' : 2 * (b + a) = b + s * a := by omega
  obtain ⟨h1, h2⟩ := one_run_core hb ha h'
  exact ⟨h1.symm, h2⟩

#print axioms one_run_core
