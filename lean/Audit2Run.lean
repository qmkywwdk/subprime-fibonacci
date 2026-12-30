/- Final elimination steps of the C-153 two-even-term cycle claim,
   formalized as arithmetic lemmas. -/
import Basic

/-- Case p = 3: A + 3B = 6D with A prime and A > 3 is impossible,
    since 3 divides A. -/
theorem elim_case_p3 {A B D : Nat} (hA : Prime A) (hgt : 3 < A)
    (h : A + 3 * B = 6 * D) : False := by
  have h3 : 3 ∣ A := ⟨2 * D - B, by omega⟩
  rcases hA.2 3 h3 with h1 | h2
  · omega
  · omega

/-- Case s = 3: A = (12 * 2^k - 1) * D with D ≥ 2 is composite,
    contradicting A prime. -/
theorem elim_case_s3 {A D k : Nat} (hA : Prime A) (hD : 2 ≤ D)
    (h : A = (12 * 2 ^ k - 1) * D) : False := by
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hfac : 11 ≤ 12 * 2 ^ k - 1 := by omega
  have hdvd : D ∣ A := ⟨12 * 2 ^ k - 1, by rw [h]; exact Nat.mul_comm _ _⟩
  rcases hA.2 D hdvd with h1 | h2
  · omega
  · -- A = D, but A ≥ 11 * D > D
    have : A ≥ 11 * D := by
      rw [h]
      exact Nat.mul_le_mul_right D hfac
    omega

#print axioms elim_case_p3
#print axioms elim_case_s3
