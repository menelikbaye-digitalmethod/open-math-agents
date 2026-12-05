import OMAReductions.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1

/-!
# Reduction Superperfect.twoFivePerfect.R1.H1.R1.H2.R1.H2.R1: k = 1 vs k ≥ 2

The parent asks that the explicit cyclotomic-5 σ-identity fails to be
`(2,5)`-superperfect for every admissible scale `k ≥ 1` (so `p = 10k+1`).
That family splits into the seed prime `p = 11` (`k = 1`, H1) and the
larger primes `p = 10k+1` with `k ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction ArithmeticFunction.sigma

/-- The cyclotomic-5 identity at the seed scale `k = 1` (`p = 11`). -/
def H1 : Prop :=
  ∀ t u : ℕ, (10 * 1 + 1).Prime → (10 * 1 + 1).Coprime u → 1 < u →
    σ 1 (((2000 * (1 : ℕ) ^ 4 + 1000 * (1 : ℕ) ^ 3 + 200 * (1 : ℕ) ^ 2 + 20 * 1 + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * 1 + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * 1 + 1) ^ (5 * t + 4) * u

/-- The cyclotomic-5 identity at every scale `k ≥ 2`. -/
def H2 : Prop :=
  ∀ k t u : ℕ, 2 ≤ k → (10 * k + 1).Prime → (10 * k + 1).Coprime u → 1 < u →
    σ 1 (((2000 * k ^ 4 + 1000 * k ^ 3 + 200 * k ^ 2 + 20 * k + 1) *
      ∑ j ∈ Finset.range (t + 1), (10 * k + 1) ^ (5 * j)) * σ 1 u) ≠
      (10 * k + 1) ^ (5 * t + 4) * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1.H2 := by
  intro h1 hrest k t u hk hp hu hu1
  rcases eq_or_lt_of_le hk with rfl | hlt
  · exact h1 t u hp hu hu1
  · have : 2 ≤ k := by omega
    exact hrest k t u this hp hu hu1

end OMA.R_Superperfect_twoFivePerfect_R1_H1_R1_H2_R1_H2_R1
