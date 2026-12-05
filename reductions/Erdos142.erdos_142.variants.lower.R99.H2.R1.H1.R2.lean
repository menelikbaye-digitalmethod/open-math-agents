import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2

open Real
open scoped BigOperators

/-- A dyadic density estimate. The constant can depend on the progression length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → 4 ≤ k % 7 → ∃ D : ℝ, 0 ≤ D ∧
    ∀ A : Finset ℕ, (A : Set ℕ).IsAPOfLengthFree k → ∀ j : ℕ,
      (((A.filter fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)).card : ℕ) : ℝ) ≤
        D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 3

/-- On shell j the first difference of log squared is of order
(j+1)/2^j. Summing against the shell counts leaves a convergent square
reciprocal series. The point zero contributes zero. -/
def H2 : Prop :=
  ∃ K : ℝ, ∀ (D : ℝ), 0 ≤ D → ∀ A : Finset ℕ,
    (∀ j : ℕ, (((A.filter fun n ↦ 2 ^ j ≤ n ∧ n < 2 ^ (j + 1)).card : ℕ) : ℝ) ≤
      D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 3) →
    ∑ n ∈ A, (log ((n + 1 : ℕ) : ℝ) ^ 2 - log (n : ℝ) ^ 2) ≤ K * D

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1.H1 := by
  rintro hcount ⟨K, hsum⟩
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hmod
  obtain ⟨D, hD, hshell⟩ := hcount k hk hmod
  refine ⟨K * D, ?_⟩
  intro A hA
  convert hsum D hD A (hshell A hA) using 1 <;> norm_num

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R1_H1_R2
