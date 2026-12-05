import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1

/-!
# Reduction wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.H1.R1.H2.R1:
base vs larger denominator in the multiplicative bound

The parent asks for a multiplicative power-law bound at every integer scale
`m ≥ 3`. That family splits into the base scale `m = 3` (H1) and the scales
`m ≥ 4` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1

open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

/-- The multiplicative power-law bound at the base scale `m = 3`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * 3 - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * 3 * n) ≤
      (walkCount n : ℝ) ^ (32 * 3)

/-- The multiplicative power-law bound at every scale `m ≥ 4`. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

theorem main : H1 → H2 →
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1.H2 := by
  intro h3 hge m hm
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact h3
  · have : 4 ≤ m := by omega
    exact hge m this

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1_H2_R1
