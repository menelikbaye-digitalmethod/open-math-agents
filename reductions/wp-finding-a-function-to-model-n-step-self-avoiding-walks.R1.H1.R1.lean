import OMAReductions.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1

-- Reduction wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.H1.R1 of step wp-finding-a-function-to-model-n-step-self-avoiding-walks.R1.H1
-- Credit: @Oceanswave

/-!
# Multiplicative Power-Law Reduction for Nienhuis's SAW Critical Exponent (`wp-finding-a-function-to-model-n-step-self-avoiding-walks`)

Eliminates `ε > 0`, `∀ᶠ`, division by `Real.log n`, and the outer `Real.log (walkCount n)` from
`OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1.H1`, reducing the critical-exponent
lower bound `11 / 32 - ε ≤ (log (walkCount n) - n * L) / log n` to the direct multiplicative power
bound `(n : ℝ) ^ (11 * m - 32) * Real.exp L ^ (32 * m * n) ≤ (walkCount n : ℝ) ^ (32 * m)` for `m ≥ 3`.
-/

namespace OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1

open Filter
open OMA.S_wp_finding_a_function_to_model_n_step_self_avoiding_walks

def H1 : Prop :=
  (∀ m : ℕ, 3 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)) →
  (∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in Filter.atTop,
      (11 / 32 : ℝ) - ε ≤
        (Real.log (walkCount n : ℝ) -
          (n : ℝ) * sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) /
          Real.log (n : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (n : ℝ) ^ (11 * m - 32) *
      Real.exp (sInf { x : ℝ | ∃ k : ℕ, 0 < k ∧ x = Real.log (walkCount k : ℝ) / (k : ℝ) }) ^
        (32 * m * n) ≤
      (walkCount n : ℝ) ^ (32 * m)

theorem main : H1 → H2 →
    OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_finding_a_function_to_model_n_step_self_avoiding_walks_R1_H1_R1
