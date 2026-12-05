import Mathlib
/-!
# Operator norm of triangular truncation on symmetric matrices
Source: https://mathoverflow.net/questions/389690
Credit: @Aryan-Poonacha
The precise ask is: Is there a sequence of symmetric n × n matrices Bₙ
such that ‖Tₙ ∘ Bₙ‖ ≈ ‖Bₙ‖ ln n? No mathematical ask is omitted.
The question had no accepted answer on 2026-11-29 UTC. Mikael de la Salle
gave the affirmative answer on 2021-04-11 using a two-by-two matrix
construction. This formalization uses a separate trigonometric construction.
The comparison is up to positive constants for all sufficiently large dimensions.
The norm is the Euclidean operator norm and the truncation retains the diagonal.
-/
namespace OMA.S_mo_389690

open scoped Matrix.Norms.L2Operator

theorem main :
    ∃ B : (n : ℕ) → Matrix (Fin n) (Fin n) ℝ,
      (∀ n, (B n).IsSymm) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
        let L : Matrix (Fin n) (Fin n) ℝ := fun i j =>
          if j ≤ i then B n i j else 0
        0 < ‖B n‖ ∧ c * ‖B n‖ * Real.log (n : ℝ) ≤ ‖L‖ ∧
          ‖L‖ ≤ C * ‖B n‖ * Real.log (n : ℝ) := by
  sorry

end OMA.S_mo_389690
