import Mathlib
/-! # First passage time and the running maximum
Source: https://mathoverflow.net/questions/88475

The radius containing the path is the running maximum of its distance from the
origin. Its threshold events are exactly first-passage events, pathwise (hence
also for continuous Brownian sample paths). This is equivalence of distributions,
not an assertion that the two expectations are inverse functions.
-/
namespace OMA.S_mo_88475
 theorem main : ∀ (x : ℝ → EuclideanSpace ℝ (Fin 2)), Continuous x → x 0 = 0 →
    ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ,
      (∃ t ∈ Set.Icc 0 T, ‖x t‖ = M) ∧
      (∀ r : ℝ, (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ r) ↔ M ≤ r) ∧
      (∀ R : ℝ, 0 < R → (R ≤ M ↔
        ∃ τ ∈ Set.Icc 0 T, ‖x τ‖ = R ∧
          ∀ s : ℝ, 0 ≤ s → s < τ → ‖x s‖ < R)) := by sorry
end OMA.S_mo_88475
