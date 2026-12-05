import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A positive-energy bound state with an arbitrarily small decaying potential

Source: https://mathoverflow.net/questions/443116

This is a one-dimensional Wigner–von Neumann type construction. For every positive
uniform bound, it gives a smooth decaying real potential and a nonzero square-integrable
classical solution above the limiting value of the potential.
-/

namespace OMA.S_mo_443116

open MeasureTheory

/-- The perturbation has energy level one in units where the kinetic coefficient is one. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ V ψ : ℝ → ℝ,
      ContDiff ℝ ⊤ V ∧ ContDiff ℝ ⊤ ψ ∧
      (∀ x, |V x| < ε) ∧
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ x, R ≤ |x| → |V x| < η) ∧
      (∃ x, ψ x ≠ 0) ∧ Integrable (fun x => ψ x ^ 2) ∧
      ∀ x, -deriv (deriv ψ) x + V x * ψ x = ψ x := by
  sorry

end OMA.S_mo_443116
