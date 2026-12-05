import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory

namespace OMA.S_mo_100687

/-- The real response at a given value of the profile. -/
noncomputable def response (A : ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  A / (G x + A)

/-- The functional in the question on the frequency interval of length `2 * κ * π`. -/
noncomputable def objective (A κ : ℝ) (G : ℝ → ℝ) : ℝ :=
  let b := κ * Real.pi
  let m := ∫ x in -b..b, response A G x
  m - ‖∫ x in -b..b, (response A G x : ℂ) * Complex.exp (-(x : ℂ) * Complex.I)‖ ^ 2 / m

/-- The constant unit-area profile minimizes the functional, as conjectured in the question. -/
theorem main :
    ∀ (A κ : ℝ), 0 < A → 0 < κ → κ < 1 →
      ∀ (G : ℝ → ℝ), Measurable G → (∀ x, 0 ≤ G x) →
      (∫ x in -(κ * Real.pi)..κ * Real.pi, G x) = 1 →
      objective A κ (fun _ => 1 / (2 * κ * Real.pi)) ≤ objective A κ G := by
  sorry

end OMA.S_mo_100687
