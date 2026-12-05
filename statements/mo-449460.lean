import Mathlib
/-! # Functional integral formulas for the wave equation and other hyperbolic PDEs
https://mathoverflow.net/questions/449460 -/
namespace OMA.S_mo_449460
open MeasureTheory
abbrev Path := C(ℝ, ℝ)
noncomputable instance : MeasurableSpace Path := borel Path
instance : BorelSpace Path := ⟨rfl⟩
def rightRay : Path := ⟨id, continuous_id⟩
def leftRay : Path := ⟨fun s => -s, continuous_id.neg⟩
noncomputable def rays : Measure Path := Measure.dirac rightRay + Measure.dirac leftRay
noncomputable def wave (f g : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (∫ p, (f (x + p t) + p 1 * (∫ y in (0 : ℝ)..(x + p t), g y)) ∂rays) / 2
 theorem main : ∀ (f g : ℝ → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 1 g →
  (∀ x, wave f g 0 x = f x ∧ deriv (fun t => wave f g t x) 0 = g x) ∧
  ∀ t x, deriv (fun s => deriv (fun r => wave f g r x) s) t = deriv (deriv (wave f g t)) x := by sorry
end OMA.S_mo_449460
