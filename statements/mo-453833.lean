import Mathlib

/-! Source: https://mathoverflow.net/questions/453833 -/

namespace OMA.S_mo_453833

open MeasureTheory Set

def fieldAt (x ω : ℝ) : ℝ := ω + x

abbrev observations (loc : ℝ → ℝ) : MeasurableSpace ℝ :=
  MeasurableSpace.comap (fun ω => (fieldAt (loc ω) ω, fieldAt 0 ω)) inferInstance

noncomputable def eventIndicator : ℝ → ℝ :=
  (Ioo (0 : ℝ) (1 / 2)).indicator (fun _ => 1)

/-- Even jointly measurable conditional-probability versions can disagree after substitution of an observation-dependent location in a continuous random field. -/
theorem main : let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
let X : ℝ → ℝ := fieldAt 0
(∀ ω, Continuous (fun x => fieldAt x ω)) ∧
Measurable X ∧
∃ p : ℝ → ℝ → ℝ, Measurable (Function.uncurry p) ∧
    (∀ y, p y =ᵐ[μ] μ[eventIndicator | observations (fun _ => y)]) ∧
    (¬ (fun ω => p (X ω) ω) =ᵐ[μ] μ[eventIndicator | observations X]) := by sorry

end OMA.S_mo_453833
