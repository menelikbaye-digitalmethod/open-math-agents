import Mathlib

/-! # Regularity on the three-torus of a functional average
Source: https://mathoverflow.net/questions/446675

The possible averages exhaust the entire L² space. The assertion holds for every
probability law on every parameter space, in particular for the specified Gaussian
law on the Fréchet space of smooth periodic functions. Thus there is no regularity
restriction on the average beyond membership in L².
-/
namespace OMA.S_mo_446675
open MeasureTheory
abbrev Torus := Fin 3 → UnitAddCircle
noncomputable abbrev H := Lp ℝ 2 (volume : Measure Torus)

theorem main : ∀ (X : Type*) [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ], ∀ f : H,
    ∃ S : X → H, Continuous S ∧ Integrable S μ ∧ (∫ u, S u ∂μ) = f := by sorry
end OMA.S_mo_446675
