import Mathlib
/-! # Continuity of disintegrations in non locally compact spaces
https://mathoverflow.net/questions/471236

Sufficient condition: a continuous parametrization by independent noise, `g y z`, lying in the fiber over `y`. No local compactness is required. -/
namespace OMA.S_mo_471236
open MeasureTheory
open scoped BoundedContinuousFunction
theorem main : ∀ {X Y Z : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z], (ν : Measure Y) → (ρ : Measure Z) → [IsProbabilityMeasure ν] → [IsProbabilityMeasure ρ] → (F : X → Y) → Measurable F → (g : Y × Z → X) → Measurable g → (∀ z, Continuous fun y => g (y,z)) → (∀ y z, F (g (y,z)) = y) → let μ := (ν.prod ρ).map g; let K := fun y => ρ.map (fun z => g (y,z)); μ.map F = ν ∧ (∀ A, MeasurableSet A → Measurable (fun y => K y A) ∧ μ A = ∫⁻ y, K y A ∂ν) ∧ (∀ y, K y (F ⁻¹' {y}) = 1) ∧ (∀ f : X →ᵇ ℝ, Continuous fun y => ∫ x, f x ∂K y) := by sorry
end OMA.S_mo_471236
