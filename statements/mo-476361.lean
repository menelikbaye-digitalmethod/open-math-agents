import Mathlib

/-! Source: https://mathoverflow.net/questions/476361 -/

namespace OMA.S_mo_476361

open MeasureTheory

/-- The Y-valued measurable functions, represented as almost-everywhere
classes in L², form a compact subset in the weak L² topology. The measure
on the domain can be any finite measure, including Lebesgue measure
restricted to a compact subset of Euclidean space. -/
theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (p : ℕ) (Y : Set (EuclideanSpace ℝ (Fin p))),
      IsCompact Y → Convex ℝ Y →
      IsCompact ((toWeakSpace ℝ (Lp (EuclideanSpace ℝ (Fin p)) 2 μ)) ''
        {f : Lp (EuclideanSpace ℝ (Fin p)) 2 μ | ∀ᵐ x ∂μ, f x ∈ Y}) := by sorry

end OMA.S_mo_476361
