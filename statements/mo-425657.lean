import Mathlib

namespace OMA.S_mo_425657

open MeasureTheory Set Real

/-- Lebesgue measure on the spatial interval. Endpoints have measure zero. -/
noncomputable abbrev spatialMeasure : Measure ℝ := volume.restrict (Ioc 0 π)

/-- Derivative coordinates for the one-dimensional Sobolev space with zero trace.
The primitive starting at zero has right endpoint zero exactly when the derivative
has integral zero. The inherited L² distance is the distance for the derivative norm. -/
abbrev H10 := {g : Lp ℝ 2 spatialMeasure // (∫ y, g y ∂spatialMeasure) = 0}

/-- The absolutely continuous representative, recovered from its weak derivative. -/
noncomputable def value (u : H10) (x : ℝ) : ℝ := ∫ y in 0..x, u.val y

/-- Does every C¹ kernel give a continuous operator satisfying the integral formula
and taking bounded sets of continuous paths to relatively compact sets in H¹₀? -/
theorem main :
    ∀ (a : ℝ), 0 < a → ∀ (t₀ : Icc (0 : ℝ) a) (β : ℝ × ℝ → ℝ),
      ContDiffOn ℝ 1 β (Icc 0 π ×ˢ Icc 0 π) →
      ∃ K : C(Icc (0 : ℝ) a, H10) → H10,
        (∀ f, ∀ x ∈ Icc 0 π, value (K f) x =
          ∫ y, β (x, y) * sin ((f t₀).val y) ∂spatialMeasure) ∧
        Continuous K ∧
        ∀ B : Set C(Icc (0 : ℝ) a, H10), Bornology.IsBounded B →
          IsCompact (closure (K '' B)) := by sorry

end OMA.S_mo_425657
