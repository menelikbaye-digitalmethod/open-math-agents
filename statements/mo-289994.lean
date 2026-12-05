import Mathlib

/-!
# A local implicit fixed-point theorem in metric spaces

Source: https://mathoverflow.net/questions/289994
Credit: @marcusbuffett
-/

namespace OMA.S_mo_289994

open scoped NNReal

/-- A parametrized metric equation presented as `T x y = y` has a
continuous local solution near an existing solution, provided the maps in
the unknown are uniformly contracting. No linear operations on the space of
unknowns are needed. -/
theorem main :
    ∀ {P Y : Type} [TopologicalSpace P] [MetricSpace Y] [CompleteSpace Y]
      (T : P → Y → Y) (x₀ : P) (y₀ : Y) (K : ℝ≥0) (r : ℝ),
      K < 1 → 0 < r → T x₀ y₀ = y₀ →
      (∀ x, LipschitzWith K (T x)) → (∀ y, Continuous fun x => T x y) →
      ∃ s : Set P, IsOpen s ∧ x₀ ∈ s ∧
        ∃ f : s → Y, Continuous f ∧
          ∀ x : s, ∀ y : Y,
            (y ∈ Metric.closedBall y₀ r ∧ T x y = y) ↔ y = f x := by
  sorry

end OMA.S_mo_289994
