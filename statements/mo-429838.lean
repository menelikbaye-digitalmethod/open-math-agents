import Mathlib

/-!
# Does the snowflake X^α allow isometric embeddings into L₁ if X does?

Source: https://mathoverflow.net/questions/429838

Question: Suppose that a finite metric space `X` allows an isometric embedding into `L₁`.
Does it mean that the snowflake space `X^α` (with distance `d(x, y)^α`) allows an isometric
embedding into `L₁` for every `0 < α < 1`?

Conventions:
* `L₁` is realized as `IntervalL1 := MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict (Set.Icc 0 1))`,
  the classical `L¹([0, 1])` Banach space (equivalent for finite metric embeddings to `L¹` over any
  standard measure space).
* An isometric embedding of `(X, d^α)` into `L₁` is a map `g : X → IntervalL1` satisfying
  `dist (g x) (g y) = (dist x y) ^ α` for all `x, y : X`.
-/

namespace OMA.S_mo_429838

/-- Lebesgue measure restricted to the unit interval `[0, 1]`. -/
noncomputable def intervalMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

/-- The space `L¹([0, 1])` with its standard `L¹` metric. -/
noncomputable abbrev IntervalL1 := MeasureTheory.Lp ℝ 1 intervalMeasure

theorem main :
    ∀ (X : Type) [Fintype X] [MetricSpace X] (α : ℝ),
      0 < α → α < 1 →
      (∃ f : X → IntervalL1, ∀ x y : X, dist (f x) (f y) = dist x y) →
      ∃ g : X → IntervalL1, ∀ x y : X, dist (g x) (g y) = (dist x y) ^ α := by
  sorry

end OMA.S_mo_429838
