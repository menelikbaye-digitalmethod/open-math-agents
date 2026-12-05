import Mathlib

namespace OMA.S_mo_438764

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Index the circle of radius `1 / (n + 1)` by the natural number `n`. -/
noncomputable def radius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

/-- The closed body bounded by the frame contains each disk.
Two disks may touch at their boundaries. -/
def IsPacking (frame : Set Plane) (centers : ℕ → Plane) : Prop :=
  (∀ n, Metric.closedBall (centers n) (radius n) ⊆ frame) ∧
  (∀ i j, i ≠ j → radius i + radius j ≤ dist (centers i) (centers j))

/-- MathOverflow 438764. A fixed, bounded convex frame holds one disk of
each radius `1, 1/2, 1/3, …` immobile if every continuous joint motion
starting from the packing leaves all centers fixed throughout. The
product topology expresses continuity of every center trajectory. -/
theorem main :
    ∃ (frame : Set Plane) (centers : ℕ → Plane),
      IsCompact frame ∧ Convex ℝ frame ∧ IsPacking frame centers ∧
      ∀ motion : C(unitInterval, ℕ → Plane),
        motion 0 = centers →
        (∀ t, IsPacking frame (motion t)) →
        ∀ t, motion t = centers := by
  sorry

end OMA.S_mo_438764
