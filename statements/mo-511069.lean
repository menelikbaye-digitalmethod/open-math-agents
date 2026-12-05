import Mathlib

/-!
# Prescribed angle between maximum-area and maximum-perimeter shadows

Source: https://mathoverflow.net/questions/511069
Credit: @davidNbreslauer

The projection directions are unoriented normal lines. Their angle lies
between zero and π/2, and uniqueness identifies a unit normal with its
negative. A shadow is measured in its own plane: its perimeter is the
one-dimensional Hausdorff measure of its intrinsic frontier. The fixed
normalization of Hausdorff area does not affect its maximizing direction.
-/

namespace OMA.S_mo_511069

open MeasureTheory
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Orthogonal projection onto the plane through the origin with unit normal u. -/
def shadow (K : Set Space) (u : Space) : Set Space :=
  (fun x : Space => x - (inner ℝ x u) • u) '' K

noncomputable def shadowArea (K : Set Space) (u : Space) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 2 (shadow K u)

noncomputable def shadowPerimeter (K : Set Space) (u : Space) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ (shadow K u))

/-- u is the unique maximizing normal line for the quantity f. -/
def uniquelyMaximizes (f : Space → ℝ≥0∞) (u : Space) : Prop :=
  ‖u‖ = 1 ∧ ∀ w : Space, ‖w‖ = 1 → w ≠ u → w ≠ -u → f w < f u

theorem main :
    ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      ∃ (K : Set Space) (u v : Space),
        IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
        uniquelyMaximizes (shadowArea K) u ∧
        uniquelyMaximizes (shadowPerimeter K) v ∧
        Real.arccos |inner ℝ u v| = θ := by
  sorry

end OMA.S_mo_511069
