import Mathlib

/-!
# Prescribed angle between two maximizing plane sections

Source: https://mathoverflow.net/questions/511000
Credit: @betaww

Nandakumar R asks whether the unique largest-area section and the unique
largest-perimeter section of a convex solid in Euclidean three-space can make
any prescribed angle, including a right angle. A slicing plane is affine and
unoriented, so its angle with another plane lies in [0, π/2].

Hausdorff area has a fixed normalization common to all planes. For a
two-dimensional convex section, perimeter is the length of its relative
boundary. A segment has limiting convex perimeter twice its length. Empty
sections and singletons have perimeter zero. Supporting faces are included.
-/

namespace OMA.S_mo_511000

open Set MeasureTheory
open scoped ENNReal

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Geometric planes, with the same plane counted once. -/
abbrev Plane := {P : AffineSubspace ℝ Space //
  (P : Set Space).Nonempty ∧ Module.finrank ℝ P.direction = 2}

def slice (K : Set Space) (P : Plane) : Set Space := K ∩ (P.val : Set Space)

noncomputable def sectionArea (K : Set Space) (P : Plane) : ℝ≥0∞ :=
  Measure.hausdorffMeasure 2 (slice K P)

noncomputable def sectionPerimeter (K : Set Space) (P : Plane) : ℝ≥0∞ := by
  classical
  let S := slice K P
  exact if Module.finrank ℝ (affineSpan ℝ S).direction = 2
    then Measure.hausdorffMeasure 1 (intrinsicFrontier ℝ S)
    else 2 * Metric.ediam S

/-- Reversing either unit normal preserves the angle of the two planes. -/
def AtAngle (P Q : Plane) (θ : ℝ) : Prop :=
  ∃ u v : Space, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
    (∀ w ∈ P.val.direction, inner ℝ u w = 0) ∧
    (∀ w ∈ Q.val.direction, inner ℝ v w = 0) ∧ |inner ℝ u v| = Real.cos θ

/-- A unique maximum over all affine slicing planes. -/
def UniqueMax (f : Plane → ℝ≥0∞) (P : Plane) : Prop :=
  ∀ Q, Q ≠ P → f Q < f P

theorem main : ∀ θ : ℝ, θ ∈ Icc 0 (Real.pi / 2) →
    ∃ (K : Set Space) (P Q : Plane), IsCompact K ∧ Convex ℝ K ∧
      (interior K).Nonempty ∧ UniqueMax (sectionArea K) P ∧
      UniqueMax (sectionPerimeter K) Q ∧ AtAngle P Q θ := by
  sorry

end OMA.S_mo_511000
