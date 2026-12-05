import Mathlib

/-!
# Separating a rectangular tiling with at most one cut per input tile

Source: https://mathoverflow.net/questions/379390
Credit: @masmt555

A guillotine cut is horizontal or vertical and runs across one entire
current cell. Each leaf may contain at most one whole input tile. A cut
splitting a positive-area fragment increases its number of fragments by one,
so an input tile is split at most once exactly when it meets at most two
leaves in positive area.

Mathlib's boxes are axis-parallel and have strictly positive side lengths.
They are half-open in each coordinate, so neighboring pieces share no
points in the set representation. Two such boxes meet precisely when their
closed geometric rectangles overlap in positive area.
-/

namespace OMA.S_mo_379390

open BoxIntegral
open scoped Classical

abbrev Rect := Box (Fin 2)

/-- The list of terminal rectangles of a finite tree of proper guillotine cuts. -/
inductive Guillotine : Rect → List Rect → Prop
  | leaf (R : Rect) : Guillotine R [R]
  | cut {R A B : Rect} (axis : Fin 2) (t : ℝ)
      (interior : R.lower axis < t ∧ t < R.upper axis)
      (lower : R.splitLower axis t = (A : WithBot Rect))
      (upper : R.splitUpper axis t = (B : WithBot Rect))
      {front back : List Rect} (left : Guillotine A front) (right : Guillotine B back) :
      Guillotine R (front ++ back)

/-- Can every input tiling be separated by a guillotine partition in which
each original rectangle is split at most once? -/
theorem main : ∀ (R : Rect) (π : Prepartition R), π.IsPartition →
    ∃ leaves : List Rect, Guillotine R leaves ∧
      (∀ L ∈ leaves, (π.boxes.filter (fun J => J ≤ L)).card ≤ 1) ∧
      (∀ J ∈ π.boxes, leaves.countP (fun L : Rect =>
        decide (¬ Disjoint (L : Set (Fin 2 → ℝ)) (J : Set (Fin 2 → ℝ)))) ≤ 2) := by
  sorry

end OMA.S_mo_379390
