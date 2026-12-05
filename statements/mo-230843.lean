import Mathlib

/-!
# Rectangle partitions after carving a rectilinear polygon

Source: https://mathoverflow.net/questions/230843/carving-a-rectilinear-polygon
Credit: @romechenko

The square is normalized to the unit square. As in the diagrams, a
carving rectangle touches the boundary along a segment of positive
length. Taking the closure of the difference retains the boundary of
the remaining region. Rectangles in a partition may share boundaries.
-/

namespace OMA.S_mo_230843

open Set

structure Rectangle where
  left : ℝ
  right : ℝ
  bottom : ℝ
  top : ℝ
  horizontal : left < right
  vertical : bottom < top

def Rectangle.region (R : Rectangle) : Set (ℝ × ℝ) :=
  Icc R.left R.right ×ˢ Icc R.bottom R.top

def AdjacentToBoundary (R : Rectangle) (P : Set (ℝ × ℝ)) : Prop :=
  ∃ x y : ℝ × ℝ, x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2) ∧
    segment ℝ x y ⊆ frontier P ∩ R.region

/-- The regions obtainable by the specified number of successive carvings. -/
inductive Carved : ℕ → Set (ℝ × ℝ) → Prop where
  | square : Carved 0 (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  | step {n : ℕ} {P : Set (ℝ × ℝ)} {R : Rectangle} :
      Carved n P → R.region ⊆ P → AdjacentToBoundary R P →
        Carved (n + 1) (closure (P \ R.region))

def HasRectanglePartition (P : Set (ℝ × ℝ)) (bound : ℕ) : Prop :=
  ∃ m ≤ bound, ∃ parts : Fin m → Rectangle,
    (⋃ i, (parts i).region) = P ∧
    Pairwise (fun i j => Disjoint (interior (parts i).region) (interior (parts j).region))

theorem main :
    ∀ n : ℕ, ∀ P : Set (ℝ × ℝ), Carved n P → HasRectanglePartition P (2 * n + 1) := by
  sorry

end OMA.S_mo_230843
