import Mathlib

/-!
# Polyominoes with many irreducible rectangles

Source: https://mathoverflow.net/questions/510284
Credit: @liquidk

The source asks for one polyomino for each positive integer n. Each chosen
rectangle must be minimal under containment among the rectangles it tiles.
Side lengths are listed in increasing order, allowing equality for squares.
-/

namespace OMA.S_mo_510284

abbrev Cell := ℤ × ℤ

/-- A polyomino is a nonempty finite set of unit cells joined along edges. -/
def IsPolyomino (p : Finset Cell) : Prop :=
  p.Nonempty ∧ ∀ a b : {c : Cell // c ∈ p},
    Relation.ReflTransGen (fun u v : {c : Cell // c ∈ p} =>
      (u.val.1 - v.val.1).natAbs + (u.val.2 - v.val.2).natAbs = 1) a b

/-- The eight symmetries of the square grid, followed by a translation. -/
def place (swap flipX flipY : Bool) (offset c : Cell) : Cell :=
  let (x, y) := if swap then (c.2, c.1) else c
  (offset.1 + (if flipX then -x else x), offset.2 + (if flipY then -y else y))

/-- Disjoint congruent copies of the tile cover exactly the region. -/
def Tiles (tile region : Finset Cell) : Prop :=
  ∃ pieces : Finset (Finset Cell),
    pieces.biUnion id = region ∧
    (∀ a ∈ pieces, ∀ b ∈ pieces, a ≠ b → Disjoint a b) ∧
    ∀ a ∈ pieces, ∃ (swap flipX flipY : Bool) (offset : Cell),
      a = tile.image (place swap flipX flipY offset)

def rectangle (sides : ℕ × ℕ) : Finset Cell :=
  ((Finset.range sides.1).product (Finset.range sides.2)).image fun c => (↑c.1, ↑c.2)

/-- For positive sorted dimensions, containment up to a grid symmetry is
equivalent to the two coordinate inequalities. -/
def Irreducible (p : Finset Cell) (sides : ℕ × ℕ) : Prop :=
  0 < sides.1 ∧ sides.1 ≤ sides.2 ∧ Tiles p (rectangle sides) ∧
    ∀ other : ℕ × ℕ, 0 < other.1 → other.1 ≤ other.2 →
      other.1 ≤ sides.1 → other.2 ≤ sides.2 → other ≠ sides →
      ¬ Tiles p (rectangle other)

theorem main : ∀ n : ℕ, 0 < n →
    ∃ (p : Finset Cell) (rects : Finset (ℕ × ℕ)),
      IsPolyomino p ∧ rects.card = n ∧ (∀ r ∈ rects, Irreducible p r) ∧
      ∀ r ∈ rects, ∀ s ∈ rects, r ≠ s → ¬ Tiles (rectangle r) (rectangle s) := by
  sorry

end OMA.S_mo_510284
