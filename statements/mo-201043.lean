import Mathlib

/-!
# For which sidelengths are there polyominos composed of three squares that tile the plane?

Source: https://mathoverflow.net/questions/201043

Interpret polyominoes as sets of square-grid cells, allowing disconnected shapes.
Copies may use grid translations, quarter turns, and reflections, the motions
proposed in the source. The question formalized here is necessity of the
side-length condition. The source gives constructions for sufficiency.
-/

namespace OMA.S_mo_201043

abbrev Cell := ℤ × ℤ

/-- The unit cells of an axis-aligned square with the given lower-left corner. -/
def squareCells (side : ℕ) (corner : Cell) : Set Cell :=
  {p | corner.1 ≤ p.1 ∧ p.1 < corner.1 + (side : ℤ) ∧
    corner.2 ≤ p.2 ∧ p.2 < corner.2 + (side : ℤ)}

def ThreeSquares (a b c : ℕ) (shape : Set Cell) : Prop :=
  ∃ p q r : Cell,
    let A := squareCells a p
    let B := squareCells b q
    let C := squareCells c r
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ shape = A ∪ B ∪ C

/-- Signed coordinate permutations give the eight grid orientations.
A translation accounts for the choice of origin for cell indices. -/
def orientCell (swap flipX flipY : Bool) (p : Cell) : Cell :=
  let (x, y) := if swap then (p.2, p.1) else p
  (if flipX then -x else x, if flipY then -y else y)

def IsCopy (shape tile : Set Cell) : Prop :=
  ∃ (shift : Cell) (swap flipX flipY : Bool),
    tile = (fun p => shift + orientCell swap flipX flipY p) '' shape

def TilesPlane (shape : Set Cell) : Prop :=
  ∃ tiles : Set (Set Cell),
    (∀ tile ∈ tiles, IsCopy shape tile) ∧
    ∀ p : Cell, ∃! tile : Set Cell, tile ∈ tiles ∧ p ∈ tile

def SideLengthCondition (a b c : ℕ) : Prop :=
  b = 2 * a ∨
    ∃ l m : ℤ,
      (l, m) ∈ ({(1, 1), (1, 2), (2, 1), (2, 2), (0, 2), (-1, 2), (-2, 2)} :
        Finset (ℤ × ℤ)) ∧
      (c : ℤ) = l * (a : ℤ) + m * (b : ℤ)

theorem main :
    ∀ a b c : ℕ, 0 < a → a < b → b < c →
      (∃ shape : Set Cell, ThreeSquares a b c shape ∧ TilesPlane shape) →
      SideLengthCondition a b c := by
  sorry

end OMA.S_mo_201043
