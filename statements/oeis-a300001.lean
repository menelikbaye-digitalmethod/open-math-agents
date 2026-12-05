import Mathlib

/-!
# A300001: separated and unrestricted equilateral triangle dissections

Sources: https://oeis.org/A300001 and https://oeis.org/A290820.
The conjecture appears in Hugo Pfoertner's 2018 entry.
The separation condition follows https://arxiv.org/abs/0910.5199.
Credit: @hristovassilev

Use axial coordinates in a unit triangular lattice. The outer triangle has
corners (0,0), (m,0), (0,m). Orientation propagates across shared edges, and
following increasing full integer-length tile sides from a vertex reaches an
outer corner. Thus every geometric dissection by integer-sided equilateral
tiles has this representation. The accompanying paper gives the details.
-/

namespace OMA.S_oeis_a300001

/-- An up tile has corners (i,j), (i+s,j), (i,j+s). A down tile replaces
(i,j) by (i+s,j+s), keeping the other two corners. -/
structure Tile where
  down : Bool
  i : ℕ
  j : ℕ
  s : ℕ
  deriving DecidableEq

def Tile.fits (t : Tile) (m : ℕ) : Prop :=
  0 < t.s ∧ t.i + t.j + (if t.down then 2 * t.s else t.s) ≤ m

/-- The unit cell indexed by (u,v,down) lies in t. -/
def Tile.containsCell (t : Tile) (u v : ℕ) (down : Bool) : Prop :=
  t.i ≤ u ∧ t.j ≤ v ∧
    (if t.down then
      u < t.i + t.s ∧ v < t.j + t.s ∧
        t.i + t.j + t.s ≤ u + v + (if down then 1 else 0)
    else
      u + v + (if down then 2 else 1) ≤ t.i + t.j + t.s)

def Tile.isCorner (t : Tile) (p : ℕ × ℕ) : Prop :=
  p = (t.i + t.s, t.j) ∨ p = (t.i, t.j + t.s) ∨
    p = (if t.down then (t.i + t.s, t.j + t.s) else (t.i, t.j))

inductive Axis where
  | fixedX
  | fixedY
  | fixedSum

/-- The unit edge from parameter k to k+1 belongs to a side of t on the
given line. The parameter is y for fixed x and x for the other two axes. -/
def Tile.coversEdge (t : Tile) (axis : Axis) (line k : ℕ) : Prop :=
  match axis with
  | .fixedX =>
    line = (if t.down then t.i + t.s else t.i) ∧ t.j ≤ k ∧ k < t.j + t.s
  | .fixedY =>
    line = (if t.down then t.j + t.s else t.j) ∧ t.i ≤ k ∧ k < t.i + t.s
  | .fixedSum => line = t.i + t.j + t.s ∧ t.i ≤ k ∧ k < t.i + t.s

def coveredEdge (tiles : Finset Tile) (axis : Axis) (line k : ℕ) : Prop :=
  ∃ t ∈ tiles, t.coversEdge axis line k

/-- No vertex is the corner of six tiles, and the covered unit edges on every
line form a single interval whenever the line is used. -/
def IsSeparated (tiles : Finset Tile) : Prop := by
  classical
  exact (∀ p : ℕ × ℕ, (tiles.filter (fun t => t.isCorner p)).card < 6) ∧
    ∀ (axis : Axis) (line a b k : ℕ), a ≤ k → k ≤ b →
      coveredEdge tiles axis line a → coveredEdge tiles axis line b →
      coveredEdge tiles axis line k

/-- Every unit triangular cell of the outer triangle belongs to exactly
one tile. The size of a dissection is its number of tiles. -/
def Admits (sep : Bool) (n m : ℕ) : Prop :=
  0 < m ∧ ∃ tiles : Finset Tile, tiles.card = n ∧ (∀ t ∈ tiles, t.fits m) ∧
    (∀ (u v : ℕ) (down : Bool), u + v + (if down then 2 else 1) ≤ m →
      ∃! t : Tile, t ∈ tiles ∧ t.containsCell u v down) ∧
    (sep = true → IsSeparated tiles)

/-- The least admissible side, with the source's zero convention. -/
noncomputable def minSide (sep : Bool) (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, Admits sep n m then Nat.find h else 0

theorem main : ∀ n : ℕ, 12 < n → minSide false n < minSide true n := by
  sorry

end OMA.S_oeis_a300001
