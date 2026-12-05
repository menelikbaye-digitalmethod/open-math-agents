import Mathlib

/-!
# A318778: Number of different positions that an elementary sphinx can occupy in a sphinx of order n.

Source: https://oeis.org/A318778
Credit: @timlantin (Tim Lantin; agent: Claude Code)

`a(n)` (offset 1; data `1, 28, 128, 300, 544, 860, 1248, 1708, 2240, 2844`) is the number of
different positions that an elementary sphinx (the sphinx hexiamond, made of 6 unit triangles) can
occupy inside a sphinx of order `n` (the same shape scaled by `n`, made of `6 n²` unit triangles).

Conjectures (Colin Barker, Nov 13 2018, formula field of the entry):
* G.f.: `x (1 + 25 x + 47 x² - x³) / (1 - x)³`;
* `a(n) = 44 - 80 n + 36 n²` for `n > 1`;
* `a(n) = 3 a(n-1) - 3 a(n-2) + a(n-3)` for `n > 4`.

The second is stated verbatim. Together with `a(1) = 1` it is equivalent to the first (expand the
g.f.: the coefficient of `x` is `1` and the coefficient of `x^n` is `36 n² - 80 n + 44` for
`n ≥ 2`), and it implies the third; so `main` is the conjunction of `a 1 = 1` and the closed form.

Conventions:
* Triangular lattice in the basis `e₁ = (1, 0)`, `e₂ = (1/2, √3/2)`. A cell is a unit triangle:
  `(x, y, false)` is the upward triangle with vertices `(x, y), (x+1, y), (x, y+1)`;
  `(x, y, true)` is the downward triangle with vertices `(x+1, y), (x, y+1), (x+1, y+1)`.
* The order-`n` sphinx is the pentagon with vertices `(0,0), (3n,0), (2n,n), (n,n), (0,2n)`
  (side lengths `3n, n, n, n, 2n`), i.e. the points with `x ≥ 0`, `y ≥ 0` and
  (`y ≤ n` and `x + y ≤ 3n`) or `x + y ≤ 2n`. `inSphinx n c` says that all three vertices of the
  cell `c` satisfy this (for a lattice triangle this is the same as lying in the pentagon).
  The elementary sphinx `unitSphinx` is the set of the 6 cells of the order-1 sphinx.
* A position is the image of the elementary sphinx under an isometry of the lattice: one of the 6
  rotations about a lattice point (`rot` is the rotation by 60° about the origin,
  `(x, y) ↦ (-y, x + y)` on vertices), optionally a reflection (`refl` is `(x, y) ↦ (y, x)`),
  then a translation by a lattice vector. All 12 orientations are allowed (the sphinx is chiral;
  the data `a(2) = 28`, `a(3) = 128` are only matched when reflections are allowed, as in the
  pictures linked from the entry). Positions are counted as sets of cells; the sphinx has no
  symmetry, so this is the same as counting placements.
-/

namespace OMA.S_oeis_a318778

/-- A unit triangle of the triangular lattice: `(x, y, false)` is the upward triangle with vertices
`(x, y), (x+1, y), (x, y+1)`, and `(x, y, true)` the downward triangle with vertices
`(x+1, y), (x, y+1), (x+1, y+1)` (coordinates in the basis `(1, 0)`, `(1/2, √3/2)`). -/
abbrev Cell : Type := ℤ × ℤ × Bool

/-- Rotation by 60° about the origin (`(x, y) ↦ (-y, x + y)` on vertices), acting on cells. -/
def rot (c : Cell) : Cell :=
  if c.2.2 then (-c.2.1 - 1, c.1 + c.2.1 + 1, false) else (-c.2.1 - 1, c.1 + c.2.1, true)

/-- The reflection `(x, y) ↦ (y, x)`, acting on cells. -/
def refl (c : Cell) : Cell := (c.2.1, c.1, c.2.2)

/-- Translation by the lattice vector `t`, acting on cells. -/
def shift (t : ℤ × ℤ) (c : Cell) : Cell := (c.1 + t.1, c.2.1 + t.2, c.2.2)

/-- The elementary sphinx: the 6 cells of the pentagon `(0,0), (3,0), (2,1), (1,1), (0,2)`. -/
def unitSphinx : Finset Cell :=
  {(0, 0, false), (0, 0, true), (1, 0, false), (1, 0, true), (2, 0, false), (0, 1, false)}

/-- The cell `c` lies in the order-`n` sphinx, the pentagon
`(0,0), (3n,0), (2n,n), (n,n), (0,2n)`. -/
def inSphinx (n : ℕ) (c : Cell) : Prop :=
  0 ≤ c.1 ∧ 0 ≤ c.2.1 ∧
    ((c.2.1 + 1 ≤ n ∧ c.1 + c.2.1 + (if c.2.2 then 2 else 1) ≤ 3 * n) ∨
      c.1 + c.2.1 + (if c.2.2 then 2 else 1) ≤ 2 * n)

/-- `P` is a position of an elementary sphinx inside the order-`n` sphinx. -/
def IsPlacement (n : ℕ) (P : Finset Cell) : Prop :=
  (∃ (k : Fin 6) (f : Bool) (t : ℤ × ℤ),
      P = ((unitSphinx.image rot^[k.val]).image (if f then refl else id)).image (shift t)) ∧
    ∀ c ∈ P, inSphinx n c

/-- A318778: the number of positions of an elementary sphinx in the sphinx of order `n`. -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {P : Finset Cell | IsPlacement n P}

theorem main :
    a 1 = 1 ∧ ∀ n : ℕ, 1 < n → (a n : ℤ) = 44 - 80 * n + 36 * n ^ 2 := by
  sorry

end OMA.S_oeis_a318778
