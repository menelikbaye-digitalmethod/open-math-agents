import Mathlib

/-!
# OEIS A235230: circles tiled by square tiles with an integer uncut/cut ratio

Source: https://oeis.org/A235230
Credit: Sudharsan Rajendiran

A235230 lists the integer radii of circles tiled by square tiles such that the ratio of uncut tiles to
cut tiles is an integer and four square tiles meet at the center of the circle (data 1, 6, 15, 364, 585,
5052, ...). Gregory V. Richardson conjectured (Jan 2014) that there are infinitely many solutions. We state
that the set of such radii is infinite.

Conventions: the tiles are the unit squares `[i, i+1] × [j, j+1]` (`i j : ℤ`) of the integer grid and the
circle of radius `r` is centered at the origin (a grid point, where four tiles meet). A tile is uncut when it
lies in the closed disk, i.e. its farthest corner satisfies `x^2 + y^2 ≤ r^2`. A tile is cut when it is not
uncut but meets the open disk, i.e. its nearest point satisfies `x^2 + y^2 < r^2` (tiles that only touch the
circle from outside are not counted). The nearest and farthest coordinates of `[i, i+1]` in absolute value are
`min |i| |i+1|` and `max |i| |i+1|`; every tile meeting the open disk has `-r ≤ i, j ≤ r - 1`. For `r ≥ 1` the
number of cut tiles is positive, so the ratio is an integer iff the cut count divides the uncut count.
For `r = 1` there are 0 uncut and 4 cut tiles (ratio 0), matching the data.
-/

namespace OMA.S_oeis_a235230

/-- The tiles `[i, i+1] × [j, j+1]` that can meet the open disk of radius `r`. -/
noncomputable def tiles (r : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(r : ℤ)) (r - 1) ×ˢ Finset.Icc (-(r : ℤ)) (r - 1)

/-- Largest absolute value of a point of `[i, i+1]`. -/
def far (i : ℤ) : ℤ := max |i| |i + 1|

/-- Smallest absolute value of a point of `[i, i+1]`. -/
def near (i : ℤ) : ℤ := min |i| |i + 1|

/-- Number of uncut tiles: tiles contained in the closed disk of radius `r`. -/
noncomputable def uncut (r : ℕ) : ℕ :=
  ((tiles r).filter fun t => far t.1 ^ 2 + far t.2 ^ 2 ≤ (r : ℤ) ^ 2).card

/-- Number of cut tiles: tiles meeting the open disk of radius `r` but not contained in the closed disk. -/
noncomputable def cut (r : ℕ) : ℕ :=
  ((tiles r).filter fun t =>
    near t.1 ^ 2 + near t.2 ^ 2 < (r : ℤ) ^ 2 ∧ ¬ far t.1 ^ 2 + far t.2 ^ 2 ≤ (r : ℤ) ^ 2).card

theorem main : Set.Infinite {r : ℕ | 1 ≤ r ∧ cut r ∣ uncut r} := by
  sorry

end OMA.S_oeis_a235230
