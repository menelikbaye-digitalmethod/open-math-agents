import Mathlib

/-!
# OEIS A338885: smallest and largest number in each row of the diagonal lattice rectangle triangle

Source: https://oeis.org/A338885
Credit: @kristianstoyl

A338885 (Peter Kagey, Nov 14 2020; offset 2): "Irregular triangle read by rows in which the n-th row
lists all numbers k such that there exists a diagonal lattice rectangle touching all four sides of
an n X k rectangle." Comment of the entry: "A diagonal lattice rectangle is a rectangle with integer
coordinates and no side parallel to the x-axis."

The two comment lines formalised here, as one conjunction:

> Conjecture: The smallest number in the n-th row is A228286(n).
> Theorem: The largest number in the n-th row is A033638(n). [Conjectured by Peter Kagey, Nov 14 2020]

A228286 (Andy Niedermaier, offset 2): "Smallest x + y*z, given x*y + z = n (for positive integers
x, y, z)."  A033638(n) = floor(n^2/4) + 1.

## Conventions

* A lattice rectangle is given by a corner `p` and two edge vectors `u`, `v` in `ℤ × ℤ` with
  `u ⬝ v = 0`; its vertices are `p, p + u, p + u + v, p + v`. "No side parallel to the x-axis" is
  `u.2 ≠ 0 ∧ v.2 ≠ 0` (this also makes `u` and `v` nonzero, and, by perpendicularity, no side is
  parallel to the y-axis either).
* The `n X k` rectangle is `[0, n] × [0, k]` (`n` is its extent in the x-direction, as in the
  example and the proof comment of the entry; the definition is symmetric under swapping the axes).
  "Touching all four sides" is read as: the lattice rectangle lies in `[0, n] × [0, k]` and has a
  point on each of the four sides. For a convex polygon inside the box this is the same as having a
  vertex on each side, which is how it is stated.
* `row n` is the set of all such `k`; "the smallest / largest number in the n-th row" is `IsLeast` /
  `IsGreatest` of that set. `b n` is A228286(n), the infimum in `ℕ` of the set of values `x + y*z`
  (nonempty for `n ≥ 2`). The statement is for all `n ≥ 2`, the offset of both entries.

## Checks (done in Python with exact integers, not in Lean)

* The literal definition (search over `p`, `u`, `v` in the box) gives rows 2..6 of the entry:
  `2; 3; 4,5; 4,5,7; 6,9,10`.
* Writing `u = (a, -b)`, `v = (c, d)` one gets `row n = {b + d : a + c = n, a*c = b*d}` in positive
  integers; this reproduces all 71 listed terms of A338885 (rows 2..12 and the listed start of
  row 13). The definition of `b` reproduces all 70 listed terms of A228286.

Note: the first (smallest-number) part is the open conjecture of the entry; the second part is a
theorem proved in the entry (Arjun Pemmasani, Nov 04 2026).
-/

namespace OMA.S_oeis_a338885

/-- The four vertices of the lattice rectangle with corner `p` and edge vectors `u`, `v`. -/
def verts (p u v : ℤ × ℤ) : List (ℤ × ℤ) := [p, p + u, p + u + v, p + v]

/-- There is a diagonal lattice rectangle touching all four sides of the `n × k` rectangle
`[0, n] × [0, k]`. -/
def Touches (n k : ℕ) : Prop :=
  ∃ p u v : ℤ × ℤ,
    u.1 * v.1 + u.2 * v.2 = 0 ∧ u.2 ≠ 0 ∧ v.2 ≠ 0 ∧
    (∀ q ∈ verts p u v, 0 ≤ q.1 ∧ q.1 ≤ n ∧ 0 ≤ q.2 ∧ q.2 ≤ k) ∧
    (∃ q ∈ verts p u v, q.1 = 0) ∧ (∃ q ∈ verts p u v, q.1 = n) ∧
    (∃ q ∈ verts p u v, q.2 = 0) ∧ (∃ q ∈ verts p u v, q.2 = k)

/-- Row `n` of A338885, as a set. -/
def row (n : ℕ) : Set ℕ := {k : ℕ | Touches n k}

/-- The values `x + y*z` with `x*y + z = n` in positive integers `x, y, z`. -/
def sums (n : ℕ) : Set ℕ :=
  {s : ℕ | ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x * y + z = n ∧ s = x + y * z}

/-- A228286(n): the smallest `x + y*z`, given `x*y + z = n` (positive integers `x, y, z`). -/
noncomputable def b (n : ℕ) : ℕ := sInf (sums n)

/-- The smallest number in the n-th row of A338885 is A228286(n) (conjecture), and the largest is
A033638(n) = floor(n^2/4) + 1 (theorem of the entry). -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    IsLeast (row n) (b n) ∧ IsGreatest (row n) (n ^ 2 / 4 + 1) := by
  sorry

end OMA.S_oeis_a338885
