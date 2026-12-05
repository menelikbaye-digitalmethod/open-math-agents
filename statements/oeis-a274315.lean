import Mathlib

/-!
# A274315: First row of infinite Sudoku-type array A269526.

Source: https://oeis.org/A274315
Credit: @K0-3A

OEIS (N. J. A. Sloane, submitted Jun 29 2016, status approved, offset 1): "First row of infinite
Sudoku-type array A269526. Conjectured to be a permutation of the natural numbers." Here the
natural numbers are the positive integers (the data 1, 3, 2, 6, 4, 5, 10, 11, 13, 8, ... starts at
1 and every positive integer is expected exactly once).

The array A269526 is defined exactly as in `statements/oeis-a269526.lean` (same names and
conventions): `T c r` is the zero-based, nonnegative greedy array (column `c`, row `r`, least
value not used earlier in the column or on the earlier columns' row / diagonal / antidiagonal
lines, in upwards-antidiagonal order), and `A n k = T (k-1) (n-1) + 1` is the positive one-based
array with row `n` and column `k`. The first row is therefore `k ↦ A 1 k = T (k-1) 0 + 1`
(`k ≥ 1`); this was checked to reproduce the OEIS data (1, 3, 2, 6, 4, 5, 10, 11, 13, 8, 14, 18,
7, 20, 19, 9, ...), whereas the first column is 1, 2, 3, 4, ....

The conjecture: `k ↦ A 1 k` is a bijection from the positive integers onto the positive integers.
-/

namespace OMA.S_oeis_a274315

noncomputable def mex (s : Finset ℕ) : ℕ := sInf {n : ℕ | n ∉ s}

def used (F : ℕ → ℕ → ℕ) (c r : ℕ) : Finset ℕ :=
  (Finset.range r).image (F c)

def external (F : ℕ → ℕ → ℕ) (c r : ℕ) : Finset ℕ :=
  (Finset.range c).biUnion fun j =>
    {F j r, F j (r+(c-j))} ∪ (if c-j ≤ r then {F j (r-(c-j))} else ∅)

/-- The three directions into earlier columns and earlier cells in the current
column give the previously entered queen moves under upwards antidiagonal order. -/
def Law (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ c r, F c r = mex (used F c r ∪ external F c r)

/-- Zero-based column c, row r, with the least admissible nonnegative value. -/
noncomputable def T (c r : ℕ) : ℕ :=
  mex (used (fun _ t => if _h : t < r then T c t else 0) c r ∪
       external (fun j t => if _h : j < c then T j t else 0) c r)
termination_by (c,r)

/-- Jones’s positive, one-based array in its original row, column convention. -/
noncomputable def A (n k : ℕ) : ℕ := T (k-1) (n-1)+1

/-- First row of A269526: `firstRow k = A 1 k` for `k ≥ 1`. -/
noncomputable def firstRow (k : ℕ) : ℕ := A 1 k

theorem main :
    Set.BijOn firstRow {k : ℕ | 1 ≤ k} {v : ℕ | 1 ≤ v} := by
  sorry

end OMA.S_oeis_a274315
