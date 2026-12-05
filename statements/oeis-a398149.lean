import Mathlib

/-!
# OEIS A398149: distinct row and column sums on a square spiral

Source: https://oeis.org/A398149
Credit: Sudharsan Rajendiran

A398149 places numbers on a square spiral: a(1) = 1, and for n > 1, a(n) is the smallest
positive number such that, after placing it, the sums of the numbers in each row and each column
are all distinct. The entry conjectures that all positive numbers eventually appear.

Conventions: as in the worked examples of the entry, only rows and columns that contain at least
one placed number are counted, and the row sums and column sums together must be pairwise
distinct (after a(2) = 2 the sums are 3 for the row and 1, 2 for the columns). A suitable value
always exists, since a large enough number makes the two sums it changes new and different. This
greedy rule reproduces the OEIS data. tab n is the list a(1), ..., a(n) for n ≥ 1, and term k
(counting from 0) sits at cell pos k of the spiral (east, south, west, north, run lengths
1, 1, 2, 2, 3, 3, ...; the orientation does not affect the condition).
-/

namespace OMA.S_oeis_a398149

/-- The direction of the `r`-th run of the spiral: east, south, west, north, cyclically. -/
def dir (r : ℕ) : ℤ × ℤ :=
  if r % 4 = 0 then (1, 0) else if r % 4 = 1 then (0, -1) else if r % 4 = 2 then (-1, 0) else (0, 1)

/-- The moves of the first `R` runs; run `r` has length `r / 2 + 1`. -/
def moves (R : ℕ) : List (ℤ × ℤ) :=
  (List.range R).flatMap fun r => List.replicate (r / 2 + 1) (dir r)

/-- The cell of the `k`-th term of the spiral (counting from `0`). -/
def pos (k : ℕ) : ℤ × ℤ := ((moves (2 * k + 2)).take k).sum

/-- The sum of the placed numbers of `L` in row `y`. -/
def rowSum (L : List ℕ) (y : ℤ) : ℕ :=
  (((List.range L.length).filter fun k => (pos k).2 = y).map fun k => L.getD k 0).sum

/-- The sum of the placed numbers of `L` in column `x`. -/
def colSum (L : List ℕ) (x : ℤ) : ℕ :=
  (((List.range L.length).filter fun k => (pos k).1 = x).map fun k => L.getD k 0).sum

/-- All sums of occupied rows and occupied columns are pairwise distinct. -/
def SumsDistinct (L : List ℕ) : Prop :=
  ((((List.range L.length).map fun k => (pos k).2).dedup.map (rowSum L)) ++
    (((List.range L.length).map fun k => (pos k).1).dedup.map (colSum L))).Nodup

/-- The next term after the list `L` of placed terms. -/
noncomputable def next (L : List ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ SumsDistinct (L ++ [m])}

/-- `tab n` is the list a(1), ..., a(n) (tab 0 is unused). -/
noncomputable def tab : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => tab (n + 1) ++ [next (tab (n + 1))]

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ tab n := by
  sorry

end OMA.S_oeis_a398149
