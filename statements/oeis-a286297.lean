import Mathlib

/-!
# OEIS A286297: greedy Latin-like triangle with odd row lengths

Source: https://oeis.org/A286297
Credit: Sudharsan Rajendiran

A286297 is the irregular triangle read by rows whose successive rows have lengths `1, 3, 5, 7, ...`
(centered, as in the example), filled in across rows with the smallest nonnegative number such
that there is no repeat in any row, column, or diagonal of slope `+-1`. N. J. A. Sloane conjectured
(Jun 2017) that every column and every diagonal of slope `+-1` is a permutation of the nonnegative
numbers. We state this as a conjunction for columns, diagonals `c - r = d` and diagonals `c + r = s`.

Conventions: row `r ≥ 0` consists of the cells `(r, c)` with `c : ℤ`, `-r ≤ c ≤ r`; the cell
`(r, c)` has flattened index `r^2 + r + c`, and conversely index `i` lies in row `Nat.sqrt i` at
column `i - r^2 - r`. Two cells conflict if they share a row, a column, `c - r` or `c + r`
(this model reproduces the OEIS data). `fill i` lists the first `i` filled cells with their values,
newest first. A column `c` contains the cells with `r ≥ |c|`; the diagonal `c - r = d` is nonempty
only for `d ≤ 0` and the diagonal `c + r = s` only for `s ≥ 0`.
-/

namespace OMA.S_oeis_a286297

/-- The cell `(row, column)` of flattened index `i`. -/
def cell (i : ℕ) : ℕ × ℤ :=
  ((Nat.sqrt i), (i : ℤ) - (Nat.sqrt i : ℤ) ^ 2 - (Nat.sqrt i : ℤ))

/-- Two cells share a row, a column, or a diagonal of slope `+-1`. -/
def Conflict (p q : ℕ × ℤ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.2 - p.1 = q.2 - q.1 ∨ p.2 + p.1 = q.2 + q.1

/-- The value placed at index `i` given the earlier filled cells `L`. -/
noncomputable def next (i : ℕ) (L : List ((ℕ × ℤ) × ℕ)) : ℕ :=
  sInf {v : ℕ | ∀ e ∈ L, Conflict (cell i) e.1 → e.2 ≠ v}

/-- The first `i` filled cells with their values, newest first. -/
noncomputable def fill : ℕ → List ((ℕ × ℤ) × ℕ)
  | 0 => []
  | i + 1 => (cell i, next i (fill i)) :: fill i

/-- A286297 at flattened index `i` (offset 0). -/
noncomputable def a (i : ℕ) : ℕ := next i (fill i)

/-- The entry of the triangle in row `r`, column `c` (meaningful for `|c| ≤ r`). -/
noncomputable def V (r : ℕ) (c : ℤ) : ℕ := a ((r : ℤ) ^ 2 + r + c).toNat

theorem main :
    (∀ c : ℤ, Set.BijOn (fun r : ℕ => V r c) {r : ℕ | |c| ≤ r} Set.univ) ∧
    (∀ d : ℤ, d ≤ 0 → Set.BijOn (fun r : ℕ => V r (r + d)) {r : ℕ | |(r : ℤ) + d| ≤ r} Set.univ) ∧
    (∀ s : ℤ, 0 ≤ s → Set.BijOn (fun r : ℕ => V r (s - r)) {r : ℕ | |s - r| ≤ r} Set.univ) := by
  sorry

end OMA.S_oeis_a286297
