import Mathlib

/-!
# A288530: Triangle read by rows in reverse order: T(n,k), (0 <= k <= n), in which each term is the least nonnegative integer such that no row, column, diagonal, or antidiagonal contains a repeated term.

Source: https://oeis.org/A288530
Credit: @K0-3A

The entry (Omar E. Pol, Jun 10 2017) builds the triangle `T(n,k)`, `0 <= k <= n`, row by row; the
`n`-th row "is constructed from right to left, starting at the column n and ending at the column 0",
and each term is the least nonnegative integer such that no row, column, diagonal or antidiagonal
contains a repeated term. The flat sequence lists each row in that order (right to left), so it
begins `0; 1, 2; 2, 0, 3; 3, 1, 4, 5; ...`, and `T(n,k)` is term number `n(n+1)/2 + (n-k)`
(offset `0`). Theorems 1 and 2 of the entry (the zeros are exactly the middle diagonal `T(2k,k)`)
are proved there by reference to A274650. The entry records two open conjectures, which we state:

  Conjecture 3: every column is a permutation of the nonnegative integers.
  Conjecture 4: every diagonal is a permutation of the right border which gives the nonnegative
  integers.

A274650 is the same construction with each row filled from left to right; there the analogous
statement was proved by N. J. A. Sloane (Jun 07 2017), but that proof is not claimed for this
filling order, and the entry still lists Conjectures 3 and 4 as conjectures. A288531 is this
triangle with `1` added to every entry (`T(n,k) = A288531(n+1,k+1) - 1`).

Conventions.
* Cells are `(n, k)` with `k <= n`. They are filled in the order `(0,0), (1,1), (1,0), (2,2),
  (2,1), (2,0), ...`; `pos t` is the cell of term `t` (from `0`), so `pos (n(n+1)/2 + (n-k)) =
  (n, k)` for `k <= n`.
* Cells `(n, k)` and `(n', k')` share a row, column, diagonal or antidiagonal when `n = n'`,
  `k = k'`, `n - k = n' - k'` or `n + k = n' + k'` respectively. Each term is the least
  nonnegative integer (`mex`) different from every earlier term on one of these four lines through
  its cell. This rule reproduces all 91 terms of the entry's data and A. P. Heinz's b-file (rows
  `0..200`; terms `0..250` and `20165..20300` compared).
* The entry's main drawing prints row `n` as `T(n,0), ..., T(n,n)`, left-justified, so its right
  border is `T(n,n)` (A001477, `T(n,n) = n`) and its left border is column `0`.
  Column `k` is the infinite sequence `j ↦ T(k+j, k)`, `j >= 0`, and diagonal `d` is the infinite
  sequence `j ↦ T(d+j, j)`, `j >= 0` (lines parallel to the right border; the right border
  `j ↦ T(j,j)` is diagonal `0`). Antidiagonals and rows are finite, and the "middle diagonal"
  `T(2k,k)` of Theorem 1 is the all-zero line, so neither can be meant in Conjecture 4.
* "Permutation of the nonnegative integers" is `Function.Bijective` as a map `ℕ → ℕ`.
  "A permutation of the right border" is read literally: there is a bijection `σ : ℕ → ℕ` with
  `T(d+j, j) = T(σ j, σ j)` for all `j`. The relative clause "which gives the nonnegative
  integers" is the entry's formula `T(n,n) = n` (right border A001477); we include it as a
  conjunct, so that, taken together, Conjecture 4 says every diagonal is a permutation of the
  nonnegative integers (given `T(n,n) = n`, the third conjunct is equivalent to
  `Function.Bijective fun j => T (d+j) j`). That conjunct is an easy induction (the first cell
  `(n,n)` of row `n` has earlier cells only on its diagonal, the right border), so it adds nothing
  open.
-/

namespace OMA.S_oeis_a288530

/-- The cell `(n, k)` of term `t` (from `0`) in the filling order: move one column to the left
in the current row, or start the next row at its right end `(n + 1, n + 1)`. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | t + 1 => if 0 < (pos t).2 then ((pos t).1, (pos t).2 - 1) else ((pos t).1 + 1, (pos t).1 + 1)

/-- Cells `p` and `q` share a row, a column, a diagonal or an antidiagonal. -/
def onLine (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + q.2 = q.1 + p.2 ∨ p.1 + p.2 = q.1 + q.2

instance (p q : ℕ × ℕ) : Decidable (onLine p q) := by
  unfold onLine
  infer_instance

/-- The least nonnegative integer not in `s`. -/
def mex (s : Finset ℕ) : ℕ :=
  Nat.find (Infinite.exists_notMem_finset s)

/-- The term placed at cell `p` after the terms `l` (as `(cell, value)` pairs): the least
nonnegative integer different from every value in `l` whose cell is on a line through `p`. -/
def next (l : List ((ℕ × ℕ) × ℕ)) (p : ℕ × ℕ) : ℕ :=
  mex ((l.filter fun e => onLine e.1 p).map Prod.snd).toFinset

/-- The first `t` terms, newest first, as `(cell, value)` pairs. -/
def terms : ℕ → List ((ℕ × ℕ) × ℕ)
  | 0 => []
  | t + 1 => (pos t, next (terms t) (pos t)) :: terms t

/-- Term `t` (offset `0`) of the flat sequence A288530; it sits at cell `pos t`. -/
def a (t : ℕ) : ℕ := next (terms t) (pos t)

/-- `T(n, k)` for `0 <= k <= n`: row `n` is read from `k = n` down to `k = 0`. -/
def T (n k : ℕ) : ℕ := a (n * (n + 1) / 2 + (n - k))

/-- Conjectures 3 and 4 of OEIS A288530 (with the right border `T(n,n) = n` named in
Conjecture 4): every column `j ↦ T(k+j, k)` is a permutation of the nonnegative integers, and
every diagonal `j ↦ T(d+j, j)` is a permutation of the right border `j ↦ T(j, j)`, which is the
sequence of nonnegative integers. -/
theorem main :
    (∀ k : ℕ, Function.Bijective fun j : ℕ => T (k + j) k) ∧
    (∀ n : ℕ, T n n = n) ∧
    (∀ d : ℕ, ∃ σ : ℕ → ℕ, Function.Bijective σ ∧ ∀ j : ℕ, T (d + j) j = T (σ j) (σ j)) := by
  sorry

end OMA.S_oeis_a288530
