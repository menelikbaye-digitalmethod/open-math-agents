import Mathlib

/-!
# OEIS A274318: main diagonal of the infinite Sudoku-type array A269526

Source: https://oeis.org/A274318
Credit: Sudharsan Rajendiran

A274318(n) = T(n, n) (offset 1), where T is the square array A269526 (`n, k ≥ 1`), read by
antidiagonals upwards, in which each term is the least positive integer such that no row,
column, diagonal (slope -1) or antidiagonal (slope +1) contains a repeated term. The entry
records the conjecture that A274318 is a permutation of the positive integers. (A269526 proves
this for every row and every column; for diagonals it is left open.)

Conventions: cells are pairs `(n, k)` of positive integers. The filling order is by
antidiagonals `n + k = 2, 3, ...`, each read upwards, i.e. from the cell with largest `n` to
the cell with `n = 1`. A cell `(n', k')` precedes `(n, k)` when `n' + k' < n + k`, or
`n' + k' = n + k` and `n' > n`. Two cells share a line when they lie in the same row
(`n' = n`), column (`k' = k`), antidiagonal (`n' + k' = n + k`) or diagonal
(`n' - k' = n - k`, written `n' + k = n + k'`). The greedy rule says `T n k` is the least
positive integer different from `T n' k'` for every preceding cell `(n', k')` sharing a line
with `(n, k)`. Since the filling order is a well-order, this rule determines `T` on positive
cells uniquely; we state the conjecture for every `T` satisfying it.
-/

namespace OMA.S_oeis_a274318

/-- Cell `(n', k')` is filled before cell `(n, k)`: antidiagonals in increasing order, each
read upwards (decreasing row index). -/
def Precedes (n' k' n k : ℕ) : Prop :=
  n' + k' < n + k ∨ (n' + k' = n + k ∧ n < n')

/-- Cells `(n', k')` and `(n, k)` lie in a common row, column, antidiagonal or diagonal. -/
def SameLine (n' k' n k : ℕ) : Prop :=
  n' = n ∨ k' = k ∨ n' + k' = n + k ∨ n' + k = n + k'

/-- `T` satisfies the greedy rule of A269526 at every cell with `n, k ≥ 1`. -/
def IsSudokuArray (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
    T n k = sInf {v : ℕ | 1 ≤ v ∧ ∀ n' k' : ℕ, 1 ≤ n' → 1 ≤ k' →
      Precedes n' k' n k → SameLine n' k' n k → T n' k' ≠ v}

/-- The main diagonal `n ↦ T(n, n)` (`n ≥ 1`) is a permutation of the positive integers:
injective on `n ≥ 1` and attaining every positive integer. -/
theorem main :
    ∀ T : ℕ → ℕ → ℕ, IsSudokuArray T →
      (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → T n n = T m m → n = m) ∧
      (∀ v : ℕ, 1 ≤ v → ∃ n : ℕ, 1 ≤ n ∧ T n n = v) := by
  sorry

end OMA.S_oeis_a274318
