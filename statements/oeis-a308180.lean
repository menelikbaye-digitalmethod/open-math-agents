import Mathlib

/-!
# OEIS A308180: main diagonal of the queen-scan triangle A308178

Source: https://oeis.org/A308180
Credit: Sudharsan Rajendiran

A308178 scans an infinite 45-degree triangular chessboard (cells `(x, y)` with `0 <= y <= x`) by
upwards antidiagonals, filling each cell with the smallest nonnegative number that cannot be seen
by a chess queen at `(x, y)`, i.e. that does not occur in an earlier filled cell in the same row,
column or diagonal. A308180 is its main diagonal `n ↦ T(n, n)`: `0, 3, 5, 2, 1, 6, 7, 11, 4, ...`;
it is a permutation of the nonnegative integers (a theorem stated in the entry). N. J. A. Sloane
conjectured (May 2019) that there is a unique fixed point at `n = 0`, and that the positive
integers form one cycle `(... 59 27 15 9 12 13 8 4 1 3 2 5 6 7 11 14 17 23 30 16 ...)`.

Formalization conventions.
* Antidiagonal `d` consists of the cells `(x, y)` with `x + y = d` and `y <= x`; it is read
  upwards, i.e. by increasing `y` (so `(2,0), (1,1)` on antidiagonal `2`, matching the example).
  A cell `(x', y')` is filled before `(x, y)` if `x' + y' < x + y`, or `x' + y' = x + y` and
  `y' < y`.
* Two cells share a queen line if they have the same `x`, the same `y`, the same `x - y` or the
  same `x + y`. All earlier cells on a line count (no blocking); with this reading the greedy rule
  reproduces the 33 listed terms of A308178 and the 26 listed terms of A308180.
* The array is characterized by the greedy rule at every cell of the board (this determines it
  uniquely, by induction along the scan order); we state the claim for every `T` obeying it, with
  `f n = T n n`.
* One cycle means a single orbit: for all positive `m, n`, some iterate of `f` sends `m` to `n` or
  `n` to `m`. We also state `f 0 = 0` and that `0` is the only fixed point.
-/

namespace OMA.S_oeis_a308180

/-- Cell `(x', y')` is filled before cell `(x, y)`: antidiagonals in increasing order, each read
upwards (increasing `y`). -/
def Precedes (x' y' x y : ℕ) : Prop :=
  x' + y' < x + y ∨ (x' + y' = x + y ∧ y' < y)

/-- Cells `(x', y')` and `(x, y)` lie on a common row, column or diagonal. -/
def SameLine (x' y' x y : ℕ) : Prop :=
  x' = x ∨ y' = y ∨ x' + y = x + y' ∨ x' + y' = x + y

/-- `T` obeys the greedy rule of A308178 at every cell `(x, y)` with `y <= x`. -/
def IsQueenTriangle (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, y ≤ x →
    T x y = sInf {v : ℕ | ∀ x' y' : ℕ, y' ≤ x' →
      Precedes x' y' x y → SameLine x' y' x y → T x' y' ≠ v}

theorem main :
    ∀ T : ℕ → ℕ → ℕ, IsQueenTriangle T →
      (T 0 0 = 0) ∧ (∀ n : ℕ, T n n = n → n = 0) ∧
      (∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
        ∃ k : ℕ, (fun i => T i i)^[k] m = n ∨ (fun i => T i i)^[k] n = m) := by
  sorry

end OMA.S_oeis_a308180
