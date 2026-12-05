import Mathlib

/-!
# A336186: Side lengths of top-left square blocks on a diagonally numbered 2D board with square sum

Source: https://oeis.org/A336186

`1, 17, 127, 1871, 13969, 205793, 1536463, 22635359, 168996961, 2489683697, …` (offset `1`):
positive integers `m` such that the sum of the integers in the top-left `m × m` square block of the
diagonally numbered 2D board (`1, 2, 4, 7, …` along row `0`; `3, 5, 8, …` along row `1`; etc.) is a
perfect square.

Conjectures (Colin Barker, Jul 11 2020):
* Generating function: `x * (1 + x) * (1 + 16 * x + x ^ 2) / (1 - 110 * x ^ 2 + x ^ 4)`.
* Recurrence: `a(n) = 110 * a(n - 2) - a(n - 4)` for all `n > 4`.

## Encoding

* `board r c` is the entry `(r + c) * (r + c + 1) / 2 + r + 1` at 0-indexed row `r`, column `c`
  of the diagonally numbered 2D board.
* `squareSum m` is the sum of `board r c` over `0 ≤ r < m`, `0 ≤ c < m` (A185505).
* `a n` (offset `1`, with `a 0 = 0`) is the `n`-th positive integer `m` with
  `IsSquare (squareSum m)`, defined via `Nat.nth`.
* `main` states both Colin Barker's recurrence `a n = 110 * a (n - 2) - a (n - 4)` (written as
  `(a n : ℤ) = 110 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ)` for `n > 4`) and the generating function
  identity `(1 - 110 * X ^ 2 + X ^ 4) * ∑ a(n) X^n = X * (1 + X) * (1 + 16 * X + X ^ 2)` in
  `PowerSeries ℤ`.
-/

namespace OMA.S_oeis_a336186

/-- Entry at 0-indexed row `r`, column `c` of the diagonally numbered 2D board. -/
def board (r c : ℕ) : ℕ :=
  (r + c) * (r + c + 1) / 2 + r + 1

/-- Sum of integers in the top-left `m × m` square block (A185505). -/
def squareSum (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, ∑ c ∈ Finset.range m, board r c

/-- A336186 (offset `1`, with `a 0 = 0`): `n`-th positive side length `m` whose `m × m` block
sum is a perfect square. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.nth (fun m => 1 ≤ m ∧ IsSquare (squareSum m)) n

theorem main :
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 110 * (a (n - 2) : ℤ) - (a (n - 4) : ℤ)) ∧
    (1 - 110 * PowerSeries.X ^ 2 + PowerSeries.X ^ 4) *
      PowerSeries.mk (fun n => (a n : ℤ)) =
      PowerSeries.X * (1 + PowerSeries.X) * (1 + 16 * PowerSeries.X + PowerSeries.X ^ 2) := by
  sorry

end OMA.S_oeis_a336186
