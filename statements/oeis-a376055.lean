import Mathlib

/-!
# OEIS A376055: denominator minus numerator of the partial sums S(n) of A376052

Source: https://oeis.org/A376055
Credit: Sudharsan Rajendiran

A376052 is the lexicographically earliest sequence of positive integers `b(1), b(2), ...` such that
for every `n > 0`, `S(n) = Sum_{k = 1..n} 1/((2k+1) b(k)) < 1`. A376055(n) is the difference between
the denominator and the numerator of the reduced fraction `S(n)` (offset 1; e.g. `S(1) = 1/3` gives
`a(1) = 2`). The entry says that only the first 20 terms have been calculated, terms 15 through 20
are 1, and that it is a plausible conjecture that all subsequent terms are also 1. We state:
for all `n ≥ 15`, `a(n) = 1`.

Conventions: the greedy choice makes `b(n)` the least positive integer `m` with
`S(n-1) + 1/((2n+1) m) < 1`, which is exactly the lexicographically earliest condition; `S` is defined
by recursion with `S(0) = 0`, and the reduced fraction is read off with `Rat.num` and `Rat.den`.
-/

namespace OMA.S_oeis_a376055

/-- `S n` is the partial sum `Sum_{k = 1..n} 1/((2k+1) b(k))` for the greedy sequence `b = A376052`:
the next term `b(n+1)` is the least positive `m` keeping the sum below 1. -/
noncomputable def S : ℕ → ℚ
  | 0 => 0
  | n + 1 =>
    S n + 1 / ((2 * ((n : ℚ) + 1) + 1) *
      (sInf {m : ℕ | 0 < m ∧ S n + 1 / ((2 * ((n : ℚ) + 1) + 1) * (m : ℚ)) < 1} : ℕ))

/-- A376055(n): denominator minus numerator of `S(n)`. -/
noncomputable def a (n : ℕ) : ℤ :=
  ((S n).den : ℤ) - (S n).num

theorem main : ∀ n : ℕ, 15 ≤ n → a n = 1 := by
  sorry

end OMA.S_oeis_a376055
