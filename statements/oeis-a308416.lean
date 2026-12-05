import Mathlib

/-!
# OEIS A308416: values of m for which 2p + m is never a square for a prime p

Source: https://oeis.org/A308416
Credit: Sudharsan Rajendiran

A308416 (offset 1) lists the values of `m` for which `2p + m` cannot be a square when `p` is a prime:
`1, 4, 8, 9, 13, 16, 17, 20, ...`. Jinyuan Wang conjectured (Jul 23 2019) that for `k > 0` and
`1 ≤ j ≤ k`:
`a(2k^2 - 2j + 1) = 4k^2 + 4k - 4j - 3`, `a(2k^2 - 2j + 2) = 4k^2 + 4k - 4j`,
`a(2k^2 + 2k - 2j + 1) = 4k^2 + 8k - 4j` and `a(2k^2 + 2k - 2j + 2) = 4k^2 + 8k - 4j + 1`.
We state the four formulas as a conjunction, for all `k ≥ 1` and `1 ≤ j ≤ k`.

Conventions: the terms are the positive integers `m` such that `2p + m` is not a perfect square for
any prime `p` (the data start at `1`, so `m` ranges over positive integers). `a n` is the `n`-th
such `m` in increasing order, i.e. `Nat.nth P (n - 1)`. All quantities are natural numbers; every
subtraction above is nonnegative for `k ≥ 1`, `1 ≤ j ≤ k` (we write `4k^2 + 4k - 4j - 3` as
`4k^2 + 4k - (4j + 3)`, whose value is at least `1`). Checked numerically for all indices with values
up to about `2950`.
-/

namespace OMA.S_oeis_a308416

/-- `m` is a term: `m > 0` and `2p + m` is not a square for any prime `p`. -/
def P (m : ℕ) : Prop := 0 < m ∧ ∀ p : ℕ, p.Prime → ¬ IsSquare (2 * p + m)

/-- A308416(n) for `n ≥ 1`: the `n`-th term. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- Conjecture (Jinyuan Wang): the four closed forms for the terms. -/
theorem main : ∀ k j : ℕ, 1 ≤ k → 1 ≤ j → j ≤ k →
    a (2 * k ^ 2 - 2 * j + 1) = 4 * k ^ 2 + 4 * k - (4 * j + 3) ∧
    a (2 * k ^ 2 - 2 * j + 2) = 4 * k ^ 2 + 4 * k - 4 * j ∧
    a (2 * k ^ 2 + 2 * k - 2 * j + 1) = 4 * k ^ 2 + 8 * k - 4 * j ∧
    a (2 * k ^ 2 + 2 * k - 2 * j + 2) = 4 * k ^ 2 + 8 * k - 4 * j + 1 := by
  sorry

end OMA.S_oeis_a308416
