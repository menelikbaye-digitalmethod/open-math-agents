import Mathlib

/-!
# OEIS A378550: indicator of sigma(n) ≥ 2n - 1

Source: https://oeis.org/A378550
Credit: Sudharsan Rajendiran

A378550(n) = 1 if `sigma(n) ≥ 2n - 1`, otherwise 0 (offset 1). It is conjectured in the OEIS entry
that `a(n) = A209229(n) + A294936(n)`, where A209229 is the characteristic function of the powers of
2 and A294936 is the characteristic function of the nondeficient numbers (those `n` whose aliquot
sum `sigma(n) - n` is at least `n`). (Equivalently: the only `n` with `sigma(n) = 2n - 1` are the
powers of 2.) We state the identity for every `n ≥ 1`.

Conventions: `sigma` is `ArithmeticFunction.sigma 1`; the inequality `sigma(n) ≥ 2n - 1` is written
`2 * n ≤ sigma n + 1` to avoid natural-number subtraction, and nondeficiency `sigma(n) - n ≥ n` is
written `2 * n ≤ sigma n`. Powers of 2 include `2^0 = 1`; the
exponent search is bounded by `k < n + 1`, which loses nothing since `k < 2^k`.
-/

namespace OMA.S_oeis_a378550

open ArithmeticFunction

/-- A378550(n): `1` if `sigma(n) ≥ 2n - 1`, otherwise `0`. -/
def a (n : ℕ) : ℕ := if 2 * n ≤ sigma 1 n + 1 then 1 else 0

/-- A209229(n): the characteristic function of the powers of 2. -/
def pow2Ind (n : ℕ) : ℕ := if ∃ k < n + 1, n = 2 ^ k then 1 else 0

/-- A294936(n): the characteristic function of the nondeficient numbers, `sigma(n) - n ≥ n`. -/
def nondefInd (n : ℕ) : ℕ := if 2 * n ≤ sigma 1 n then 1 else 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n = pow2Ind n + nondefInd n := by
  sorry

end OMA.S_oeis_a378550
