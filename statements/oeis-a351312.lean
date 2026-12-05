import Mathlib

/-!
# OEIS A351312: every integer is x^4 + y^4 - z^2 with rationals x, y, z and 0 ≤ z ≤ |m|

Source: https://oeis.org/A351312
Credit: Sudharsan Rajendiran

A351312(n) (offset 0) is the least positive integer `m` such that `m^4 n = x^4 + y^4 - z^2` for
some nonnegative integers `x, y, z` with `z ≤ m^2 n`. Zhi-Wei Sun conjectured (Feb 06 2022) that
any integer `m` can be written as `x^4 + y^4 - z^2` with rational numbers `x, y, z` and `z ≤ |m|`,
noting that this implies the existence of `a(n)` for all `n ≥ 0`.

Conventions: `z` is taken nonnegative, `0 ≤ z ≤ |m|`, as in the definition of the sequence
(where `z` is a nonnegative integer); without `0 ≤ z` the bound would be vacuous, since `z`
may be replaced by `-z`, and the implication to the existence of `a(n)` (clearing denominators)
uses `z ≥ 0`.
-/

namespace OMA.S_oeis_a351312

theorem main : ∀ m : ℤ, ∃ x y z : ℚ,
    (m : ℚ) = x ^ 4 + y ^ 4 - z ^ 2 ∧ 0 ≤ z ∧ z ≤ |(m : ℚ)| := by
  sorry

end OMA.S_oeis_a351312
