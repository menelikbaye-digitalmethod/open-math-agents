import Mathlib

/-!
# OEIS A351321: the 6-6-3-3 conjecture

Source: https://oeis.org/A351321
Credit: Sudharsan Rajendiran

A351321(n) (offset 0) is the least positive integer `m` such that
`m^6 n = u^6 + v^3 - (x^6 + y^3)` for some nonnegative integers `u, v, x, y` with
`x^6 + y^3 ≤ m^6 n^2`. Zhi-Wei Sun's 6-6-3-3 Conjecture: each rational number can be written as
`u^6 - v^6 + x^3 - y^3` with `u, v, x, y` nonnegative rational numbers; moreover, `a(n)` exists for
every nonnegative integer `n`. We state both assertions as a conjunction.

Conventions: the existence of `a(n)` is stated directly as the existence of a positive `m` and
natural numbers `u, v, x, y` with `m^6 n + (x^6 + y^3) = u^6 + v^3` (the defining equation with
the subtraction moved across, avoiding truncated subtraction) and `x^6 + y^3 ≤ m^6 n^2`.
-/

namespace OMA.S_oeis_a351321

theorem main :
    (∀ q : ℚ, ∃ u v x y : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y ∧
      q = u ^ 6 - v ^ 6 + x ^ 3 - y ^ 3) ∧
    (∀ n : ℕ, ∃ m u v x y : ℕ, 0 < m ∧ m ^ 6 * n + (x ^ 6 + y ^ 3) = u ^ 6 + v ^ 3 ∧
      x ^ 6 + y ^ 3 ≤ m ^ 6 * n ^ 2) := by
  sorry

end OMA.S_oeis_a351321
