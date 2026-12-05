import Mathlib

/-!
# OEIS A323381: representations by the ternary form x^2 + 2y^2 + 5z^2 + xz

Source: https://oeis.org/A323381
Credit: Sudharsan Rajendiran

A323381(n) is the number of solutions to `n = x^2 + 2*y^2 + 5*z^2 + x*z` in integers. The OEIS
entry records that Rouse (2014) conjectures that the ternary quadratic form
`x^2 + 2y^2 + 5z^2 + xz` represents all positive odd integers, i.e. `a(n) > 0` for all odd `n > 0`.
We state the representability directly.

Conventions: `n` ranges over the odd natural numbers (these are exactly the positive odd integers);
`x, y, z` range over `ℤ`.
-/

namespace OMA.S_oeis_a323381

/-- The ternary quadratic form `x^2 + 2y^2 + 5z^2 + xz`. -/
def Q (x y z : ℤ) : ℤ := x ^ 2 + 2 * y ^ 2 + 5 * z ^ 2 + x * z

/-- Rouse: the form `x^2 + 2y^2 + 5z^2 + xz` represents every positive odd integer. -/
theorem main : ∀ n : ℕ, Odd n → ∃ x y z : ℤ, Q x y z = n := by
  sorry

end OMA.S_oeis_a323381
