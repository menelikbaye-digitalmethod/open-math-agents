import Mathlib

/-!
# MathOverflow 215368: integral points on y^2 = x^(2n) + x - 3

Source: https://mathoverflow.net/questions/215368

For an integer `n > 2` let `f_n` be the curve `y^2 = x^(2n) + x - 3`. The asker notes that
`(3, 3^n)` and `(3, -3^n)` lie on `f_n` and asks (Q1): for all `n`, is there a third integral
point on `f_n` (one whose height is polynomially bounded in `s(f_n) = log 3`)? The asker expects
none, since `y` is close to `x^n`.

Formalization: `main` states the answer to Q1 in its strongest form. For every `n > 2`, the
integral points `(a, b)` of `f_n` are exactly `(3, 3^n)` and `(3, -3^n)`; in particular no third
integral point exists, whatever its height.
-/

namespace OMA.S_mo_215368

/-- The only integral points of `y^2 = x^(2n) + x - 3` (`n > 2`) are `(3, 3^n)` and `(3, -3^n)`. -/
theorem main : ∀ n : ℕ, 2 < n → ∀ a b : ℤ,
    (b ^ 2 = a ^ (2 * n) + a - 3 ↔ (a = 3 ∧ (b = 3 ^ n ∨ b = -3 ^ n))) := by
  sorry

end OMA.S_mo_215368
