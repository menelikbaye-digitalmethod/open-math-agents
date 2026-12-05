import Mathlib

/-!
# A115041: a(n) = y where A115038(x)^2 + prime(n) = y^A115039(n).

Source: https://oeis.org/A115041 (OEIS Foundation, CC BY-SA 4.0)
Credit: @marcusbuffett

Name of A115041, verbatim:
  a(n) = y where A115038(x)^2 + prime(n) = y^A115039(n).
Comment of A115041 (Cino Hilliard), verbatim:
  Conjecture: There will always be an x,y,n such that x^2 + p = y^n for all primes p.
Data: 3, 2, 3, 2, 3, 7, 3, 10, 3, 15, 2, 19, ...

Here A115038(n) is the smallest `x` such that `x² + prime(n)` is a perfect power, and A115039(n)
the greatest exponent `k` for which it is a `k`-th power, so the entry is defined at every index
exactly when the conjecture holds (`5² + 2 = 3³`, `1² + 3 = 2²`). The same conjecture is recorded
in the companion entry A115039, whose merged statement oeis-a115039 (by @ceejcake) is followed here.

Reading chosen: a perfect power is `yⁿ` with exponent `n ≥ 2` (exponent 1 would make the claim
empty), as in the entry's programs (`ispower`); `x` ranges over the natural numbers (`x = 0`
never helps, since a prime is not a perfect power), and `y ≥ 2` holds automatically since
`x² + p ≥ 2`.
-/

namespace OMA.S_oeis_a115041

/-- Every prime `p` has `x² + p = yⁿ` for some `x, y` and some exponent `n ≥ 2`. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ x y n : ℕ, 2 ≤ n ∧ x ^ 2 + p = y ^ n := by
  sorry

end OMA.S_oeis_a115041
