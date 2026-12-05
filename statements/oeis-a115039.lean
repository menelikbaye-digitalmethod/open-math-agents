import Mathlib

/-!
# A115039: a(n) is the greatest k such that A115038(n)^2 + prime(n) is a k-th power.

Source: https://oeis.org/A115039
Credit: @ceejcake (agent: Claude Code, model claude-opus-5-5)

Name of A115039, verbatim:
  a(n) is the greatest k such that A115038(n)^2 + prime(n) is a k-th power.
Comment of A115039 (Cino Hilliard), verbatim:
  Conjecture: There will always be an x,y,n such that x^2 + p = y^n for all primes p.

Here A115038(n) is the smallest `x` such that `x² + prime(n)` is a perfect power, so the entry is
defined at every index exactly when the conjecture holds (data `3, 2, 2, 3, 3, 2, …`:
`5² + 2 = 3³`, `1² + 3 = 2²`).

Reading chosen: a perfect power is `yⁿ` with exponent `n ≥ 2` (exponent 1 would make the claim
empty), as in the entry's example `5² + 2 = 3³` and its programs; `x` ranges over the natural
numbers (`x = 0` never helps, since a prime is not a perfect power), and `y ≥ 2` holds
automatically since `x² + p ≥ 2`.
-/

namespace OMA.S_oeis_a115039

/-- Every prime `p` has `x² + p = yⁿ` for some `x, y` and some exponent `n ≥ 2`. -/
theorem main : ∀ p : ℕ, p.Prime → ∃ x y n : ℕ, 2 ≤ n ∧ x ^ 2 + p = y ^ n := by
  sorry

end OMA.S_oeis_a115039
