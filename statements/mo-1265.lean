import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Ring.Nat

/-!
# The existence of primitive and sufficiently ample line bundles on K3 surfaces?

Source: https://mathoverflow.net/questions/1265 (asked in October 2009).
Credit: @yhay81

The answer reduces the question to line bundles of self-intersection `4k² + 6k = 2k(2k + 3)`.
In the comments on the answer, one comment argues that `2k(2k + 3)` is never a square ("So I
would say that number is never a square"), and the answerer replies "I agree that it is never
a square".

Stated here: that number-theoretic claim: for every integer `k ≥ 1`, `2k(2k + 3)` is not a
perfect square. (For `k = 0` it is `0 = 0²`, so `k ≥ 1` is needed.)

Not stated here: the question on `r`-very ample primitive line bundles on K3 surfaces of Picard
number one, and the answer's deformation argument.
-/

namespace OMA.S_mo_1265

/-- `2k(2k+3)` is never a perfect square for `k ≥ 1`. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ¬ ∃ m : ℕ, 2 * k * (2 * k + 3) = m ^ 2 := by
  sorry

end OMA.S_mo_1265
