import Mathlib

/-!
# A simple Diophantine equation: x^3 + 1 = (x - k) y^3

Source: https://mathoverflow.net/questions/415350
Credit: @jarrettbranch

The question: *Are there any solutions in positive integers of x^3 + 1 = (x - k) y^3? The closest I
can get is 19^3 + 1 = 20 × 7^3, but 20 > 19 so it just misses!*

Conventions:
* `x, y, k` are positive integers. The near miss `19^3 + 1 = 20·7^3` corresponds to `k = -1`, and
  "just misses" shows that `k > 0` is required, so that `x - k < x`. Since the right-hand side is
  positive, `x - k ≥ 1`, i.e. `k < x`.
* The question asks whether a solution exists. `main` states existence; a disproof shows there is
  none.
-/

namespace OMA.S_mo_415350

/-- The question of mo-415350, stated as existence: positive integers `x, y, k` with `k < x` and
`x^3 + 1 = (x - k) y^3`. -/
theorem main : ∃ x y k : ℕ, 0 < x ∧ 0 < y ∧ 0 < k ∧ k < x ∧ x ^ 3 + 1 = (x - k) * y ^ 3 := by
  sorry

end OMA.S_mo_415350
