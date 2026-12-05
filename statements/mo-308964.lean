import Mathlib

/-!
# No rational points on x^n + a = y^2 for all n > 4?

Source: https://mathoverflow.net/questions/308964
Credit: @jarrettbranch

The question: *Is there rational (or better integer) a such that for all n>4, x^n+a=y^2 has no
rational points?*

Conventions:
* A rational point is a pair `(x, y) ∈ ℚ²` with `x^n + a = y^2`. `main` states the affirmative
  answer to the basic (rational `a`) form of the question.
-/

namespace OMA.S_mo_308964

/-- The question of mo-308964, in the affirmative: some rational `a` makes `x^n + a = y^2` have no
rational solutions for every `n > 4`. -/
theorem main : ∃ a : ℚ, ∀ n : ℕ, 4 < n → ¬ ∃ x y : ℚ, x ^ n + a = y ^ 2 := by
  sorry

end OMA.S_mo_308964
