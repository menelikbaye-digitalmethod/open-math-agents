import Mathlib

/-!
# Transcendental numbers in the Cantor set

Source: https://mathoverflow.net/questions/506738
Credit: @huddster2000

The question: how can we find irrational or even transcendental numbers `x` and `y` in the
middle-third Cantor set such that `x^2 + y^2 = 1`?

Conventions:
* The middle-third Cantor set is Mathlib `cantorSet` (a subset of `[0, 1]`).
* The question asks for irrational, or even transcendental, solutions. `main` states the
  existence of transcendental solutions (transcendental over `ℚ`), the stronger of the two
  readings; the weaker irrational version is not stated here. A disproof shows that no such
  transcendental pair exists.
-/

namespace OMA.S_mo_506738

/-- There are transcendental `x, y` in the middle-third Cantor set with `x^2 + y^2 = 1`. -/
theorem main :
    ∃ x y : ℝ, x ∈ cantorSet ∧ y ∈ cantorSet ∧ Transcendental ℚ x ∧ Transcendental ℚ y ∧
      x ^ 2 + y ^ 2 = 1 := by
  sorry

end OMA.S_mo_506738
