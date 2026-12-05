import Mathlib

/-!
The nearest-to-each-black-point heuristic in the question can fail even on
the real line with three colors. Let black be {0}, red {-10,11}, and blue
{10,11}. The nearest choices are -10 and 10; every ball containing them
has radius at least 10. Choosing 11 and 10 instead gives a ball of radius
11/2 containing all three selected points.

Source: https://mathoverflow.net/questions/235697
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235697

theorem main :
    |(-10 : ℝ) - 0| < |11 - 0| ∧ |(10 : ℝ) - 0| < |11 - 0| ∧
    (∀ c r : ℝ, |(-10 : ℝ) - c| ≤ r → |(10 : ℝ) - c| ≤ r → 10 ≤ r) ∧
    |(0 : ℝ) - 11 / 2| ≤ 11 / 2 ∧ |(11 : ℝ) - 11 / 2| ≤ 11 / 2 ∧
    |(10 : ℝ) - 11 / 2| ≤ 11 / 2 ∧ (11 / 2 : ℝ) < 10 := by sorry

end OMA.S_mo_235697