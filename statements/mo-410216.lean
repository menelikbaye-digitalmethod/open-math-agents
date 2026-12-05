import Mathlib

/-!
# A reducible sum of squares of coprime polynomials

For the n = 1 case of the question, take f = X² - 2 and g = 2X over ℚ.
They are coprime, but f² + g² = X⁴ + 4 factors into the two nonconstant
quadratics X² - 2X + 2 and X² + 2X + 2. This is a single explicit example;
it does not address the question of infinitely many exponents.

Source: https://mathoverflow.net/questions/410216
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_410216

theorem main : let X : Polynomial ℚ := Polynomial.X
    IsCoprime (X ^ 2 - 2) (2 * X) ∧
    ((X ^ 2 - 2) ^ 2 + (2 * X) ^ 2 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)) ∧
    ¬ IsUnit (X ^ 2 - 2 * X + 2) ∧ ¬ IsUnit (X ^ 2 + 2 * X + 2) := by sorry

end OMA.S_mo_410216