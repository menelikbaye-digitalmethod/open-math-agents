import Mathlib

/-!
# Reciprocal factorization for quadratic polynomials

The question asks which rational polynomials f admit f(t + t⁻¹) =
g(t)g(t⁻¹). This gives an explicit family: for every quadratic polynomial
g(t) = a + bt + ct², the corresponding polynomial is
f(x) = a² + b² + c² - 2ac + b(a+c)x + acx².

Source: https://mathoverflow.net/questions/262054
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_262054

theorem main : ∀ a b c t : ℚ, t ≠ 0 →
    a ^ 2 + b ^ 2 + c ^ 2 - 2 * a * c +
      b * (a + c) * (t + t⁻¹) + a * c * (t + t⁻¹) ^ 2 =
    (a + b * t + c * t ^ 2) * (a + b * t⁻¹ + c * (t⁻¹) ^ 2) := by sorry

end OMA.S_mo_262054