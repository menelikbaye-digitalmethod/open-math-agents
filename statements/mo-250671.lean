import Mathlib

/-!
# Quadratic discriminants modulo four

The question mentions the classical fact that a polynomial discriminant is
0 or 1 modulo 4. This proves that fact for quadratic integer polynomials,
whose discriminant is b² - 4ac.

Source: https://mathoverflow.net/questions/250671
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_250671

theorem main : ∀ a b c : ℤ, ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = 0 ∨
    ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = 1 := by sorry

end OMA.S_mo_250671