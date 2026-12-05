import Mathlib

/-!
# Rational-polynomial norm characterization

Source: https://mathoverflow.net/questions/123122
Credit: @jaredwilder

READING CHOICES:
- The base ring is rational coefficients, exactly as specified by the source.
- Substitution f(x²) is polynomial composition with X squared.
- Substitution g(-x) is polynomial composition with negative X.
- The characterization is equivalence with a norm form a(x)² - x b(x)² over rational polynomials.
- This answers the algebraic characterization question, without claiming a complexity bound for a recognition algorithm.
-/

namespace OMA.S_mo_123122
open Polynomial

theorem main : ∀ f : ℚ[X],
    (∃ g : ℚ[X], f.comp (X ^ 2) = g * g.comp (-X)) ↔
      ∃ a b : ℚ[X], f = a ^ 2 - X * b ^ 2 := by
  sorry

end OMA.S_mo_123122
