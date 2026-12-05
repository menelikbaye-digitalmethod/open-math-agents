import Mathlib

/-!
# A shifted fifth cyclotomic polynomial

The question notes that 1+X+⋯+X⁴ is not Eisenstein at 5 but becomes
Eisenstein after X ↦ X+1. We verify the displayed shift in a form showing
that all lower coefficients are divisible by 5, and verify that its constant
coefficient 5 is not divisible by 25 while the original constant 1 is not
divisible by 5.

Source: https://mathoverflow.net/questions/239284
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_239284

open Polynomial

theorem main :
    ((X+1)^4+(X+1)^3+(X+1)^2+(X+1)+1 : ℤ[X]) =
      X^4+5*(X^3+2*X^2+2*X+1) ∧
    ¬ (25 : ℤ) ∣ 5 ∧ ¬ (5 : ℤ) ∣ 1 := by sorry

end OMA.S_mo_239284