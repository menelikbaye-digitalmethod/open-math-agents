import Mathlib

/-!
# The sign in a discriminantal polynomial

For P(z)=z²-z, the roots are 0 and 1. Under the natural monic normalization,
the polynomial Q from the question is z-1, whose constant term is -1,
while the usual discriminant of P is 1. This checks the sign of the
question's constant-term assertion in this quadratic example.

Source: https://mathoverflow.net/questions/172071
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_172071

noncomputable def P : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.X
noncomputable def Q : Polynomial ℚ := Polynomial.X - 1

theorem main : P.eval 0 = 0 ∧ P.eval 1 = 0 ∧ Q.Monic ∧
    Q.eval ((0 - 1 : ℚ) ^ 2) = 0 ∧ Q.coeff 0 = -1 ∧ P.discr = 1 := by sorry

end OMA.S_mo_172071