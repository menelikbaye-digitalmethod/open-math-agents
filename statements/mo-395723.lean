import Mathlib

/-!
# A linear form on C[x,y] killing C[x] and C[y], built from point evaluations

Source: https://mathoverflow.net/questions/395723
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks whether, for polynomials f_1, ..., f_r in C[x,y], there is a nonzero
linear form on C[x,y] that vanishes on every subalgebra C[f_i] and is a linear combination
of point evaluations. This file formalizes ONLY the explicit example given in the question:
r = 2, f_1 = x, f_2 = y, and
L = ev_(0,0) - ev_(1,0) - ev_(0,1) + ev_(1,1).
We state that L is nonzero and that L vanishes on C[x] and on C[y] (that is, on every
polynomial p(x) and every polynomial p(y), not just on the powers f_i^m).
The general question (arbitrary f_i, criteria) is not formalized.
-/

namespace OMA.S_mo_395723

/-- The point evaluation `ev_(a,b)` as a linear form on `C[x,y]`. -/
noncomputable def ev (a b : ℂ) : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.aeval (R := ℂ) ![a, b]).toLinearMap

/-- `L = ev_(0,0) - ev_(1,0) - ev_(0,1) + ev_(1,1)`. -/
noncomputable def L : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  ev 0 0 - ev 1 0 - ev 0 1 + ev 1 1

theorem main : L ≠ 0 ∧
    (∀ p : Polynomial ℂ, L (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) p) = 0) ∧
    (∀ p : Polynomial ℂ, L (Polynomial.aeval (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) p) = 0) := by
  sorry

end OMA.S_mo_395723
