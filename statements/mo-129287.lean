import Mathlib

/-!
# Symmetry of the polynomial built from a symmetric polynomial and a univariate polynomial
Given a symmetric polynomial `p(x_1, ..., x_n)` and a univariate polynomial `u`, the question
defines `q(x_1, ..., x_{n+1}) = u(x_1) p(x_2, ..., x_{n+1}) + ... + u(x_{n+1}) p(x_1, ..., x_n)`
and remarks that it is easy to verify that `q` is symmetric. This file formalizes exactly that
remark (for polynomials over an arbitrary commutative ring): `q` is the sum over `i` of
`u(X_i) * p(X_j : j ≠ i)`, where `p` is evaluated on the remaining variables in increasing
order (via `Fin.succAbove`). The question about naming this construction is not formalized.

Source: https://mathoverflow.net/questions/129287

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_129287

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (p : MvPolynomial (Fin n) R) (u : Polynomial R),
    p.IsSymmetric →
    (∑ i : Fin (n + 1), Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) u *
      MvPolynomial.rename (Fin.succAbove i) p).IsSymmetric := by sorry

end OMA.S_mo_129287
