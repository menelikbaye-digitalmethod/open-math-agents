import Mathlib

/-!
# The two-dimensional Centralizer Conjecture for automorphism pairs

Source: https://arxiv.org/abs/1802.04685, Theorem 3.4 (Vered Moskowicz,
"The two-dimensional Centralizer Conjecture")

Let D be a commutative integral domain of characteristic zero and let A, B, w be polynomials in
D[x, y]. Write Jac(P, Q) = P_x Q_y - P_y Q_x. Suppose that Jac(A, B) is a unit of D (that is,
A, B is a Jacobian pair), that Jac(A, w) = 0 (w lies in the centralizer of A with respect to
the Jacobian), and that the D-algebra endomorphism of D[x, y] sending (x, y) to (A, B) is an
automorphism. Then w lies in D[A], that is, w is a polynomial in A with coefficients in D.

Modelling notes. D[x, y] is `MvPolynomial (Fin 2) D` with x = `X 0` and y = `X 1`, and the
partial derivatives are `MvPolynomial.pderiv`. The endomorphism (x, y) -> (A, B) is
`MvPolynomial.aeval ![A, B]`, and it is an automorphism exactly when it is bijective. Membership
of w in D[A] is stated as w being the evaluation at A of a one-variable polynomial over D.
The hypothesis on Jac(A, B) is kept as in the paper, although it follows from the automorphism
hypothesis.

This is the automorphism-pair special case proved in the paper. The paper's conjecture (the
same statement without the automorphism hypothesis, Conjecture 3.2) is not what is stated here.
-/

namespace OMA.S_arxiv_1802_04685

open MvPolynomial

/-- The Jacobian `Jac(P, Q) = P_x Q_y - P_y Q_x` of two polynomials in `D[x, y]`. -/
noncomputable def jac {D : Type*} [CommRing D] (P Q : MvPolynomial (Fin 2) D) :
    MvPolynomial (Fin 2) D :=
  pderiv 0 P * pderiv 1 Q - pderiv 1 P * pderiv 0 Q

theorem main : ∀ (D : Type*) [CommRing D] [IsDomain D] [CharZero D]
    (A B w : MvPolynomial (Fin 2) D),
    (∃ d : D, IsUnit d ∧ jac A B = C d) →
    jac A w = 0 →
    Function.Bijective
      (aeval ![A, B] : MvPolynomial (Fin 2) D →ₐ[D] MvPolynomial (Fin 2) D) →
    ∃ p : Polynomial D, w = Polynomial.aeval A p := by
  sorry

end OMA.S_arxiv_1802_04685
