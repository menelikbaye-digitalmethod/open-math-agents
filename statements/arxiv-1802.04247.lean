import Mathlib

/-!
# The Jacobian conjecture

Source: https://arxiv.org/abs/1802.04247
(Some arithmetic aspects of polynomial maps)
Credit: @faddat

From the abstract: the Jacobian conjecture is a well-known open problem in affine
algebraic geometry that asks if any polynomial endomorphism of the affine space
A^n over C (n >= 2) with jacobian 1 is an automorphism.

A polynomial endomorphism of A^n is given by n polynomials F_1, ..., F_n in n variables;
its jacobian is the determinant of the matrix of partial derivatives (d F_i / d x_j); it
is an automorphism if it has a polynomial inverse, that is, there are polynomials
G_1, ..., G_n with F o G = G o F = identity.
-/

namespace OMA.S_arxiv_1802_04247

open MvPolynomial in
/-- The Jacobian conjecture: a polynomial map `F : ℂ^n → ℂ^n` (`n ≥ 2`) whose Jacobian
determinant is `1` has a polynomial two-sided inverse `G`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∀ F : Fin n → MvPolynomial (Fin n) ℂ,
    (Matrix.of (fun i j : Fin n => pderiv j (F i))).det = 1 →
    ∃ G : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ i, bind₁ F (G i) = X i) ∧ (∀ i, bind₁ G (F i) = X i) := by
  sorry

end OMA.S_arxiv_1802_04247
