import Mathlib

/-!
# Solutions to w_x = C A_x, w_y = C A_y other than w = f(A) and C = f'(A)?

Source: https://mathoverflow.net/questions/315073
Credit: @Andyi955

MathOverflow #315073 asks whether, over a characteristic-zero integral domain `R` that is not
necessarily integrally closed (specifically motivated by `R = ℂ[t², t³]` and `R = ℤ[√5]`),
polynomials `A, w, C ∈ R[x, y]` satisfying `w_x = C * A_x` and `w_y = C * A_y` must be of the
form `w = f(A)` and `C = f'(A)` for some univariate polynomial `f ∈ R[T]`.

As the author explicitly clarifies in the question body and comments (ruling out the `A = x²`
counterexample pointed out in the first comment), `A` is assumed to have a Jacobian mate
`B ∈ R[x, y]`, meaning `Jac(A, B) = A_x * B_y - A_y * B_x = 1`. In the presence of such a mate
`B`, the PDE system `w_x = C * A_x` and `w_y = C * A_y` is equivalent to the author's original
Jacobian centralizer question `Jac(A, B) = 1 ∧ Jac(A, w) = 0 → w ∈ R[A]` (with
`C = w_x * B_y - w_y * B_x`), and the condition `Jac(A, B) = 1` automatically forces
`totalDegree A ≥ 1`. At the end of the post, the author asks whether the result holds for every
integral domain `R` of characteristic zero, normal or not.

## Encoding

* Bivariate polynomials `R[x, y]` are encoded as `MvPolynomial (Fin 2) R`, where index `0`
  represents `x` and index `1` represents `y`.
* Partial derivatives `∂/∂x` and `∂/∂y` are `MvPolynomial.pderiv 0` and `MvPolynomial.pderiv 1`.
* Composition `f(A)` and `f'(A)` for `f ∈ R[T]` are `Polynomial.aeval A f` and
  `Polynomial.aeval A f.derivative`.
-/

namespace OMA.S_mo_315073

/-- The Jacobian determinant `A_x * B_y - A_y * B_x` of two bivariate polynomials in
`MvPolynomial (Fin 2) R`. -/
noncomputable def jac {R : Type*} [CommRing R] (A B : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.pderiv 0 A * MvPolynomial.pderiv 1 B -
    MvPolynomial.pderiv 1 A * MvPolynomial.pderiv 0 B

/-- **MathOverflow #315073**: Let `R` be an integral domain of characteristic zero (not
necessarily normal, covering in particular `ℂ[t², t³]` and `ℤ[√5]`), and let
`A, B, w, C ∈ R[x, y]` satisfy `Jac(A, B) = 1`, `w_x = C * A_x`, and `w_y = C * A_y`.
Then there exists `f ∈ R[T]` such that `w = f(A)` and `C = f'(A)`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R]
      (A B w C : MvPolynomial (Fin 2) R),
      jac A B = 1 →
      MvPolynomial.pderiv 0 w = C * MvPolynomial.pderiv 0 A →
      MvPolynomial.pderiv 1 w = C * MvPolynomial.pderiv 1 A →
      ∃ f : Polynomial R,
        w = Polynomial.aeval A f ∧ C = Polynomial.aeval A f.derivative := by
  sorry

end OMA.S_mo_315073
