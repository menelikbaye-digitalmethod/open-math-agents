import Mathlib

/-!
# The discriminant of the norm of a based quadratic algebra

Owen Biesel, *A Norm Functor for Quadratic Algebras*,
the discriminant identity in Section 3 motivating Definition 3.1.
https://arxiv.org/abs/2104.15128

The based quadratic algebra with relation x² − Tx + N = 0 has
discriminant T² − 4N. The norm construction takes the norm of T
as its trace parameter and uses the shifted determinant polynomial
for its constant parameter. Its discriminant is the algebra norm
of the original discriminant.
-/

namespace OMA.S_arxiv_2104_15128

open Polynomial

noncomputable def normPolynomial {A B ι : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B) : A[X] :=
  (Matrix.of fun i j =>
    X * C (Algebra.leftMulMatrix b N i j) + C (Algebra.leftMulMatrix b (T ^ 2) i j)).det

theorem main : ∀ {A B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι A B) (T N : B),
    Algebra.norm A T ^ 2 - 4 * ((normPolynomial b T N).divX.eval (-4)) =
      Algebra.norm A (T ^ 2 - 4 * N) := by
  sorry

end OMA.S_arxiv_2104_15128
