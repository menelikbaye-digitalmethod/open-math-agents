import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A unitriangular embedding for a nilpotent polynomial group law

Source: https://mathoverflow.net/questions/477448
Question by Dmitri Scheglov, 22 August 2024 (CC BY-SA 4.0).
Formalization: @momiji555, using Codex (gpt-6.1-sol).

This states Question 1 in all dimensions. The follow-up asks for an explicit
algorithm and is not asserted here. The comments clarify that the embedding
is to be polynomial, not merely an abstract group injection.

Real affine n-space is represented by `Fin n → ℝ`. Its group structure is
arbitrary: the identity need not be the zero vector. Polynomial multiplication
and inversion express the algebraic group structure on this affine space.
No degree bound or bound on the nilpotency class is imposed. The group operations
are selected explicitly from groupLaw, rather than inferred pointwise on functions.

The matrix entries are real coordinate polynomials. Coordinate recovery by
polynomials in the matrix entries expresses a closed algebraic embedding:
it gives a regular inverse on the image and makes the coordinate-ring map
surjective. In particular it implies injectivity. The image lies in the
upper unitriangular group, with the usual row/column convention.
-/

namespace OMA.S_mo_477448

/-- Both operations of an algebraic group on real affine space are polynomial. -/
def PolynomialGroupLaw (n : ℕ) (groupLaw : Group (Fin n → ℝ)) : Prop :=
  ∃ (mulPoly : Fin n → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (invPoly : Fin n → MvPolynomial (Fin n) ℝ),
    (∀ (x y : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (Sum.elim x y) (mulPoly i) = (groupLaw.mul x y) i) ∧
    (∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval x (invPoly i) = (groupLaw.inv x) i)

/-- Evaluate the polynomial entries of a matrix at a point of affine space. -/
noncomputable def matrixMap {n m : ℕ}
    (entry : Fin m → Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => MvPolynomial.eval x (entry i j)

/-- Upper triangular, with every diagonal entry equal to one. -/
def IsUnitriangular {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.IsUpperTriangular ∧ ∀ i : Fin m, A i i = 1

/-- A polynomial group homomorphism with polynomial inverse on its image. -/
def HasUnitriangularEmbedding (n m : ℕ) (groupLaw : Group (Fin n → ℝ)) : Prop :=
  ∃ (entry : Fin m → Fin m → MvPolynomial (Fin n) ℝ)
    (recover : Fin n → MvPolynomial (Fin m × Fin m) ℝ),
    (∀ x : Fin n → ℝ, IsUnitriangular (matrixMap entry x)) ∧
    matrixMap entry groupLaw.one = 1 ∧
    (∀ x y : Fin n → ℝ,
      matrixMap entry (groupLaw.mul x y) = matrixMap entry x * matrixMap entry y) ∧
    (∀ (x : Fin n → ℝ) (i : Fin n),
      MvPolynomial.eval (fun ij : Fin m × Fin m => matrixMap entry x ij.1 ij.2) (recover i) = x i)

theorem main :
    ∀ (n : ℕ) (groupLaw : Group (Fin n → ℝ)),
      PolynomialGroupLaw n groupLaw →
      @Group.IsNilpotent (Fin n → ℝ) groupLaw →
      ∃ m : ℕ, 0 < m ∧ HasUnitriangularEmbedding n m groupLaw := by
  sorry

end OMA.S_mo_477448
