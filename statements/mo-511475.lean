import Mathlib

/-!
# Failure of reduced norm surjectivity when the Witt ideal has cube zero

Source: https://mathoverflow.net/questions/511475 (GreginGre, 2026-05-20; CC BY-SA).
Credit: @Toolbloxindex

The question asks for an example over some field $F$ of characteristic different from $2$.
“Question. Assume that $I^3(F)=0$. Does there exists a central simple $F$-algebra $A$ of $2$-primary index such that the reduced norm $\Nrd_A$ is not surjective ?”

Conventions: The field and algebra carriers are types in a common universe. Characteristic different
from $2$ is expressed by $(2 : F) \ne 0$. The condition $I(F)^3=0$ on the fundamental ideal of
the Witt ring of nonsingular quadratic forms is expressed by requiring every three-fold Pfister
form with parameters in $F^\times$ to be hyperbolic, using Mathlib quadratic forms and isometries on
the eight coordinates indexed by `Fin 8`. Mathlib's `CSA` bundles finite-dimensional unital
associative $F$-algebras satisfying `Algebra.IsCentral` and `IsSimpleRing`.
The index is the degree of the central division algebra in a matrix presentation of $A$.
The degree is the positive square root of the division algebra's dimension over $F$.
The exponent in $2^k$ is natural, including zero, and matrix sizes are positive naturals with
coordinates indexed by `Fin`. The reduced norm is the determinant in a matrix splitting over
Mathlib's algebraic closure of $F$. Its values on units are compared with the images of units of
$F$ in that closure.

Not stated here: The background surjectivity results for fields of $2$-cohomological dimension
at most $2$, including the finite extension case, and for algebras of exponent $2$ when
$I(F)^3=0$, or the implication from $2$-cohomological dimension at most $2$ to $I(F)^3=0$.
-/

namespace OMA.S_mo_511475

open scoped TensorProduct

universe u

/-- The diagonal coefficients of the tensor product of the binary forms
`⟨1, -a⟩`, `⟨1, -b⟩` and `⟨1, -c⟩`. -/
def pfisterCoefficients {F : Type u} [CommRing F] (a b c : F) : Fin 8 → F :=
  ![1, -a, -b, a * b, -c, a * c, b * c, -(a * b * c)]

/-- Vanishing of the cube of the fundamental Witt ideal in characteristic different from two:
every three-fold Pfister form is isometric to the sum of four hyperbolic planes. -/
def I3Vanishes (F : Type u) [Field F] : Prop :=
  ∀ a b c : Fˣ,
    Nonempty
      ((QuadraticMap.weightedSumSquares F (pfisterCoefficients (a : F) (b : F) (c : F))).IsometryEquiv
        (QuadraticMap.weightedSumSquares F (![1, -1, 1, -1, 1, -1, 1, -1] : Fin 8 → F)))

/-- A central simple algebra has two-primary index if its central division representative
has degree a power of two. -/
def HasTwoPrimaryIndex (F : Type u) [Field F] (A : CSA.{u, u} F) : Prop :=
  ∃ (D : Type u) (_ : DivisionRing D) (_ : Algebra F D),
    Algebra.IsCentral F D ∧ FiniteDimensional F D ∧
      ∃ (k m : ℕ), 0 < m ∧ Module.finrank F D = (2 ^ k) ^ 2 ∧
        Nonempty (A ≃ₐ[F] Matrix (Fin m) (Fin m) D)

/-- The value of the reduced norm of a unit, computed in the algebraic closure
using a matrix splitting after extension of scalars. -/
noncomputable def reducedNormInClosure (F A : Type u) [Field F] [Ring A] [Algebra F A]
    {n : ℕ} (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
      Matrix (Fin n) (Fin n) (AlgebraicClosure F)) (a : Aˣ) : AlgebraicClosure F :=
  Matrix.det (splitting (Algebra.TensorProduct.includeRight (R := F) (A := AlgebraicClosure F)
    (a : A)))

theorem main :
    ∃ (F : Type u) (_ : Field F), (2 : F) ≠ 0 ∧ I3Vanishes F ∧
      ∃ A : CSA.{u, u} F,
        HasTwoPrimaryIndex F A ∧
          ∃ (n : ℕ) (_ : 0 < n)
            (splitting : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F]
              Matrix (Fin n) (Fin n) (AlgebraicClosure F)),
            ¬ (∀ b : Fˣ, ∃ a : Aˣ,
              reducedNormInClosure F A splitting a = algebraMap F (AlgebraicClosure F) (b : F)) := by
  sorry

end OMA.S_mo_511475
