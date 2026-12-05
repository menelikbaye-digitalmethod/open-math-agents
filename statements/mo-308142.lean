import Mathlib

/-!
# MathOverflow 308142

Source: https://mathoverflow.net/questions/308142

Let `R` be a connected commutative ring with `2` invertible, and let `A`
be an Azumaya algebra over `R` equipped with an orthogonal involution
`σ`. The post asks several questions about the image of the reduced
norm on the orthogonal group `O(A, σ) = { a | σ(a) * a = 1 }`.

An answer by the original poster settles Questions 1, 3 and 4.
Question 2 remains open: if the Brauer class of `A` is nontrivial,
must every element of `O(A, σ)` have reduced norm `1`?

The Brauer class is taken to be trivial when `A` is isomorphic to the
endomorphism algebra of a faithfully projective `R`-module. An
involution is orthogonal when it becomes transpose after a faithfully
flat base change to a matrix algebra. The reduced norm of an
orthogonal element is then the determinant of its image under any
such splitting (classically independent of the choice).
-/

open AlgebraicGeometry CategoryTheory TensorProduct Matrix

namespace OMA.S_mo_308142

universe u

/-- An `R`-linear anti-involution of the algebra `A`. -/
def IsAlgebraAntiInvolution (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    (σ : A → A) : Prop :=
  σ 1 = 1 ∧
    (∀ a b : A, σ (a + b) = σ a + σ b) ∧
      (∀ a b : A, σ (a * b) = σ b * σ a) ∧
        (∀ (r : R) (a : A), σ (r • a) = r • σ a) ∧
          (∀ a : A, σ (σ a) = a)

/-- `σ` is of orthogonal type: after some faithfully flat extension
`R → R'`, the pair `(A ⊗[R] R', σ ⊗ id)` is isomorphic to a matrix
algebra with the transpose involution. -/
def IsOrthogonalInvolution (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
    (σ : A → A) : Prop :=
  IsAlgebraAntiInvolution R A σ ∧
    ∃ (R' : Type u) (_ : CommRing R') (f : R →+* R'),
      f.FaithfullyFlat ∧
        ∃ (n : ℕ) (_ : n ≠ 0),
          letI : Algebra R R' := f.toAlgebra
          letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := R')
          ∃ (e : (A ⊗[R] R') ≃ₐ[R'] Matrix (Fin n) (Fin n) R'),
            ∀ a : A, e (σ a ⊗ₜ 1) = (e (a ⊗ₜ 1))ᵀ

/-- The Brauer class of the Azumaya algebra `A` is trivial: `A` is
isomorphic to the endomorphism ring of a finitely generated faithful
projective `R`-module. -/
def IsBrauerTrivial (R A : Type u) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P),
    Module.Projective R P ∧ Module.Finite R P ∧ FaithfulSMul R P ∧
      Nonempty (A ≃ₐ[R] Module.End R P)

/-- If `[A] ≠ 0`, does every element of `O(A, σ)` have reduced norm
`1`? The reduced norm is expressed as the determinant in any
faithfully flat splitting of the orthogonal involution. -/
theorem main :
    ∀ (R A : Type u) [CommRing R] [Ring A] [Algebra R A] [IsAzumaya R A]
      [ConnectedSpace (Spec (CommRingCat.of R))],
      IsUnit (2 : R) →
        ∀ (σ : A → A),
          IsOrthogonalInvolution R A σ →
            ¬ IsBrauerTrivial R A →
              ∀ (a : A), σ a * a = 1 →
                ∀ (R' : Type u) [CommRing R'] (f : R →+* R'),
                  f.FaithfullyFlat →
                    ∀ (n : ℕ) (_ : n ≠ 0),
                      letI : Algebra R R' := f.toAlgebra
                      letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := A) (B := R')
                      ∀ (e : (A ⊗[R] R') ≃ₐ[R'] Matrix (Fin n) (Fin n) R'),
                        (∀ b : A, e (σ b ⊗ₜ 1) = (e (b ⊗ₜ 1))ᵀ) →
                          (e (a ⊗ₜ 1)).det = 1 := by
  sorry

end OMA.S_mo_308142
