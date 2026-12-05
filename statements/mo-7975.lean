import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_7975

universe u

scoped instance oppositeModule (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X] :
    Module Rᵐᵒᵖ X :=
  Module.compHom X (RingEquiv.toOpposite R).symm.toRingHom

scoped instance centralModule (R X : Type u) [CommRing R] [AddCommGroup X] [Module R X] :
    IsCentralScalar R X :=
  ⟨fun _ _ => rfl⟩

variable {R M A B : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

def tensorPoint (e : M ⊗[R] A) (f : A →ₐ[R] B) : M ⊗[R] B :=
  TensorProduct.map LinearMap.id f.toLinearMap e

def AffineTest (e : M ⊗[R] A) : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B],
    Function.Bijective (tensorPoint e : (A →ₐ[R] B) → M ⊗[R] B)

def tangentPoint {X : Type u} [AddCommGroup X] [Module R X] (t : M ⊗[R] X) :
    M ⊗[R] TrivSqZeroExt R X :=
  TensorProduct.map LinearMap.id (TrivSqZeroExt.inrHom R X) t

def SquareZeroTest (e : M ⊗[R] A) : Prop :=
  ∀ (X : Type u) [AddCommGroup X] [Module R X],
    (Function.Injective (tensorPoint e : (A →ₐ[R] TrivSqZeroExt R X) →
      M ⊗[R] TrivSqZeroExt R X)) ∧
    ∀ t : M ⊗[R] X, ∃ f : A →ₐ[R] TrivSqZeroExt R X, tensorPoint e f = tangentPoint t

theorem main : ∀ (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M],
    ((Module.Finite R M ∧ Module.Projective R M) ↔
      ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (e : M ⊗[R] A),
        AffineTest e) ∧
    (∀ (A : Type u) [CommRing A] [Algebra R A] (e : M ⊗[R] A),
      SquareZeroTest e → Module.Finite R M ∧ Module.Projective R M) := by
  sorry

end OMA.S_mo_7975
