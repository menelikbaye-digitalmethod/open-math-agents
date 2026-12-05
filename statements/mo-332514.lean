import Mathlib

open scoped BigOperators

namespace OMA.S_mo_332514

/-- The determinant is the scalar action of an endomorphism on the top
exterior power, and the determinant character of invertible matrices
commutes with every change of coefficient ring. -/
theorem main : ∀ (R : Type) [CommRing R] (n : ℕ)
    (M : Type) [AddCommGroup M] [Module R M] (_ : Module.Basis (Fin n) R M),
    (∀ f : M →ₗ[R] M,
      exteriorPower.map n f =
        LinearMap.det f • (LinearMap.id : (⋀[R]^n M) →ₗ[R] (⋀[R]^n M))) ∧
      ∀ (S : Type) [CommRing S] (φ : R →+* S) (A : Matrix.GeneralLinearGroup (Fin n) R),
        (Matrix.GeneralLinearGroup.map φ A).det = Units.map φ.toMonoidHom A.det := by
  sorry

end OMA.S_mo_332514
