import Mathlib

/-! # Geometric interpretation of integrals of coordinate rings
Source: https://mathoverflow.net/questions/69497 -/

namespace OMA.S_mo_69497

/-- On `Spec A`, the quasi-coherent module of the identity skyscraper is `k`
with scalars restricted along the identity section `ε`. Thus the affine module
presentation of maps from this skyscraper to the structure sheaf is `k →ₗ[A] A`.
Evaluation at the unit identifies these maps with the integrals. -/
theorem main : ∀ (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    (ε : A →ₐ[k] k),
    letI : Module A k := Module.compHom k ε.toRingHom
    let I : Submodule k A :=
      { carrier := {b | ∀ a : A, a * b = ε a • b}
        zero_mem' := by simp
        add_mem' := by
          intro x y hx hy a
          exact (mul_add a x y).trans ((congrArg₂ (· + ·) (hx a) (hy a)).trans (smul_add _ _ _).symm)
        smul_mem' := by
          intro c x hx a
          rw [Algebra.mul_smul_comm, hx a, smul_comm c (ε a)] }
    ∃ E : (k →ₗ[A] A) ≃ₗ[k] I, ∀ f, (E f : A) = f 1 := by sorry

end OMA.S_mo_69497
