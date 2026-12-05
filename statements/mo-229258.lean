import Mathlib

/-! # Product of root multiplicities in Kac–Moody algebras
Source: https://mathoverflow.net/questions/229258

Inside the external tensor square of the adjoint representation, take the
canonical image of the tensor of the two root spaces. This subspace has
the product dimension and transforms with weights α and β under the two
separate Cartan actions. No Cartan or Kac–Moody axioms are needed for this
construction.
-/
namespace OMA.S_mo_229258

def rootSpace (K : Type*) [Field K] (L : Type*) [LieRing L]
    [LieAlgebra K L] (H : LieSubalgebra K L) (α : H →ₗ[K] K) : Submodule K L where
  carrier := {x | ∀ h : H, ⁅(h : L), x⁆ = α h • x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy h
    simp only [lie_add, hx h, hy h, smul_add]
  smul_mem' := by
    intro c x hx h
    simp only [lie_smul, hx h, smul_comm c (α h) x]

theorem main : ∀ (K : Type*) [Field K] (L : Type*) [LieRing L]
    [LieAlgebra K L] (H : LieSubalgebra K L) (α β : H →ₗ[K] K)
    [FiniteDimensional K (rootSpace K L H α)]
    [FiniteDimensional K (rootSpace K L H β)],
    let E := (TensorProduct.map (rootSpace K L H α).subtype
      (rootSpace K L H β).subtype).range
    Module.finrank K E = Module.finrank K (rootSpace K L H α) * Module.finrank K (rootSpace K L H β) ∧
    ∀ z ∈ E, ∀ h : H,
      (LieAlgebra.ad K L (h : L)).rTensor L z = α h • z ∧
      (LieAlgebra.ad K L (h : L)).lTensor L z = β h • z := by
  sorry
end OMA.S_mo_229258
