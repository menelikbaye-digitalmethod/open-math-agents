import OMAStatements.S_mo_190843
import Mathlib
open scoped TensorProduct
open OMA.S_mo_190843
 theorem OMA.solution : type_of% @OMA.S_mo_190843.main := by
  intro k A B _ _ _ _ _ V D W E hV hW r h1 h2 hsur y
  let u : V →ₗ[k] W := (r.toLinearMap.comp V.subtype).codRestrict W (fun x => h1 ⟨_, x.property, rfl⟩)
  have comm (t : V ⊗[k] V) : (sectionMul W E hW (TensorProduct.map u u t) : B) = r (sectionMul V D hV t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x z => simp [sectionMul, u]
    | add x z hx hz => simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hz
  obtain ⟨d, hd, he⟩ : y.val ∈ D.map r.toLinearMap := h2.symm ▸ y.property
  obtain ⟨t, ht⟩ := hsur ⟨d, hd⟩
  refine ⟨TensorProduct.map u u t, Subtype.ext ?_⟩
  rw [comm, ht]
  exact he
