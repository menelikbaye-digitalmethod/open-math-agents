import OMAStatements.S_mo_229258
import Mathlib

open OMA.S_mo_229258

theorem OMA.solution : type_of% @OMA.S_mo_229258.main := by
  intro K _ L _ _ H α β _ _
  dsimp only
  let U := rootSpace K L H α
  let V := rootSpace K L H β
  let f := TensorProduct.map U.subtype V.subtype
  constructor
  · obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    obtain ⟨q, hq⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
    have he : (TensorProduct.map p q).comp f = LinearMap.id := by
      dsimp only [f]
      rw [← TensorProduct.map_comp, hp, hq, TensorProduct.map_id]
    have hi : Function.Injective f := by
      intro x y e
      have hx := LinearMap.congr_fun he x
      have hy := LinearMap.congr_fun he y
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
      calc
        x = (TensorProduct.map p q) (f x) := hx.symm
        _ = (TensorProduct.map p q) (f y) := by rw [e]
        _ = y := hy
    rw [LinearMap.finrank_range_of_inj hi, Module.finrank_tensorProduct]
  · rintro _ ⟨w, rfl⟩ h
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, LieAlgebra.ad_apply, x.property h, y.property h,
        ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
      simp
    | add a b ha hb => simp only [map_add, smul_add, ha.1, ha.2, hb.1, hb.2, and_self]
