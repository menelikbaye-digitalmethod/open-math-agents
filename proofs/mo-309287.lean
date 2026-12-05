import OMAStatements.S_mo_309287

open TensorProduct

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309287.main) := by
  intro hmain
  let u : (ℤ × ℤ) ⊗[ℤ] ℤ →ₗ[ℤ] ℤ × ℤ := (TensorProduct.rid ℤ (ℤ × ℤ)).toLinearMap
  have heq := hmain ℤ (ℤ × ℤ) ℤ (ℤ × ℤ) (1, 0) u
  have hv := congr_fun heq (LinearMap.snd ℤ ℤ ℤ)
  dsimp only [OMA.S_mo_309287.p, OMA.S_mo_309287.smulDom, OMA.S_mo_309287.smulTarget,
    OMA.S_mo_309287.smulHom, LinearMap.comp_apply, u] at hv
  rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one] at hv
  change TensorProduct.rid ℤ (ℤ × ℤ) (((1 : ℤ), (0 : ℤ)) ⊗ₜ[ℤ] (1 : ℤ)) =
    TensorProduct.rid ℤ (ℤ × ℤ) (((1 : ℤ), (1 : ℤ)) ⊗ₜ[ℤ] (0 : ℤ)) at hv
  rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, zero_smul] at hv
  exact one_ne_zero (congr_arg Prod.fst hv)
