import OMAStatements.S_mo_258917

open TensorProduct OMA.S_mo_258917

theorem OMA.solution : type_of% @OMA.S_mo_258917.main := by
  intro k H _ _ _ _ V _ _ ρ ⟨hco, hcu⟩
  let ε := Coalgebra.counit (R := k) (A := H)
  let Φ := ((TensorProduct.rid k H).toLinearMap ∘ₗ ε.lTensor H).lTensor V
  let ψ := (TensorProduct.rid k V).toLinearMap ∘ₗ ε.lTensor V
  have h1 : Φ ∘ₗ (Coalgebra.comul (R := k) (A := H)).lTensor V = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, LinearMap.comp_assoc, Coalgebra.lTensor_counit_comp_comul]
    apply TensorProduct.ext'; intro v h; simp
  have h3 : Φ ∘ₗ (TensorProduct.assoc k V H H).toLinearMap ∘ₗ ρ.rTensor H = ρ ∘ₗ ψ := by
    apply TensorProduct.ext'; intro v h
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      ψ, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
    induction ρ v using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [Φ, TensorProduct.tmul_smul]
    | add a b ha hb => simp [add_tmul, ha, hb, smul_add]
  have hψ : Function.LeftInverse ψ ρ := fun v => by
    have := LinearMap.congr_fun hcu v
    simp only [LinearMap.comp_apply] at this
    simp [ψ, ε, this]
  refine ⟨((LinearEquiv.ofInjective ρ hψ.injective).trans (LinearEquiv.ofEq _ _ ?_)).symm⟩
  ext x
  simp only [LinearMap.mem_range, cotensor, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, sub_eq_zero]
  refine ⟨fun ⟨v, hv⟩ => hv ▸ LinearMap.congr_fun hco v, fun hx => ⟨ψ x, ?_⟩⟩
  have h3x := LinearMap.congr_fun h3 x
  have h1x := LinearMap.congr_fun h1 x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h3x h1x
  rw [← h3x, hx, h1x]
