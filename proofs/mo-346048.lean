import OMAStatements.S_mo_346048

open OMA.S_mo_346048

theorem OMA.solution : type_of% @OMA.S_mo_346048.main := by
  intro R S _ _ _ _ _ _
  let e : Ideal R ≃o Ideal S := (IsDiscreteValuationRing.idealOrderIsoENat R).trans
    (IsDiscreteValuationRing.idealOrderIsoENat S).symm
  exact ⟨{ toFun := fun I => ⟨e I, fun h => I.2 (e.injective (h.trans e.map_bot.symm))⟩
           invFun := fun I => ⟨e.symm I, fun h => I.2 (e.symm.injective (h.trans e.symm.map_bot.symm))⟩
           left_inv := fun _ => Subtype.ext (e.symm_apply_apply _)
           right_inv := fun _ => Subtype.ext (e.apply_symm_apply _)
           map_rel_iff' := fun {I J} => e.le_iff_le }⟩
