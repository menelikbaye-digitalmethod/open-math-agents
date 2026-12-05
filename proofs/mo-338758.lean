import OMAStatements.S_mo_338758

theorem OMA.solution : type_of% @OMA.S_mo_338758.main := by
  intro ι V W _ _ _ _ _ P _ _ _ i j hne hneg
  have h := RootPairing.IsReduced.linearIndependent P hne hneg
  rw [map_add, map_nsmul, P.reflection_apply_root, P.reflection_apply_self,
    ← P.algebraMap_pairingIn ℤ, ← P.chainBotCoeff_sub_chainTopCoeff h]
  simp
  module
