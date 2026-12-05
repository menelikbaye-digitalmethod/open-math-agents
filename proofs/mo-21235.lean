import OMAStatements.S_mo_21235

theorem OMA.solution : type_of% @OMA.S_mo_21235.main := by
  intro E H M _ _ _ _ _ I _
  exact ⟨inferInstance, fun x =>
    ⟨TangentBundle.trivializationAt_source x, TangentBundle.trivializationAt_target x,
      TangentBundle.trivializationAt_apply x⟩⟩
