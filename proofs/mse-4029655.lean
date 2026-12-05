import OMAStatements.S_mse_4029655
theorem OMA.solution : type_of% @OMA.S_mse_4029655.main :=
⟨fun h k v hv i _ => h k v hv i, fun h k v hv i => by
  obtain ⟨t, ht, hl⟩ := h k (v · - v i) (sub_left_injective.comp hv) i (sub_self _)
  exact ⟨t, ht, fun j hj => by simpa [OMA.S_mse_4029655.circDist, sub_mul] using hl j hj⟩⟩
