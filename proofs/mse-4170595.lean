import OMAStatements.S_mse_4170595

theorem OMA.solution : type_of% @OMA.S_mse_4170595.main := by
  intro m a b q _ _ _ _ h
  refine ⟨fun ⟨_, _⟩ => by nlinarith, fun _ _ => by nlinarith, ?_⟩
  rintro (⟨_, _⟩ | ⟨_, _⟩) _ <;> nlinarith
