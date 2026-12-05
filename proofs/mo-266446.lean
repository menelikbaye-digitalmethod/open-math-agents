import OMAStatements.S_mo_266446

open CategoryTheory

/-- Pointwise left Kan extensions exist: each comma category `CostructuredArrow F b` is
small, so the cocomplete `𝒞` has the required colimits. -/
theorem OMA.solution : type_of% @OMA.S_mo_266446.main := by
  intro 𝒜 _ ℬ _ 𝒞 _ _ G F
  infer_instance
