import OMAStatements.S_oeis_a009388

theorem OMA.solution : type_of% @OMA.S_oeis_a009388.main :=
  (⟨·, by grind⟩) λ _ h ↦ h.rec (by simp) @λ a b ↦ by grind [a.mul_mod b 3]
