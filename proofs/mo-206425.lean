import OMAStatements.S_mo_206425
open OMA.S_mo_206425 Finset
theorem OMA.solution : type_of% @OMA.S_mo_206425.main := by
  intro n a b x y h
  rintro ⟨T, hm, rfl, rfl⟩
  have hc : (Icc a b).card ≤ (Icc (T a) (T b)).card :=
    card_le_card_of_injOn T (by
      intro c hc
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hc
      exact mem_Icc.mpr ⟨hm h₁, hm h₂⟩) T.injective.injOn
  rw [card_Icc_prod, Fin.card_Icc, Fin.card_Icc, Nat.card_Icc] at hc
  exact h.not_ge hc
