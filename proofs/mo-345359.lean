import OMAStatements.S_mo_345359

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345359.main) := by
  intro h
  have hchar : ringChar (ZMod 2) ≠ 0 := by rw [ZMod.ringChar_zmod_n]; decide
  obtain ⟨a, hne, heq⟩ := h (ZMod 2) hchar 2 le_rfl
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [Fin.sum_univ_two, Fin.prod_univ_two, h1 (a 0) (hne 0), h1 (a 1) (hne 1)] at heq
  exact absurd heq (by decide)
