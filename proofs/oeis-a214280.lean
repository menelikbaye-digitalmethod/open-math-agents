import OMAStatements.S_oeis_a214280

private theorem noDescendant {p q : ℕ} (h : OMA.S_oeis_a214280.Descendant p q) :
    False := by
  induction h with
  | step _ _ _ _ _ ih => exact ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214280.main) := by
  intro h
  obtain ⟨p, _, s, hs, hd⟩ := h 0
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hs
  exact noDescendant (hd q hq)
