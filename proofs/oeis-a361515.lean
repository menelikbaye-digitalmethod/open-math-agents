import OMAStatements.S_oeis_a361515

open OMA.S_oeis_a361515 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361515.main) := fun H => by
  obtain ⟨n, -, h⟩ := H.2.1 2 (by decide)
  unfold b at h
  split_ifs at h with e
  norm_cast at h
  have hm := h ▸ Nat.sInf_mem e
  exact (by decide : ¬ (2 : ℕ) ≤ 1)
    (h ▸ Nat.sInf_le ⟨le_rfl, (show a 1 = a 2 by decide).trans hm.2⟩)
