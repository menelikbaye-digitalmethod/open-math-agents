import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro m p hp hm
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hjs, hd⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hjs, ?_⟩
  have hj1 := (Finset.mem_Icc.mp hjs).1
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hd
  rw [Nat.mod_pow_succ, pow_succ]
  have := Nat.mul_le_mul_left (p ^ i) hd
  nlinarith [Nat.zero_le (m % p ^ i)]
