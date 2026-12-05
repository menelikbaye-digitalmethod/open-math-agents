import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R3_H2_R2.H3 := by
  intro n p L hp _ hdvd j hj
  obtain ⟨hj1, hjL⟩ := Finset.mem_Icc.mp hj
  have hq2 : 2 ≤ p ^ j :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj1
  have hd : p ^ j ∣ n + 1 := (pow_dvd_pow p hjL).trans hdvd
  obtain ⟨c, hc⟩ := hd
  have hc1 : 1 ≤ c := by grind
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hexp : p ^ j * (c' + 1) = p ^ j * c' + p ^ j := by ring
  have hn' : n = (p ^ j - 1) + p ^ j * c' := by omega
  have hmod : n % p ^ j = p ^ j - 1 := by aesop
  omega
