import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1

-- The successor of an odd prime stays even after exact division by 7933.
theorem OMA.impossibleOdd7933Quotient {q : ℕ} (hq : q.Prime) (hne : q ≠ 2)
    (hd : 7933 ∣ 1 + q) (ho : Odd ((1 + q) / 7933)) : False := by
  have heven : Even (1 + q) := (odd_one : Odd (1 : ℕ)).add_odd (hq.odd_of_ne_two hne)
  have hfactor : Odd (7933 : ℕ) := ⟨3966, rfl⟩
  have hodd := ho.mul hfactor
  rw [Nat.div_mul_cancel hd] at hodd
  exact (Nat.not_even_iff_odd.mpr hodd) heven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R3_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n
  repeat intro
  rename_i hdonor
  obtain ⟨q, hq, hne, _, hd, ho⟩ := hdonor
  exact (OMA.impossibleOdd7933Quotient (Nat.prime_of_mem_primeFactors hq) hne hd ho).elim
