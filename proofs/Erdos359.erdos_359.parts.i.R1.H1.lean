import OMAReductions.R_Erdos359_erdos_359_parts_i_R1

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_i_R1.H1 := fun h A hA => by
  refine Filter.tendsto_atTop_atTop.2 fun B => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨m, hm⟩ := h A hA (2 * M)
  refine ⟨2 ^ m, fun k hk => ?_⟩
  have k0 := Nat.one_le_two_pow.trans hk
  have := Nat.lt_pow_succ_log_self one_lt_two k
  have := hm _ (Nat.le_log_of_pow_le one_lt_two hk)
  have := hA.2.1.monotone (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
  have : (M * k : ℝ) ≤ A k := by rw [pow_succ] at *; norm_cast; nlinarith
  rw [le_div_iff₀ (by simpa)]
  nlinarith
