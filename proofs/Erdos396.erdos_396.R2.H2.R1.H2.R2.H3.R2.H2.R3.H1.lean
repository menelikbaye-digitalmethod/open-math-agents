import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R2.H2.R3.H1
-- Credit: @AllInStride

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3.H1 := by
  classical
  refine fun k B M m C hB hM I hI hs hd => ⟨fun t ht p hp hBp hm i hi hv => ?_,
    fun L hL A hA hAs => (Finset.card_le_card fun t ht =>
      Finset.mem_filter.mpr ⟨hA ht, hAs t ht⟩).trans hL⟩
  by_cases h2 : p ^ 2 ≤ M * (t + 1) - 1
  · exact hd t ht p hp hBp hm h2 i hi hv
  · obtain ⟨q, hq⟩ := hv
    have hs' := hs t ht p hp hBp i hi ⟨q, hq⟩
    have hn : M * (t + 1) - 1 = p * q + i := by
      have := Nat.mul_le_mul_left M (by omega : 1 ≤ t + 1); omega
    rw [hn] at h2 hs'
    refine ⟨1, ?_⟩
    rw [pow_one, hn, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by omega), add_zero,
      Nat.mod_eq_of_lt (by nlinarith [sq p])]
    nlinarith [sq p]
