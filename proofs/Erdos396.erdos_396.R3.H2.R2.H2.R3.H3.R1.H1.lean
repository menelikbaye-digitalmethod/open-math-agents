import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R1
-- Credit: @weed1231
-- Downward closure in k: a sub-sum of non-negative terms is at most the sum, and a single
-- term is at most the sum.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R1.H1 := by
  intro k k' n hkk h
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun p hp hpk => ?_, fun p hp hpk i hi => ?_⟩
  · exact (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))).trans
      (h1 p hp (by omega))
  · by_cases hp' : k + 1 < p
    · exact h2 p hp hp' i (by omega)
    · exact (Finset.single_le_sum (f := fun i => padicValNat p (n - i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))).trans
        (h1 p hp (by omega))
