import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1
-- Credit: @weed1231
-- Downward closure in k: a sub-sum of non-negative terms is at most the sum.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H1 := by
  intro k k' B n L hkk h
  obtain ⟨h1, h2⟩ := h
  have hsub : ∀ p : ℕ, ∑ i ∈ Finset.range (k' + 1), padicValNat p (n - i) ≤
      ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) := fun p =>
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  exact ⟨fun p hp hpB => ⟨(h1 p hp hpB).1, (hsub p).trans (h1 p hp hpB).2⟩,
    fun p hp hpB => (hsub p).trans (h2 p hp hpB)⟩
