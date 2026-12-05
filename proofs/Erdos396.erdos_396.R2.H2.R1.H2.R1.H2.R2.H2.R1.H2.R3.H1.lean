import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1_H2_R3.H1 := by
  intro B M _ hs
  have hsub : M.primeFactors ⊆ (Finset.Icc 2 B).filter Nat.Prime := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hpr.two_le, hs p hpr (Nat.dvd_of_mem_primeFactors hp)⟩, hpr⟩
  refine ⟨hsub, (Finset.card_le_card hsub).trans ?_⟩
  refine (Finset.card_filter_le _ _).trans ?_
  simp
