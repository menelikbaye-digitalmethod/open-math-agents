import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H2_R3_H3_R3.H2 := by
  intro n S P F hdisj hsq hsimp hsub
  have hFP : F ⊆ P := by
    intro p hp
    obtain ⟨hne2, hpn⟩ := Finset.mem_erase.mp (hsub hp)
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨hpn, hne2, hsimp p hpr hd⟩
  exact ⟨hFP, Finset.disjoint_of_subset_right hFP hdisj, Nat.prod_primeFactors_of_squarefree hsq⟩
