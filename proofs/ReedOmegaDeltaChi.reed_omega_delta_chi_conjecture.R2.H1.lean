import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R2.H1 := fun G h => by
  have : G.ecliqueNum ≤ G.emaxDegree + 1 := iSup₂_le fun s hs => by
    classical
    obtain rfl | ⟨v, hv⟩ := s.eq_empty_or_nonempty
    · simp
    rw [← Finset.card_erase_add_one hv]
    push_cast
    gcongr
    refine le_trans ?_ (le_iSup _ v)
    rw [SimpleGraph.edegree, ← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_le_encard fun w hw => hs hv (Finset.mem_erase.1 hw).2 (Finset.mem_erase.1 hw).1.symm
  rw [two_mul, add_assoc]
  exact add_le_add h ((h.trans this).trans (by gcongr; norm_num))
