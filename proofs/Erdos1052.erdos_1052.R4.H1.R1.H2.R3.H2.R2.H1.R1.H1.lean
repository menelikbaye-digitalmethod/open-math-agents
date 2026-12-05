import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1.H1 := by
  classical
  intro F
  induction F using Finset.strongInduction with
  | H F ih =>
  intro hF
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, Finset.empty_subset _, ∅, by simp, le_rfl, by simp⟩
  obtain ⟨e0, he0, hmin⟩ := F.exists_min_image (fun e => e.2) hne
  have h0 := hF e0 he0
  obtain ⟨D', hD', T', hsep, hcard, hhit⟩ := ih (F.filter (fun e => e0.2 < e.1))
    (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => by
      have : e0 ∈ F.filter (fun e => e0.2 < e.1) := by rw [h]; exact he0
      simp at this; omega⟩)
    (fun e he => hF e (Finset.filter_subset _ _ he))
  have hD'' : ∀ e ∈ D', e0.2 < e.1 := fun e he => (Finset.mem_filter.1 (hD' he)).2
  have he0D : e0 ∉ D' := fun h => by have := hD'' e0 h; omega
  refine ⟨insert e0 D', Finset.insert_subset he0 (hD'.trans (Finset.filter_subset _ _)),
    insert e0.2 T', ?_, ?_, ?_⟩
  · intro e he f hf hef
    rw [Finset.mem_insert] at he hf
    rcases he with rfl | he <;> rcases hf with rfl | hf
    · exact absurd rfl hef
    · exact Or.inl (hD'' f hf)
    · exact Or.inr (hD'' e he)
    · exact hsep e he f hf hef
  · rw [Finset.card_insert_of_notMem he0D]
    exact (Finset.card_insert_le _ _).trans (by omega)
  · intro e he
    by_cases h : e0.2 < e.1
    · obtain ⟨s, hs, h1, h2⟩ := hhit e (Finset.mem_filter.2 ⟨he, h⟩)
      exact ⟨s, Finset.mem_insert_of_mem hs, h1, h2⟩
    · exact ⟨e0.2, Finset.mem_insert_self _ _, by omega, hmin e he⟩
