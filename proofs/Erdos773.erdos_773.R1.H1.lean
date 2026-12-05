import OMAReductions.R_Erdos773_erdos_773_R1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos773_erdos_773_R1.H1 := by
  intro M N hMN
  constructor
  · unfold Finset.maxSidonSubsetCard
    apply Finset.sup_mono
    intro B hB
    simp only [Finset.mem_filter, Finset.mem_powerset] at hB ⊢
    exact ⟨hB.1.trans (Finset.image_subset_image (Finset.Icc_subset_Icc le_rfl hMN)), hB.2⟩
  · intro A hA hS
    have hinj : Set.InjOn (fun n : ℕ => n ^ 2) A := fun x _ y _ h =>
      Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
    rw [← Finset.card_image_of_injOn hinj]
    unfold Finset.maxSidonSubsetCard
    apply Finset.le_sup (f := Finset.card)
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.image_subset_image hA, ?_⟩
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c, hc, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hS a ha b hb c hc d hd h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
    · right; exact ⟨by rw [h1], by rw [h2]⟩
