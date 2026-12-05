import OMAReductions.R_Erdos835_erdos_835_variants_johnson_R2

open Finset

theorem OMA.solution : OMA.R_Erdos835_erdos_835_variants_johnson_R2.H2 := by
  classical
  intro p _ hp c cov A B hA hB hAB h
  obtain ⟨a, ha, ea⟩ := (exists_eq_insert_iff (s := A ∩ B) (t := A)).2 ⟨inter_subset_left, by omega⟩
  obtain ⟨b, hb, eb⟩ := (exists_eq_insert_iff (s := A ∩ B) (t := B)).2 ⟨inter_subset_right, by omega⟩
  have := inj_on_of_surj_on_of_card_le (t := univ) (fun y (_ : y ∈ (A ∩ B)ᶜ) => c (insert y (A ∩ B)))
    (fun _ _ => mem_univ _) (fun g _ => by obtain ⟨y, hy, e⟩ := cov _ hAB g; exact ⟨y, mem_compl.2 hy, e⟩)
    (by rw [card_compl, card_univ, Fintype.card_fin, Fintype.card_fin]; omega)
    (mem_compl.2 ha) (mem_compl.2 hb) (by beta_reduce; rw [ea, eb, h])
  rw [this] at ea
  obtain rfl := ea.symm.trans eb
  rw [inter_self] at hAB
  omega
