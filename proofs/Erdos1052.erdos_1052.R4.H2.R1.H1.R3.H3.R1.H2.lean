import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1

-- Step Erdos1052.erdos_1052.R4.H2.R1.H1.R3.H3.R1.H2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H3_R1.H2 := by
  intro S I F hIS hF d hd k
  have hsub : ∀ m, F^[m] I ⊆ S := by
    intro m
    induction m with
    | zero => simpa using hIS
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hF _ ih).2
  have hstep : ∀ m, F^[m] I ⊆ F^[m+1] I := fun m => by
    rw [Function.iterate_succ_apply']; exact (hF _ (hsub m)).1
  have hmono : Monotone (fun m => F^[m] I) := monotone_nat_of_le_succ hstep
  by_cases hk : k ≤ d
  · exact hmono hk
  obtain ⟨j, hjd, hj⟩ : ∃ j ≤ d, F^[j+1] I = F^[j] I := by
    by_contra hne
    push_neg at hne
    have hcard : ∀ m ≤ d + 1, I.card + m ≤ (F^[m] I).card := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        intro hm
        have h1 := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hstep m, (hne m (by omega)).symm⟩)
        have h2 := ih (by omega)
        omega
    have h1 := hcard (d + 1) le_rfl
    have h2 := Finset.card_le_card (hsub (d + 1))
    have h3 := Finset.card_sdiff_add_card_eq_card hIS
    omega
  have hfix : ∀ i, F^[j+i] I = F^[j] I := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' F j, hj]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ k by omega)
  rw [hfix i]
  exact hmono hjd
