import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H2 := by
  intro N A hN hA
  refine ⟨fun r hr => by omega, ?_⟩
  have hsub : A ⊆ ((Finset.range 3).biUnion fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)) ∪
      Finset.Ico (3 * (N / 3)) N := by
    intro a ha
    have haN : a < N := Finset.mem_range.mp (hA ha)
    by_cases hlt : a < 3 * (N / 3)
    · apply Finset.mem_union_left
      rw [Finset.mem_biUnion]
      refine ⟨a % 3, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      rw [Finset.mem_image]
      have hdecomp : a % 3 + a / 3 * 3 = a := by omega
      refine ⟨a / 3, ?_, hdecomp⟩
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [hdecomp]; exact ha⟩
    · apply Finset.mem_union_right
      rw [Finset.mem_Ico]
      omega
  calc A.card ≤ (((Finset.range 3).biUnion fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)) ∪
      Finset.Ico (3 * (N / 3)) N).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range 3).biUnion fun r =>
      ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).image (fun i => r + i * 3)).card +
      (Finset.Ico (3 * (N / 3)) N).card := Finset.card_union_le _ _
    _ ≤ (∑ r ∈ Finset.range 3, ((Finset.range (N / 3)).filter (fun i => r + i * 3 ∈ A)).card)
        + 2 := by
      apply Nat.add_le_add
      · refine Finset.card_biUnion_le.trans ?_
        exact Finset.sum_le_sum fun r _ => Finset.card_image_le
      · rw [Nat.card_Ico]
        omega
