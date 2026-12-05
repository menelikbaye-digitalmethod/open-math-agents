import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R1.H2: split suppliers at c; small suppliers contribute at most one each by double counting

namespace OMA.P_Erdos1052_smallsplit

theorem step : ∀ (V : Finset ℕ) (c : ℕ),
    (∀ r ∈ V, (V.filter (fun p => r ∣ 1+p)).card ≤ 1) →
    let L := V.filter (fun r => c < r)
    (∑ p ∈ V, ((V.filter (fun r => r ∣ 1+p)).card - 1)) ≤
      c + 1 + ∑ p ∈ V, ((L.filter (fun r => r ∣ 1+p)).card - 1) := by
  intro V c hV L
  have hsm : ∀ p, (V.filter (fun r => r ∣ 1 + p)).card ≤
      (L.filter (fun r => r ∣ 1 + p)).card +
        ((V.filter (fun r => ¬ c < r)).filter (fun r => r ∣ 1 + p)).card := by
    intro p
    refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
    intro r hr
    obtain ⟨hrV, hrd⟩ := Finset.mem_filter.mp hr
    by_cases h : c < r
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrV, h⟩, hrd⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrV, h⟩, hrd⟩)
  have hS : ∑ p ∈ V, ((V.filter (fun r => ¬ c < r)).filter (fun r => r ∣ 1 + p)).card ≤ c + 1 :=
    calc ∑ p ∈ V, ((V.filter (fun r => ¬ c < r)).filter (fun r => r ∣ 1 + p)).card
        = ∑ p ∈ V, ∑ r ∈ V.filter (fun r => ¬ c < r), (if r ∣ 1 + p then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.card_filter]
      _ = ∑ r ∈ V.filter (fun r => ¬ c < r), ∑ p ∈ V, (if r ∣ 1 + p then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ r ∈ V.filter (fun r => ¬ c < r), (V.filter (fun p => r ∣ 1 + p)).card := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.card_filter]
      _ ≤ ∑ _r ∈ V.filter (fun r => ¬ c < r), 1 :=
          Finset.sum_le_sum (fun r hr => hV r (Finset.mem_filter.mp hr).1)
      _ = (V.filter (fun r => ¬ c < r)).card := by simp
      _ ≤ (Finset.range (c + 1)).card :=
          Finset.card_le_card (fun r hr => Finset.mem_range.mpr (by
            have h := (Finset.mem_filter.mp hr).2
            omega))
      _ = c + 1 := Finset.card_range _
  calc ∑ p ∈ V, ((V.filter (fun r => r ∣ 1 + p)).card - 1)
      ≤ ∑ p ∈ V, (((L.filter (fun r => r ∣ 1 + p)).card - 1) +
          ((V.filter (fun r => ¬ c < r)).filter (fun r => r ∣ 1 + p)).card) :=
        Finset.sum_le_sum (fun p _ => by
          have h := hsm p
          omega)
    _ = ∑ p ∈ V, ((L.filter (fun r => r ∣ 1 + p)).card - 1) +
          ∑ p ∈ V, ((V.filter (fun r => ¬ c < r)).filter (fun r => r ∣ 1 + p)).card :=
        Finset.sum_add_distrib
    _ ≤ c + 1 + ∑ p ∈ V, ((L.filter (fun r => r ∣ 1 + p)).card - 1) := by
        have h := hS
        omega

end OMA.P_Erdos1052_smallsplit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_smallsplit.step
