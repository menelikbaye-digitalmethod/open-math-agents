import OMAStatements.S_mo_491065

open OMA.S_mo_491065

theorem OMA.solution : type_of% @OMA.S_mo_491065.main := by
  let E : Consequence := fun Γ a => ((3 : Value) ∈ Γ ∧ (0 : Value) ∉ Γ) → (1 : Value) ≤ a
  refine ⟨E, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro Γ a ha ⟨_, h0⟩
      by_contra hlt
      have ha0 : a = 0 := by fin_cases a <;> simp_all
      exact h0 (ha0 ▸ ha)
    · intro Γ _
      decide
    · intro Γ a h0 hcond
      have h10 : (1 : Value) ≤ 0 := h0 hcond
      exact absurd h10 (by decide)
    · intro Γ a b
      constructor
      · intro h
        exact ⟨fun hc => le_trans (h hc) (min_le_left a b),
               fun hc => le_trans (h hc) (min_le_right a b)⟩
      · rintro ⟨ha, hb⟩ hc
        exact le_min (ha hc) (hb hc)
    · intro Γ a b ha hc
      exact le_trans (ha hc) (le_max_left a b)
    · intro Γ a b hb hc
      exact le_trans (hb hc) (le_max_right a b)
    · intro Γ a b c hab ha hb hc
      have h1 : (1 : Value) ≤ max a b := hab hc
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := by
          intro hbz
          rw [ha0, hbz] at h1
          exact absurd h1 (by decide)
        apply hb
        refine ⟨Finset.mem_insert_of_mem hc.1, ?_⟩
        rw [Finset.mem_insert]
        push Not
        exact ⟨hb0.symm, hc.2⟩
      · apply ha
        refine ⟨Finset.mem_insert_of_mem hc.1, ?_⟩
        rw [Finset.mem_insert]
        push Not
        exact ⟨Ne.symm ha0, hc.2⟩
    · intro Γ a b hab hc
      unfold implication
      split_ifs with hle
      · decide
      · have ha0 : a ≠ 0 := by
          intro haz
          exact hle (haz ▸ Fin.zero_le b)
        apply hab
        refine ⟨Finset.mem_insert_of_mem hc.1, ?_⟩
        rw [Finset.mem_insert]
        push Not
        exact ⟨Ne.symm ha0, hc.2⟩
    · intro Γ a b ha himp hc
      have ha1 := ha hc
      have hi1 := himp hc
      unfold implication at hi1
      split_ifs at hi1 with hle
      · exact le_trans ha1 hle
      · exact hi1
  · refine ⟨∅, 3, 0, ?_, ?_⟩
    · intro hc
      exact absurd hc.1 (by simp)
    · intro h
      have h10 : (1 : Value) ≤ 0 := h ⟨by simp, by decide⟩
      exact absurd h10 (by decide)
  · refine ⟨3, 1, 0, ?_, ?_, ?_⟩
    · intro _
      decide
    · intro hc
      exact absurd hc.1 (by decide)
    · intro h
      have h10 : (1 : Value) ≤ 0 := h ⟨by simp, by decide⟩
      exact absurd h10 (by decide)
