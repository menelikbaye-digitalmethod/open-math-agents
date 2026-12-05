import OMAStatements.S_arxiv_2601_18090

open OMA.S_arxiv_2601_18090

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_18090.main := by
  intro n
  let closed (a b _ : ℕ) := (a-b+3)/3
  have certificate : Valid n closed := by
    intro a b c hba _
    unfold restrictedMultiplicity closed
    split <;> split <;> omega
  refine ⟨certificate, ?_⟩
  intro f hf a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b c hb hn
    have h := hf a b c hb hn
    have h' := certificate a b c hb hn
    simp only [restrictedMultiplicity] at h h'
    by_cases h₁ : b < a
    · have e₁ := ih (a-1) (by omega) b (c+1) (by omega) (by omega)
      by_cases h₂ : b+1 < a
      · have e₂ := ih (a-1) (by omega) (b+1) c (by omega) (by omega)
        rw [if_pos h₁, if_pos h₂, e₁, e₂] at h
        rw [if_pos h₁, if_pos h₂] at h'
        exact Nat.add_right_cancel (Nat.add_right_cancel (h.trans h'.symm))
      · rw [if_pos h₁, if_neg h₂, add_zero, e₁] at h
        rw [if_pos h₁, if_neg h₂, add_zero] at h'
        exact Nat.add_right_cancel (h.trans h'.symm)
    · have h₂ : ¬ b+1 < a := by omega
      simp only [h₁, h₂, if_false, add_zero] at h h'
      exact h.trans h'.symm
