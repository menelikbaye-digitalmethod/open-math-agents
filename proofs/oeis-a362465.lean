import OMAStatements.S_oeis_a362465

theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := by
  intro n _ _ h
  obtain ⟨i, hi⟩ := h
  have hmem : 2 ∈ {k : ℕ | 2 ≤ k ∧ OMA.S_oeis_a362465.IsSignedConsecPrimeSum (n : ℤ) k} := by
    refine ⟨le_refl 2, i, ![-1, 1], ?_, ?_⟩
    · intro j
      fin_cases j
      · right; rfl
      · left; rfl
    · rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one,
        add_zero]
      rw [hi]
      push_cast
      ring
  unfold OMA.S_oeis_a362465.a
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · exact le_csInf ⟨2, hmem⟩ (fun k hk => hk.1)
