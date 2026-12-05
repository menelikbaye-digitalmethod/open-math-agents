import OMAStatements.S_oeis_a228775

open OMA.S_oeis_a228775 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228775.main) := fun H => by
  have hl : IsLeast {j : ℕ | 1 ≤ j ∧ ¬ ∃ p : ℕ, p.Prime ∧ j * 13 < p ∧ p ≤ (j + 1) * 13} 87 := by
    refine ⟨⟨by decide, ?_⟩, ?_⟩
    · rintro ⟨p,hp,lo,hi⟩
      exact (by decide +kernel : ∀ p ∈ Finset.Icc 1132 1144, ¬ p.Prime) p (by simp; omega) hp
    · intro j hj
      by_contra! e
      obtain ⟨p,hp,hp'⟩ := (by decide +kernel : ∀ j ∈ Finset.Icc 1 86,
        ∃ p ∈ Finset.Icc (j*13+1) ((j+1)*13), p.Prime) j (by simp; exact ⟨hj.1, by omega⟩)
      simp only [Finset.mem_Icc] at hp
      exact hj.2 ⟨p,hp',by omega,hp.2⟩
  have h := H 13 (by decide)
  unfold a at h
  rw [hl.csInf_eq] at h
  norm_num at h
  have hb : Real.log 1118 < 9 := (Real.log_lt_iff_lt_exp (by norm_num)).2 (by
    have := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 9 by norm_num) 7
    norm_num [Finset.sum_range_succ] at this
    linarith)
  nlinarith [Real.log_nonneg (show (1:ℝ) ≤ 1118 by norm_num)]
