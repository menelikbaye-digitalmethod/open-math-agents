import OMAStatements.S_mo_268774

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_268774 Finset

private def classifiers : Fin 2 → Fin 4 → ℚ :=
  ![![0, 0, 1, 1], ![0, 0, 0, 1]]

private def thresholds : Fin 2 → Fin 4 → ℚ :=
  ![![3, 3, 3, 3], ![1/8, 1/8, 1/8, 3]]

private theorem fixed_bound (e : ℚ) : lhs classifiers (fun _ _ => e) ≤
    rhs classifiers (fun _ _ => e) := by
  by_cases he : e ≤ 1
  · have hcard : lhs classifiers (fun _ _ => e) ≤ 16 := by
      unfold lhs
      have h := (univ : Finset (Fin 4)).card_filter_le
        (fun s => ∃ h, e < |mean (classifiers h) - classifiers h s|)
      simpa using Nat.mul_le_mul_left 4 h
    have hone : 16 ≤ rhs classifiers (fun _ _ => 1) := by
      simp only [rhs, card_filter, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.exists_fin_two]
      norm_num [classifiers, Matrix.cons_val_two, Matrix.cons_val_three]
    refine hcard.trans (hone.trans ?_)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    obtain ⟨h, hh⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _, h, lt_of_le_of_lt (by linarith : e/2 ≤ 1/2) hh⟩
  · have hone : lhs classifiers (fun _ _ => 1) = 0 := by
      simp only [lhs, mean, card_filter, Fin.sum_univ_four, Fin.exists_fin_two]
      norm_num [classifiers, Matrix.cons_val_two, Matrix.cons_val_three]
    have h : lhs classifiers (fun _ _ => e) ≤ lhs classifiers (fun _ _ => 1) := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro s hs
      obtain ⟨i, hi⟩ := (mem_filter.mp hs).2
      exact mem_filter.mpr ⟨mem_univ _, i, (lt_of_not_ge he).trans hi⟩
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_268774.main) := by
  intro h
  have bad := h 4 2 (by decide) (by decide) classifiers (by decide)
    (fun e _ => fixed_bound e) thresholds (by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [thresholds])
  simp only [lhs, rhs, mean, card_filter, Fintype.sum_prod_type, Fin.sum_univ_four,
    Fin.exists_fin_two] at bad
  norm_num [classifiers, thresholds, Matrix.cons_val_two, Matrix.cons_val_three] at bad
