import OMAReductions.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1

open OMA.S_opg_linear_size_circuits_for_stable_0_1_2_sorting

theorem OMA.solution : OMA.R_opg_linear_size_circuits_for_stable_0_1_2_sorting_R1.H1 := by
  intro xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a = 2
    · subst a
      simp [f, ih, List.filter_eq, List.append_assoc]
      rw [← List.replicate_succ']
      rfl
    · simp [f, h, ih]
