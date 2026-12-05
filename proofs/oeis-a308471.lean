import OMAStatements.S_oeis_a308471

open OMA.S_oeis_a308471

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308471.main) := by
  intro h
  have h2 : IsTerm 2 := (h 2).2 (Or.inr ⟨2, by decide, by decide⟩)
  have hc := h2.2 1 (by decide) (by decide)
  norm_num [ratio, A057660, Finset.sum_Icc_succ_top] at hc