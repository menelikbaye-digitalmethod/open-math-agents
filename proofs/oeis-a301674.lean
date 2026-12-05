import OMAStatements.S_oeis_a301674

open OMA.S_oeis_a301674

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301674.main) := by
  intro h
  have h₁ := h 1 (by decide)
  norm_num [a, A076118, A049347, Finset.sum_range_succ] at h₁