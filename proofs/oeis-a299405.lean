import OMAStatements.S_oeis_a299405

open OMA.S_oeis_a299405

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299405.main) := by
  intro h
  have H := (h 0).1.1
  change (0 : ℤ) ≤ 17 * 0 - 11 - 4 * 1 at H
  norm_num at H