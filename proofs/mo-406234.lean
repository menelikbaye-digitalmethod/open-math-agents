import OMAStatements.S_mo_406234

-- Original accepted disproof by @marcusbuffett (#60513). This witness has one row and one column.
open OMA.S_mo_406234 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406234.main) := by
  intro h
  have hc := h 1 0 1 1 (fun _ => 1)
  norm_num [perpCount, Antitone, Matrix.one_apply, Fin.fin_one_eq_zero, Finset.univ_unique] at hc
