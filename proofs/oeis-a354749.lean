import OMAStatements.S_oeis_a354749

open OMA.S_oeis_a354749

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a354749.main) := by
  intro h
  have hsame : term 2 = term 6 := by decide +kernel
  exact (by decide : (2 : ℕ) ≠ 6) (h.2.1 2 6 (by decide) (by decide) hsame)
