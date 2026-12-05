import OMAStatements.S_oeis_a376465

open OMA.S_oeis_a376465

private theorem residue_nine : a 9 % 125 = 108 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a376465.main) := by
  intro h
  have he := (h 5 (by decide) (by decide) 2 1 (by decide) (by decide)).2
  change a 9 % 125 = a 1 % 125 at he
  rw [residue_nine, show a 1 % 125 = 5 by decide +kernel] at he
  exact (by decide : 108 ≠ 5) he