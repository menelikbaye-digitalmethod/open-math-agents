import OMAStatements.S_oeis_a203518

open OMA.S_oeis_a203518 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203518.main) := by
  intro h
  exact (by decide : ¬ sf 2 ∣ a 2) (h 2 (by decide))