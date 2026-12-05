import OMAStatements.S_oeis_a289166
open OMA.S_oeis_a289166 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289166.main) :=
  fun ⟨m, _, _, h⟩ ↦ by simpa [a, Nat.nth_zero_of_zero (p := (W · = 0)) (by decide)] using (h 1 le_rfl).2
