import OMAStatements.S_oeis_a286060
open OMA.S_oeis_a286060
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286060.main) := fun ⟨m, h, _, hb⟩ => by
  have := hb 1 .refl
  simp [a, @Nat.nth_zero_of_zero (W · = 0) rfl] at *
  linarith
