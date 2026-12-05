import OMAStatements.S_oeis_a286061
open OMA.S_oeis_a286061
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286061.main) := fun ⟨m, h, _, hb⟩ => by
  have := hb 1 .refl
  simp [a, show Nat.nth _ 0 = 2 from @Nat.nth_count (W · = 1) _ 2 rfl] at *
  linarith
