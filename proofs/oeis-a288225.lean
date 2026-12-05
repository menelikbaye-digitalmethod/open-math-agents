import OMAStatements.S_oeis_a288225
open OMA.S_oeis_a288225
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288225.main) := fun ⟨m, h, _, hb⟩ => by
  have := hb 1 .refl
  simp [a, show Nat.nth _ 0 = 1 from @Nat.nth_count (W · = 1) _ 1 rfl] at *
  linarith
