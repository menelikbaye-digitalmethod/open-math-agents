import OMAStatements.S_oeis_a285130
open OMA.S_oeis_a285130
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285130.main) := fun ⟨r, h, _, hb⟩ => by
  have := hb 2 (by simp)
  simp [show a 2 = 3 from @Nat.nth_count (fun i => 1 ≤ i ∧ A285128 i = 1) _ 3 (by decide)] at *
  linarith
