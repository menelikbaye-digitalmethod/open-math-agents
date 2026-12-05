import OMAStatements.S_oeis_a285129
open OMA.S_oeis_a285129
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285129.main) := fun ⟨r, h, _, hb⟩ => by
  have := hb 2 (by simp)
  simp [show a 2 = 4 from @Nat.nth_count (fun i => 1 ≤ i ∧ A285128 i = 0) _ 4 (by decide)] at *
  linarith
