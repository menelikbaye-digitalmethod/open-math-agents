import OMAStatements.S_oeis_a285126
open OMA.S_oeis_a285126
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285126.main) := fun ⟨r, h, _, hb⟩ => by
  have := hb 3 (by simp)
  simp [show a 3 = 3 from @Nat.nth_count (fun i => 1 ≤ i ∧ A285125 i = 0) _ 3 (by decide)] at *
  linarith
