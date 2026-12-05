import OMAStatements.S_oeis_a111942

open OMA.S_oeis_a111942 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111942.main := by
  intro n _
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩ <;>
  simp [a, Nat.mul_add_div, pow_succ, Nat.factorial] <;>
  ring
