import OMAStatements.S_oeis_a338075
open OMA.S_oeis_a338075

-- G.f. coefficientwise; recurrence: unfold the factorials down to (3n)! and n!, then clear denominators.
theorem OMA.solution : type_of% @OMA.S_oeis_a338075.main :=
  ⟨by ext (_|n) <;> simp [a, add_mul, add_comm], fun n => by simp [a, t, mul_add, Nat.factorial]; field_simp; ring⟩
