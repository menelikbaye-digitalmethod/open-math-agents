import OMAStatements.S_oeis_a263810

theorem OMA.solution : type_of% @OMA.S_oeis_a263810.main := by
  intro p _ h
  refine ⟨(Nat.divisors p).card, ?_⟩
  rw [mul_comm]
  omega