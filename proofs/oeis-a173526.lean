import OMAStatements.S_oeis_a173526

open OMA.S_oeis_a173526 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173526.main := by
  refine ⟨rfl,fun i j hj => ?_⟩
  by_cases h : i=0 ∧ j=0
  · simp [h.1,h.2]
  simp [a,A053827,Nat.add_comm (6*i) j,Nat.digits_add 6 (by decide) j i hj (by omega)] <;> omega
