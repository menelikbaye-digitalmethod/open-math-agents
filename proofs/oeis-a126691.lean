import OMAStatements.S_oeis_a126691

open OMA.S_oeis_a126691 in
theorem OMA.solution : type_of% @OMA.S_oeis_a126691.main := by
  intro p
  by_cases h : p < 100
  · unfold IsTerm; revert p; decide +kernel
  · simp [IsTerm, Nat.sub_eq_zero_of_le (by omega : 100 ≤ p), Nat.not_prime_zero]; omega
