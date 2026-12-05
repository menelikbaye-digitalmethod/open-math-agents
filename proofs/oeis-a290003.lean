import OMAStatements.S_oeis_a290003

open OMA.S_oeis_a290003 in
theorem OMA.solution : type_of% @OMA.S_oeis_a290003.main := by
  intro p hp _
  simp (disch := omega) [a, hp.divisors, Finset.sum_pair, term, firstChoose, Nat.choose_eq_zero_of_lt, hp.ne_zero]
