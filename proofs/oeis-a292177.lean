import OMAStatements.S_oeis_a292177

open OMA.S_oeis_a292177 in
theorem OMA.solution : type_of% @OMA.S_oeis_a292177.main := by
  intro p hp hodd
  have hp3 := hp.odd_iff.mp hodd
  have hpos : 0 < p - 2 := by omega
  have hn : ¬ p ≤ 2 := by omega
  simp [coefficient, hp.divisors, hp.ne_one.symm, Nat.div_self hp.pos,
    positiveCoefficient, negativeCoefficient, hp.two_le, hn,
    Nat.choose_eq_zero_of_lt hpos]
