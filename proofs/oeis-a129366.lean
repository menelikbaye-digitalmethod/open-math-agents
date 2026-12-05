import OMAStatements.S_oeis_a129366

-- The first admissible index already contradicts the recurrence. Expand the
-- finite sums and use the closed formula for Catalan numbers to check it.
open OMA.S_oeis_a129366 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a129366.main) := by
  intro recurrence
  have atSix := recurrence 6 le_rfl
  norm_num [a, Finset.sum_range_succ, catalan_eq_centralBinom_div,
    Nat.centralBinom_eq_two_mul_choose, Nat.choose] at atSix
