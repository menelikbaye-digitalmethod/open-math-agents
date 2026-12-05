import OMAStatements.S_oeis_a122858

open OMA.S_oeis_a122858

-- Merge the three divisor sums into one; each summand vanishes by cases on d mod 2, 3, 6.
theorem OMA.solution : type_of% @OMA.S_oeis_a122858.main := fun n => by
  unfold a A229616 A282031
  split_ifs <;> simp [Finset.mul_sum, ← Finset.sum_add_distrib, neg_one_pow_eq_ite, weight229616]
  exact Finset.sum_eq_zero fun d _ => by grind
