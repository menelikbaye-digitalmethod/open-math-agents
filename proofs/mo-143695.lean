import OMAStatements.S_mo_143695

theorem OMA.solution : type_of% @OMA.S_mo_143695.main := by
  intro p hp
  rw [← pow_mul, Nat.sum_divisors_prime_pow hp]
  norm_num [Finset.sum_range_succ]
  ring