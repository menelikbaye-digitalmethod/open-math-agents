import OMAStatements.S_oeis_a256625

open OMA.S_oeis_a256625 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256625.main) := fun H => by
  have h := (H.1 2 (by decide)).1
  rw [show a 2 = 3 by decide] at h
  norm_num [primorialA, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] at h
