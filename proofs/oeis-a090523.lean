import OMAStatements.S_oeis_a090523

open Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a090523.main := fun n hn => by
  have : 6 ≤ n ! := factorial_le hn
  obtain ⟨p, hp, h, k⟩ := exists_prime_lt_and_le_two_mul (n ! / 4) (by omega)
  refine (sInf_mem (s := {q | _ ∧ _}) ⟨p, hp, ?_⟩).1.ne_zero
  have := (le_div_iff_mul_le hp.pos).2 (by omega : 2 * p ≤ n !)
  have := (div_lt_iff_lt_mul hp.pos).2 (by omega : n ! < 4 * p)
  interval_cases n ! / p <;> decide
