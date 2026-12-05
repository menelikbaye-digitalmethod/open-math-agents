import OMAStatements.S_oeis_a215462

theorem OMA.solution : type_of% @OMA.S_oeis_a215462.main := fun n _ => by
  refine ⟨5*(3+2*(2*n%3)), 3*(2*n/3-5-3*(2*n%3)), Nat.odd_iff.2 ?_, Nat.odd_iff.2 ?_,
    Nat.not_prime_mul ?_ ?_, Nat.not_prime_mul ?_ ?_, ?_⟩ <;> omega
