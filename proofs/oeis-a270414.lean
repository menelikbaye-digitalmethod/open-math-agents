import OMAStatements.S_oeis_a270414

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a270414.main) := by
  intro h
  simpa [Nat.not_prime_zero] using h 0
