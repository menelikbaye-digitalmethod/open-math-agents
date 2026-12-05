import OMAStatements.S_oeis_a005810

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a005810.main) := fun h => Nat.not_prime_one ((h 1 le_rfl).mp (by decide))
