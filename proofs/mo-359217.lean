import OMAStatements.S_mo_359217

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359217.main) :=
  fun h => absurd (h 3 Nat.prime_three) (by decide)
