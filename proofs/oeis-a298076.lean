import OMAStatements.S_oeis_a298076
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298076.main) := fun h => absurd ((h (-2) (by decide) 4 (by decide) (by decide)).1 fun d hd => by obtain rfl | rfl := (Nat.dvd_prime (by decide)).1 hd <;> rfl).1 (by decide)
