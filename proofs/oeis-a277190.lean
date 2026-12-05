import OMAStatements.S_oeis_a277190

open OMA.S_oeis_a277190

theorem OMA.solution : type_of% @OMA.S_oeis_a277190.main := by
  rintro hu n ⟨_,hn⟩ hp
  apply hn
  simp [factorsAt, UniqueFactorizationMonoid.normalizedFactors_irreducible (hu n hp),
    Nat.primeFactorsList_prime hp]
