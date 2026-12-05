import OMAStatements.S_oeis_a383274

open OMA.S_oeis_a383274 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a383274.main) := by
  intro h
  have e := (h 3 Nat.prime_three).2.1 (Or.inl rfl) 1 1 (by decide)
  exact (by decide +kernel : ¬ (S 3 : ℤ) ≡ 2 * 1^2 - 2*3 [ZMOD 3^2]) e
