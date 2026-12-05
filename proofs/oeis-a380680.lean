import OMAStatements.S_oeis_a380680

open OMA.S_oeis_a380680 PowerSeries

-- At n = 1 (a square) simp computes A380680 1 = 4, so A380680 1 % 4 = 0, not 2.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380680.main) := fun h => by
  simpa [A380680, term, mul_assoc, coeff_X_pow_mul', invOneSubTwoXpow, map_ofNat] using h 1
