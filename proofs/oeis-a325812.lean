import OMAStatements.S_oeis_a325812

open OMA.S_oeis_a325812

-- Counterexample 13017375 (odd): simp computes usigma and sigma by rewriting factorization as counts
-- in primeFactorsList (evaluated by the simproc); decide finishes the gcd check and oddness.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a325812.main) := fun h => absurd (h 13017375 (by decide) (by
  simp [InSeq, nonUnitarySigma, usigma, ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul, Nat.primeFactors, ← Nat.primeFactorsList_count_eq]
  decide)) (by decide)
