import OMAStatements.S_arxiv_2511_14526

-- Step arxiv-2511.14526
-- Credit: @uchiha-asha
-- Problem: arXiv 2511.14526 (Dirichlet's theorem on primes in arithmetic progressions)
-- Mathlib proves it as `Nat.infinite_setOfPred_prime_and_modEq`, for modulus d ≠ 0.
theorem OMA.solution : type_of% @OMA.S_arxiv_2511_14526.main :=
  fun _ _ h => Nat.infinite_setOfPred_prime_and_modEq h.ne'
