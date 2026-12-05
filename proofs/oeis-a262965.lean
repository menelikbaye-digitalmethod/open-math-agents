import OMAStatements.S_oeis_a262965

open Nat OMA.S_oeis_a262965 in
-- Uniform witness k = p * q ^ totient (p + q) with q any prime above p = prime(n):
-- sopf k = p + q and q ^ totient (p + q) = 1 mod p + q (Euler), so k mod (p + q) = p.
theorem OMA.solution : type_of% @OMA.S_oeis_a262965.main := fun n _ => by
  have hp := prime_nth_prime (n - 1)
  generalize nth Nat.Prime (n - 1) = p at *
  obtain ⟨q, h, hq⟩ := exists_infinite_primes (p + 1)
  refine ⟨p * q ^ φ (p + q), by simp [hp.pos, hq.pos], ?_⟩
  simp [sopf, primeFactors_mul, hp, hq, hp.ne_zero, hq.ne_zero, primeFactors_pow, show p ≠ q by omega]
  rw [(ModEq.pow_totient (by simp [coprime_primes hq hp]; omega)).mul_left p, mul_one,
    mod_eq_of_lt (by omega)]
