import OMAStatements.S_oeis_a011257

/-!
Counterexample to Labos Elemer's 2001 conjecture in A011257. The integer
below is twice a square, so its divisor sum is odd. Its totient times its
divisor sum is nevertheless a square. The factorization was found by
matching the parities of the prime exponents in the products
phi(p^e) * sigma(p^e) = p^(e-1) * (p^(e+1)-1).
Santos Cruz and Luca used the same parity method for cubes in their 2015
paper (https://doi.org/10.2140/involve.2015.8.745).
-/

namespace OddDivisorSum

def k : ℕ := 2^3 * 29^2 * 37^2 * 59^2 * 313^2 * 3541^2

end OddDivisorSum

open OddDivisorSum ArithmeticFunction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a011257.main) := fun h => by
  have e : OMA.S_oeis_a011257.sigma k = 80238418648671308738895 := by
    simp (disch := norm_num) only [k, OMA.S_oeis_a011257.sigma, ← sigma_one_apply,
      isMultiplicative_sigma.map_mul_of_coprime, sigma_one_apply_prime_pow, Finset.sum_range_succ]
    norm_num
  have t : k.totient = 18122928246178169057280 := by
    simp (disch := norm_num) only [k, Nat.totient_mul, Nat.totient_prime_pow]
    norm_num
  have := h k (by norm_num [k]) ⟨38133385684419294884160, by rw [t, e]⟩
  rw [e] at this
  norm_num at this
