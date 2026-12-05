import Mathlib

/-!
# OEIS A247790: Primes p such that sigma(sigma(2p-1)) is prime

Source: https://oeis.org/A247790
Credit: Sudharsan Rajendiran

A247790 lists the primes `p` such that `sigma(sigma(2p - 1))` is a prime `q` (known terms 2, 28669,
126961, 500461553802019261, with corresponding `q` = 7, 131071, 524287, 2^61 - 1). The OEIS entry
conjectures that the primes `q` are Mersenne primes (A000668). We state: for every prime `p`, if
`sigma(sigma(2p - 1))` is prime then it equals `2^k - 1` for some `k`.

Conventions: `sigma` is the sum of divisors, `ArithmeticFunction.sigma 1`. A Mersenne prime is a
prime of the form `2^k - 1`; since the value is assumed prime, it suffices to assert this form.
-/

namespace OMA.S_oeis_a247790

/-- `sigma(sigma(2p - 1))`, the value whose primality defines A247790. -/
def q (p : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2 * p - 1))

theorem main :
    ∀ p : ℕ, p.Prime → (q p).Prime → ∃ k : ℕ, q p = 2 ^ k - 1 := by
  sorry

end OMA.S_oeis_a247790
