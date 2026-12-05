import Mathlib

/-!
# A066175: Numbers k such that sigma(phi(sigma(k))) = k

Source: https://oeis.org/A066175
Credit: @trnorga

The entry defines the sequence of numbers `k` with `sigma(phi(sigma(k))) = k`, where `sigma` is
the sum-of-divisors function A000203 and `phi` is Euler's totient A000010.  Its terms begin

  1, 3, 7, 15, 31, 127, 1023, 8191, 131071, 524287, 2147483647,

and the extension line of the entry notes that there are no more terms below 4000000000.

The entry asks: *Is this sequence infinite?*  That question is the conjecture stated below, in the
form `Set.Infinite` of the set of such `k`.  Since the sequence is a list of positive integers we
restrict to `0 < k`; at `k = 0` one has `sigma 0 = phi 0 = 0` and so `k = 0` would be a term of the
set defined by the raw equation, which is not part of the OEIS sequence (a degenerate case only,
it does not affect infinitude).

Remark on the source (Peter Bala / Altug Alkan comments, not part of the statement below): every
`k = 2^p - 1` with `p = 1` or `2^p - 1` a Mersenne prime is a term, so the infinitude of the
Mersenne primes would imply the conjecture; Alkan further observes that for such `k` the number
`A000217(k)` satisfies `sigma(A000217(k))` divisible by `A000217(k)`.
-/

namespace OMA.S_oeis_a066175

/-- `k ↦ sigma(phi(sigma(k)))`, with `sigma = ArithmeticFunction.sigma 1` (A000203) and
`phi = Nat.totient` (A000010). -/
def sigmaPhiSigma (k : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 (Nat.totient (ArithmeticFunction.sigma 1 k))

theorem main : Set.Infinite {k : ℕ | 0 < k ∧ sigmaPhiSigma k = k} := by
  sorry

end OMA.S_oeis_a066175
