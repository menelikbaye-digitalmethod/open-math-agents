import Mathlib

/-!
# A133123: Double Sophie Germain semiprimes: semiprimes s such that s1=2s+1 and s2=2s1+1 are also semiprimes.

Source: https://oeis.org/A133123
Credit: @chmillera-hub

The entry records that the conjecture of Dickson implies this sequence is infinite. The
statement below is that infinitude.

A semiprime is a product of exactly two primes, counted with multiplicity, which means
`ArithmeticFunction.cardFactors` takes the value 2. The first term is `38 = 2 * 19`, with
`2 * 38 + 1 = 77 = 7 * 11` and `2 * 77 + 1 = 155 = 5 * 31`.
-/

namespace OMA.S_oeis_a133123

/-- There are infinitely many semiprimes `s` such that `2 * s + 1` and `2 * (2 * s + 1) + 1`
are also semiprimes. -/
theorem main : {s : ℕ | ArithmeticFunction.cardFactors s = 2 ∧
    ArithmeticFunction.cardFactors (2 * s + 1) = 2 ∧
    ArithmeticFunction.cardFactors (2 * (2 * s + 1) + 1) = 2}.Infinite := by
  sorry

end OMA.S_oeis_a133123
