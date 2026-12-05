import Mathlib

/-!
# A358272: a multiplicative sequence and a Liouville-function sum

Source: https://oeis.org/A358272
Credit: @stoyanov-x

OEIS A358272 defines the multiplicative sequence `a` by
`a(p^e) = (-1)^e * p^(2 * floor(e/2))` for prime `p`, with the multiplicative
extension to positive integers.  The entry conjectures, for every positive
integer `n`,
`a(n) = sum_(k=1)^n gcd(k,n) * lambda(gcd(k,n))`,
where `lambda` is the Liouville function (OEIS A008836).

Mathlib's `ArithmeticFunction.liouville` supplies `lambda`, and the sequence
is written as the finite product of its prime-power values.
-/

namespace OMA.S_oeis_a358272

/-- The multiplicative sequence A358272, evaluated from its prime factorization. -/
noncomputable def a (n : ℕ) : ℤ :=
  ∏ p ∈ n.primeFactors,
    (-1 : ℤ) ^ n.factorization p * (p : ℤ) ^ (2 * (n.factorization p / 2))

/-- The divisor-sum formula conjectured in OEIS A358272. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      a n = ∑ k ∈ Finset.Icc 1 n,
        (Nat.gcd k n : ℤ) * ArithmeticFunction.liouville (Nat.gcd k n) := by
  sorry

end OMA.S_oeis_a358272
