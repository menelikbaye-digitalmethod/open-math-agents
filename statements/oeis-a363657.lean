import Mathlib

namespace OMA.S_oeis_a363657

/-- The product of the positive and negative divisors of a positive integer. -/
def signedDivisorProduct (n : ℕ) : ℤ :=
  (-(n : ℤ)) ^ n.divisors.card

/-- OEIS A363657, with the exceptions stated in Simon K. Jensen's Conjecture 1.
A negative record of the signed divisor product, apart from 1, 4, and 36, has
absolute value bounded by that of the signed divisor product at a smaller argument. -/
theorem main :
    ∀ n : ℕ, 0 < n → n ≠ 1 → n ≠ 4 → n ≠ 36 →
      signedDivisorProduct n < 0 →
      (∀ k : ℕ, 0 < k → k < n → signedDivisorProduct n < signedDivisorProduct k) →
      ∃ m : ℕ, 0 < m ∧ m < n ∧ |signedDivisorProduct n| ≤ |signedDivisorProduct m| := by
  sorry

end OMA.S_oeis_a363657
