import Mathlib

/-!
# A386424: Numbers k such that sigma(k) has the same powerful part as k has, where sigma is the sum of divisors function.

Source: https://oeis.org/A386424
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A386424 (Antti Karttunen, Aug 17 2025), Conjecture 1:
Conjecture 1: the initial 1 is the only square in this sequence, and a(2) = 2 is the only term
that is twice a square.

Conventions:
* The sequence has offset 1 (data 1, 2, 5, 12, 13, 26, 29, 37, 41, 44, 56, 61, ...).
* The powerful part of n is the product of the prime powers p^e exactly dividing n with e >= 2
  (helper `pp`, over `Nat.primeFactors n` with exponents `Nat.factorization n p`); sigma(k) is `∑
  d ∈ k.divisors, d`. The terms are the k >= 1 with pp(sigma(k)) = pp(k); a square is `IsSquare`,
  and twice a square is 2*m^2.
-/

namespace OMA.S_oeis_a386424

/-- The powerful part of n. -/
def pp (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
    p ^ n.factorization p

/-- The conjecture recorded in A386424. -/
theorem main : ∀ k : ℕ, 1 ≤ k → pp (∑ d ∈ k.divisors, d) = pp k →
    (IsSquare k → k = 1) ∧ (∀ m : ℕ, k = 2 * m ^ 2 → k = 2) := by
  sorry

end OMA.S_oeis_a386424
