import Mathlib

/-!
# Divisor-sum factors needed to cover the radical of an odd perfect number

Source: https://mathoverflow.net/questions/362492
Credit: @shingokmg

Read “the least multiple” in the question as requiring divisibility by the radical
and minimizing the number of selected factors. Factors are indexed by their primes
even when two divisor sums are equal. As the question asks for a deduction about
the minimum, we state an explicit lower bound. A prime cannot divide the divisor
sum of its own prime power.
-/

namespace OMA.S_mo_362492

def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The factor belonging to p in the multiplicative formula for the divisor sum. -/
def factor (n p : ℕ) : ℕ := ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i

def feasibleSizes (n : ℕ) : Set ℕ :=
  {k | ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧
    S.card = k ∧ radical n ∣ ∏ p ∈ S, factor n p}

theorem main : ∀ n : ℕ, Odd n → Nat.Perfect n →
  ∃ k : ℕ, IsLeast (feasibleSizes n) k ∧ 2 ≤ k ∧ k ≤ n.primeFactors.card := by
  sorry

end OMA.S_mo_362492
