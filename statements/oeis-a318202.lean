import Mathlib

/-!
# A318202: Prime numbers p such that p-3 cannot be written as sum of two twin prime numbers (not necessarily forming a pair of twin primes).

Source: https://oeis.org/A318202
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A318202 (Dimitris Valianatos, Aug 21 2018), Conjecture
1: Conjecture 1: All prime numbers >= 11 can be written as sum of 3 twin prime numbers.

Conventions:
* The sequence has offset 1 (data 2, 3, 5, 7, 97, 101, 521, 787, 907, 911, 1117, 1151, ...).
* A twin prime number is a prime q such that q - 2 or q + 2 is also prime (predicate `Twin`; the
  truncated values q - 2 = 0, 1 for q = 2, 3 are not prime). The three summands need not be
  distinct.
-/

namespace OMA.S_oeis_a318202

/-- q is a twin prime number (a member of a twin prime pair). -/
def Twin (q : ℕ) : Prop := q.Prime ∧ ((q + 2).Prime ∨ (q - 2).Prime)

/-- The conjecture recorded in A318202. -/
theorem main : ∀ p : ℕ, p.Prime → 11 ≤ p → ∃ a b c : ℕ, Twin a ∧ Twin b ∧ Twin c ∧
    p = a + b + c := by
  sorry

end OMA.S_oeis_a318202
