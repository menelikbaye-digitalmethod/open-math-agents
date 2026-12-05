import Mathlib

/-!
# A228018: Prime powers p (A025475) such that the sum of the proper divisors of p is also a prime power.

Source: https://oeis.org/A228018

Claims (from the entry, comment by Pontus von Brömssen, Sep 17 2024):
"All squares of Mersenne primes are terms."
"All terms are odd. Otherwise, 2^k would be a term for some positive k >= 2 and then
A001065(2^k) = 2^k-1 would be a prime power in A025475, which is impossible by Catalan's
conjecture (Mihăilescu's theorem)."

Formalization notes.
* A025475 is "1 and the prime powers p^m where m >= 2", i.e. 1 together with the prime powers
  that are not primes; this is `a025475`.
* A001065(k), the sum of the proper divisors of k, is `∑ d ∈ k.properDivisors, d`.
* `a228018 k` says that k and A001065(k) are both in A025475 (the %C line "Numbers k such that
  both k and A001065(k) are in A025475"). The terms 9, 49, 243, 961 and the absence of other
  terms below 100 were checked.
* A Mersenne prime (A000668) is a prime of the form 2^m - 1.
* The two claims are stated as a conjunction. The numerical bound on a(10) in the same comment
  is not part of this statement.
-/

namespace OMA.S_oeis_a228018

/-- Membership in A025475: 1 and the prime powers p^m with m >= 2. -/
def a025475 (n : ℕ) : Prop := n = 1 ∨ (IsPrimePow n ∧ ¬ n.Prime)

/-- Membership in A228018. -/
def a228018 (n : ℕ) : Prop := a025475 n ∧ a025475 (∑ d ∈ n.properDivisors, d)

theorem main :
    (∀ p : ℕ, p.Prime → (∃ m : ℕ, p = 2 ^ m - 1) → a228018 (p ^ 2)) ∧
    (∀ n : ℕ, a228018 n → Odd n) := by
  sorry

end OMA.S_oeis_a228018
