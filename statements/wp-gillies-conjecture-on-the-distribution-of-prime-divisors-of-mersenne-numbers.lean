import Mathlib

/-!
# The congruence restriction on Mersenne prime divisors

Source: https://en.wikipedia.org/wiki/Gillies%27_conjecture
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the elementary divisor restriction behind the distribution
problem. If the exponent p is an odd prime and q is a prime divisor
of 2^p minus one, then q is congruent to one modulo 2p. In particular
no such divisor is below 2p+1.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers

theorem main : ∀ (p q : ℕ), p.Prime → p ≠ 2 → q.Prime →
    q ∣ mersenne p → 2*p ∣ q-1 ∧ 2*p+1 ≤ q := by
  sorry

end OMA.S_wp_gillies_conjecture_on_the_distribution_of_prime_divisors_of_mersenne_numbers
