import Mathlib

/-!
# Divisor sums of the Jordan totient function

Source: https://mathoverflow.net/questions/472150
Credit: @zarnab222-dev

The question builds lattices from number theoretic identities and states, for the Jordan
totient function `J_k`, the identity `sum over d dividing n of J_k(d) = n^k` (written in the
source with a typo as `J_k(n)` inside the sum; the summand is `J_k(d)`). This file states that
identity for every `k` and every positive integer `n`. Convention: `J_k(n)` is given by the
product formula `n^k * prod over primes p dividing n of (1 - 1/p^k)`, computed in the rationals.
-/

namespace OMA.S_mo_472150

/-- The Jordan totient function by its product formula. -/
def jordan (k n : ℕ) : ℚ :=
  (n : ℚ) ^ k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℚ) ^ k)

theorem main : ∀ k n : ℕ, 0 < n → ∑ d ∈ n.divisors, jordan k d = (n : ℚ) ^ k := by
  sorry

end OMA.S_mo_472150
