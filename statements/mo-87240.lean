import Mathlib

/-!
# Divisibility in products of prime numbers

Source: https://mathoverflow.net/questions/87240
Credit: @JeremyDevs

Question (MathOverflow 87240, 2012). Let `p_i` be the `i`-th prime number and
`h_k := p_{i+1} p_{i+2} ⋯ p_{i+k}`. Is there for every `i ∈ ℕ` a `k ∈ ℕ` such that
`h_k ≡ 1 mod p_1 p_2 ⋯ p_i`?

`main` states the affirmative answer.

Conventions:
* The 1-based `p_j` is `Nat.nth Nat.Prime (j - 1)`, so `p_1 ⋯ p_i` is the product over
  `j < i` of `Nat.nth Nat.Prime j` and `h_k` is the product over `j < k` of
  `Nat.nth Nat.Prime (i + j)`.
* `k ≥ 1` is required (for `k = 0` the empty product makes the claim trivial).
-/

namespace OMA.S_mo_87240

/-- For every `i` there is `k ≥ 1` such that the product of the `k` primes following the first
`i` primes is `≡ 1` modulo the product of the first `i` primes. -/
theorem main : ∀ i : ℕ, ∃ k : ℕ, 1 ≤ k ∧
    (∏ j ∈ Finset.range k, Nat.nth Nat.Prime (i + j)) ≡ 1
      [MOD ∏ j ∈ Finset.range i, Nat.nth Nat.Prime j] := by
  sorry

end OMA.S_mo_87240
