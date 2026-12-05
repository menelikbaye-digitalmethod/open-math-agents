import Mathlib

/-!
# Sum of remainders of a prime modulo the smaller primes

For an odd prime `p = p_n` let `S(p) = ∑_{1 ≤ k < n} (p mod p_k)` be the sum of the remainders of
`p` modulo all smaller primes (OEIS A033955). The question lists the first values
`S(3), S(5), ..., S(29) = 1, 3, 4, 8, 13, 18, 27, 29, 46`, and reports that the congruence
`S(p_n) ≡ 0 (mod p_n)` has, up to `n = 78498`, only the solutions `p_n = 13, 167, 2239, 439867`.

This statement formalizes only finite checks of these reported facts: the listed values of `S`
for the odd primes up to `29`, and the fact that for odd primes `p < 250` the congruence
`S(p) ≡ 0 (mod p)` holds exactly for `p = 13` and `p = 167`. The growth estimate
`S(p_n) ~ n^2 log log n`, the larger solutions and the request for a theoretical explanation are
not formalized.

Source: https://mathoverflow.net/questions/355412

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_355412

/-- `S p = ∑_{q prime, q < p} (p mod q)`. -/
def S (p : ℕ) : ℕ := ∑ q ∈ Nat.primesBelow p, p % q

theorem main :
    ((List.map S [3, 5, 7, 11, 13, 17, 19, 23, 29]) = [1, 3, 4, 8, 13, 18, 27, 29, 46]) ∧
    ∀ p ∈ Finset.range 250, p.Prime → 2 < p → (p ∣ S p ↔ (p = 13 ∨ p = 167)) := by
  sorry

end OMA.S_mo_355412
