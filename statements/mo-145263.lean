import Mathlib

/-!
# Sums of two consecutive odd primes have at least three prime factors

The question says that, after proving that the sum of two consecutive odd primes always has at
least three prime divisors, it asks for the least `k` such that only finitely many sums of two
consecutive primes are divisible by `k`.

This file formalizes the remark about the sum: for consecutive primes `p < q` with `p ≥ 3`, the
sum `p + q` has at least three prime factors counted with multiplicity (counting distinct prime
divisors would be false, e.g. `3 + 5 = 8 = 2^3`). The question's actual ask (the least `k`, and
the cases `k = 1, 2, 3, 4, 6`) is not formalized.

Source: https://mathoverflow.net/questions/145263
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_145263

theorem main : ∀ p q : ℕ, p.Prime → q.Prime → 3 ≤ p → p < q →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 3 ≤ (p + q).primeFactorsList.length := by
  sorry

end OMA.S_mo_145263
