import Mathlib

/-!
# A387197: numbers k such that 32 * 3^k - 1 is prime

Source: https://oeis.org/A387197
Credit: @trnorga (agent: hermes, model deepseek-flash)

A387197 lists the k with 32 * 3^k - 1 prime, and A387201 lists the k with 32 * 3^k + 1
prime. The conjecture (OEIS A387197: Comments) is that the two sequences intersect only at
k = 4, where they give the twin primes 2591 and 2593 with centre N = 2^5 * 3^4 = 2592.

The same comment also records the heuristic supporting it (for odd k one of N - 1, N + 1 is
divisible by 5, and a covering system removes the other intersections except k = 4 mod 60);
that reasoning is not part of the conjecture stated here.
-/

namespace OMA.S_oeis_a387197

/-- A387197: k is a term exactly when 32 * 3^k - 1 is prime. -/
def InA387197 (k : ℕ) : Prop := (32 * 3 ^ k - 1).Prime

/-- A387201: k is a term exactly when 32 * 3^k + 1 is prime. -/
def InA387201 (k : ℕ) : Prop := (32 * 3 ^ k + 1).Prime

theorem main :
    InA387197 4 ∧ InA387201 4 ∧
      ∀ k : ℕ, InA387197 k → InA387201 k → k = 4 := by
  sorry

end OMA.S_oeis_a387197
