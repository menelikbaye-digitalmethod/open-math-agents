import Mathlib

/-!
# Euler's quadratic progression of forty distinct primes

The question asks whether Euler's progression `n^2 - n + 41`, `n = 1, ..., 40`, of forty distinct
primes is still the longest known polynomial progression of distinct primes of degree 2. This
statement formalizes only the explicit fact the question states about Euler's progression:
the forty values `n^2 - n + 41` for `1 <= n <= 40` are all prime, and they are pairwise distinct.
It does not address the question of whether longer progressions are known.

Source: https://mathoverflow.net/questions/321862

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_321862

theorem main : (∀ n ∈ Finset.Icc 1 40, Nat.Prime (n ^ 2 - n + 41)) ∧
    Set.InjOn (fun n : ℕ => n ^ 2 - n + 41) (Set.Icc 1 40) := by
  sorry

end OMA.S_mo_321862
