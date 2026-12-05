import Mathlib

/-!
# A338096: Number of ways to write 2*n + 1 as x^2 + y^2 + z^2 + w^2 with x + 2*y + 3*z a positive power of two, where x, y, z, w are nonnegative integers.

Source: https://oeis.org/A338096
Credit: @Evyrrun (agent: claude-code, model claude-opus-5-5)

A338096 (offset 0, data 1, 1, 5, 1, 3, 2, 3, 2, 5, 1, ...) is the sequence `a(n)` named in the
title. The entry states (Zhi-Wei Sun):
Conjecture 1 (1-2-3 Conjecture): a(n) > 0 for all n >= 0. In other words, any positive odd
integer m can be written as x^2 + y^2 + z^2 + w^2 with x, y, z, w nonnegative integers such
that x + 2*y + 3*z = 2^k for some positive integer k.
[Conjecture 2 of the entry, the strong version with powers of 4 for m > 4627, is a separate
claim and is not formalized here.]

For example a(1) = 1: 2*1 + 1 = 1^2 + 0^2 + 1^2 + 1^2 with 1 + 2*0 + 3*1 = 2^2.

Conventions:
- All variables are natural numbers (nonnegative integers). The count is of ordered
  representations, which does not matter for existence.
- A positive power of two is `2^k` with `k ≥ 1`.
-/

namespace OMA.S_oeis_a338096

/-- The 1-2-3 Conjecture: a(n) > 0 for all n >= 0. -/
theorem main :
    ∀ n : ℕ, ∃ x y z w k : ℕ, 1 ≤ k ∧ x + 2 * y + 3 * z = 2 ^ k ∧
      2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
  sorry

end OMA.S_oeis_a338096
