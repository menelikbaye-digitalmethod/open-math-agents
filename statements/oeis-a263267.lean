import Mathlib

/-!
# OEIS A263267: the tree defined by A049820(child) = parent

Source: https://oeis.org/A263267

A263267 is the breadth-first traversal of the tree defined by the edge relation
`A049820(child) = parent`, where `A049820(n) = n - d(n)` and `d(n)` is the number of
divisors of `n`. The root is `0`, whose children are `1` and `2`.

Conjecture (source): the terms of A259934 trace the only infinite path in this tree.

Formalization: an infinite path from the root is a strictly increasing sequence
`f : ℕ → ℕ` with `f 0 = 0` and `A049820 (f (k+1)) = f k` for all `k`. The conjecture
is that there is exactly one such path.

-- Credit: @max-otc
-/

namespace OMA.S_oeis_a263267

/-- A049820: `n - d(n)`, where `d(n)` is the number of divisors of `n`. -/
def A049820 (n : ℕ) : ℕ := n - (Nat.divisors n).card

/-- The tree has exactly one infinite path starting at the root `0`. -/
theorem main :
    ∃! f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ k, A049820 (f (k + 1)) = f k := by
  sorry

end OMA.S_oeis_a263267
