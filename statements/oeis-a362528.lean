import Mathlib

/-!
# OEIS A362528: numbers with at least three representations as Lucas number plus square

Source: https://oeis.org/A362528
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers that can be written in at least `3` ways as the sum of a Lucas
number (A000032) and a square, i.e. the numbers `k` such that `k = L(x) + y²` with `x, y ≥ 0` has
at least `3` solutions (offset 1: `11, 27, 488, 683, …`; e.g.
`11 = L(0) + 3² = L(4) + 2² = L(5) + 0²`). The entry states the conjecture: there are never more
than `3` solutions.

Conventions:
* The Lucas numbers are `L(0) = 2`, `L(1) = 1`, `L(n+2) = L(n+1) + L(n)` (A000032).
* A solution is a pair `(x, y)` of natural numbers with `L(x) + y² = k`; for each `k` there are
  finitely many. The conjecture: for every `k`, at most `3` solutions.
-/

namespace OMA.S_oeis_a362528

/-- The Lucas numbers A000032. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- The conjecture stated in the entry: no `k` has more than `3` representations
`k = L(x) + y²`. -/
theorem main : ∀ k : ℕ, {xy : ℕ × ℕ | lucas xy.1 + xy.2 ^ 2 = k}.ncard ≤ 3 := by
  sorry

end OMA.S_oeis_a362528
