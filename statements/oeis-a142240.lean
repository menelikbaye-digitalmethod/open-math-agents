import Mathlib

/-!
# OEIS A142240: A triangular sequence from the pattern in row sums of Pascal's triangle A007318, Eulerian numbers A008292 and A060187: Delta_diagonal=m; m={0,1,2,3,...k}.

Source: https://oeis.org/A142240

OEIS: "The conjecture that goes with this triangular sequence is that there on n levels like these for Pascal combinatorial quantum levels."

Formalised: every term is either 1 or at least 2.
-/

namespace OMA.S_oeis_a142240

/-- Position (row, column), both 0-indexed, of the `n`-th entry (0-indexed) of the flattened triangle. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => if (pos n).2 = (pos n).1 then ((pos n).1 + 1, 0) else ((pos n).1, (pos n).2 + 1)

/-- Flattened triangle, offset 1. -/
def a (n : ℕ) : ℕ :=
  if (pos (n - 1)).1 = 0 then 1
  else 2 + (pos (n - 1)).2 * ((pos (n - 1)).1 - (pos (n - 1)).2)

theorem main : ∀ n : ℕ, 1 ≤ n → a n = 1 ∨ 2 ≤ a n := by
  sorry

end OMA.S_oeis_a142240
