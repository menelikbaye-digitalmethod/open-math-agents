import Mathlib

/-!
# OEIS A350127: `a(n) = a(a(n-1)) mod 3 + a(n-2)`

Source: https://oeis.org/A350127
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = a(a(n-1)) mod 3 + a(n-2)`, with `a(0) = 0` and `a(1) = 1` (offset 0:
`0, 1, 1, 2, 2, 3, 4, 5, 4, 7, 6, 8, …`). The entry states the conjecture: the density of even
terms is `1/2`.

Conventions:
* The recurrence reads `a(n) = (a(a(n-1)) mod 3) + a(n-2)` for `n ≥ 2`. Every sequence satisfying
  the defining equations is taken into account: the actual sequence only ever looks up earlier
  terms (`a(n-1) < n`), so by strong induction it is the unique such sequence.
* Density of even terms: the number of `n < N` with `a(n)` even, divided by `N`, tends to `1/2`.
-/

namespace OMA.S_oeis_a350127

open Filter Topology

/-- `a` satisfies the defining equations of A350127. -/
def IsA350127 (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n, 2 ≤ n → a n = a (a (n - 1)) % 3 + a (n - 2)

/-- The conjecture stated in the entry: the even terms have density `1/2`. -/
theorem main : ∀ a : ℕ → ℕ, IsA350127 a →
    Tendsto (fun N : ℕ => (((Finset.range N).filter fun n => Even (a n)).card : ℝ) / N)
      atTop (𝓝 (1 / 2)) := by
  sorry

end OMA.S_oeis_a350127
