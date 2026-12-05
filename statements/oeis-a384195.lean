import Mathlib

/-!
# OEIS A384195: `a(n) = τ(n+1) - τ(n-1)`

Source: https://oeis.org/A384195
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = τ(n+1) - τ(n-1)`, where `τ(n)` is the number of divisors of `n` (offset 2:
`1, 1, 0, 1, 0, 0, 1, 0, -1, …`; e.g. `a(10) = τ(11) - τ(9) = 2 - 3 = -1`). The entry states the
conjecture: `a(n) = 0` for an infinite number of values.

Conventions:
* `τ(m)` is `(Nat.divisors m).card`; the indices are `n ≥ 2`.
-/

namespace OMA.S_oeis_a384195

/-- The conjecture stated in the entry: `τ(n+1) = τ(n-1)` for infinitely many `n ≥ 2`. -/
theorem main : {n : ℕ | 2 ≤ n ∧ (n + 1).divisors.card = (n - 1).divisors.card}.Infinite := by
  sorry

end OMA.S_oeis_a384195
