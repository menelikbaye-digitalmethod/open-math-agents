import Mathlib

/-!
# OEIS A164014: Hurwitz equations solvable only for `z = k`

Source: https://oeis.org/A164014
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the numbers `k` for which the Hurwitz equation
`x_1² + x_2² + ⋯ + x_k² = z · x_1 x_2 ⋯ x_k` has (positive integer) solutions only for `z = k`
(offset 1: `12, 24, 32, 48, 60, 108, 240, 384, 480, 608, 972, 984, 1020, 2688`). The entry
states: conjectured finite (any further terms are greater than `10^8`).

Conventions:
* Solutions are tuples of positive integers `x_1, …, x_k`, and `z` is a natural number (it is
  then automatically positive). The value `z = k` always has the solution `x_1 = ⋯ = x_k = 1`,
  so `k` is a term exactly when no other `z` admits a solution. Terms are taken with `k ≥ 1`.
-/

namespace OMA.S_oeis_a164014

/-- The Hurwitz equation `x_1² + ⋯ + x_k² = z · x_1 ⋯ x_k` has a solution in positive integers. -/
def HasSolution (k z : ℕ) : Prop :=
  ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i ^ 2 = z * ∏ i, x i

/-- `k` is a term: `k ≥ 1` and the Hurwitz equation in `k` variables has solutions only for
`z = k`. -/
def IsTerm (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ z : ℕ, HasSolution k z → z = k

/-- The conjecture stated in the entry: the sequence is finite. -/
theorem main : {k : ℕ | IsTerm k}.Finite := by
  sorry

end OMA.S_oeis_a164014
