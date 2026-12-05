import Mathlib

/-!
# A372031: lexicographically earliest sequence with a(2n+2) = a(2n+1) * a(n+1)

Source: https://oeis.org/A372031
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: lexicographically earliest sequence of distinct positive integers such that for any
`n > 0`, `a(2*n+2) = a(2*n+1) * a(n+1)`.
Data (offset 1): `1, 2, 3, 6, 4, 12, 5, 30, 7, 28, 8, 96, 9, 45, 10, 300, 11, 77, 13, 364, ...`

Conjecture (R. Sigrist, comment in the entry): this sequence is a permutation of the positive
integers.

Formalization. The first two terms are unconstrained, so they are 1 and 2. For `t >= 2` the term
`a(2t)` is forced to be `a(2t-1) * a(t)`, where `a(t)` is already known when `a(2t-1)` is chosen.
A choice `x` for `a(2t-1)` can be continued to an infinite sequence exactly when `x` and the
forced next term `x * a(t)` are both unused (afterwards a large enough choice is always
available), so the lexicographically earliest sequence takes for `a(2t-1)` the least positive `x`
such that neither `x` nor `x * a(t)` occurs among the earlier terms. This is the definition `a`
below, with the OEIS indexing (`a 0 = 0` is a dummy value outside the sequence); for instance
`a 9 = 7` because 6 is already used, and `a 10 = 7 * a 5 = 28`. The statement says that every
positive integer occurs at some index `n >= 1` and that no value occurs at two different indices
`>= 1`.
-/

namespace OMA.S_oeis_a372031

/-- `a 1 = 1`, `a 2 = 2`; for even `n ≥ 4`, `a n = a (n - 1) * a (n / 2)`; for odd `n ≥ 3`, the
least positive `x` such that neither `x` nor `x * a ((n + 1) / 2)` is among `a 1, ..., a (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 2 then n
  else if n % 2 = 0 then a (n - 1) * a (n / 2)
  else sInf {x : ℕ | 0 < x ∧
    ∀ i : Fin n, 0 < (i : ℕ) → a i ≠ x ∧ a i ≠ x * a ((n + 1) / 2)}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence `a 1, a 2, ...` is a permutation of the positive integers. -/
theorem main : (∀ m : ℕ, 0 < m → ∃ n, 0 < n ∧ a n = m) ∧
    ∀ i j : ℕ, 0 < i → 0 < j → a i = a j → i = j := by sorry

end OMA.S_oeis_a372031
