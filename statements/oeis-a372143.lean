import Mathlib

/-!
# A372143: a parent and its two children share a 1 bit

Source: https://oeis.org/A372143
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: lexicographically earliest sequence of distinct nonnegative integers such that for any
`n > 0`, the binary expansions of `a(n)`, `a(2*n)` and `a(2*n+1)` have a common 1 bit, i.e.
`a(n) AND a(2*n) AND a(2*n+1) <> 0` (bitwise AND).
Data (offset 0): `0, 1, 3, 5, 2, 6, 4, 7, 10, 11, 12, 13, 14, 15, 9, 17, 8, 24, 18, 19, ...`

Conjecture (R. Sigrist, comment in the entry): this sequence is a permutation of the nonnegative
integers.

Formalization. The term `a(0)` is unconstrained, so it is 0. Every term of index `n >= 1` takes
part in a triple, so it must be nonzero; hence `a(1) = 1`. For `k >= 1`, a value `x` for `a(2k)`
can be continued to a full sequence exactly when it is unused and shares a 1 bit with `a(k)`
(afterwards infinitely many unused numbers contain that common bit), and then `a(2k+1)` must be
unused and share a 1 bit with `a(k) AND a(2k)`. So the lexicographically earliest sequence is the
greedy one defined below by well-founded recursion: `a 0 = 0`, `a 1 = 1`, and for `n >= 2`,
`a n` is the least number different from all previous terms such that
`x &&& a (n / 2) ≠ 0` if `n` is even, and `x &&& a (n / 2) &&& a (n - 1) ≠ 0` if `n` is odd.
The statement says that every natural number occurs and that no value occurs twice.
-/

namespace OMA.S_oeis_a372143

/-- The greedy sequence: `a 0 = 0`, `a 1 = 1`; for `n ≥ 2` the least unused number sharing a 1 bit
with the parent `a (n / 2)` (for even `n`), respectively with the parent and the sibling
`a (n - 1)` (for odd `n`). -/
noncomputable def a (n : ℕ) : ℕ :=
  if _h : n ≤ 1 then n
  else if n % 2 = 0 then
    sInf {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& a (n / 2) ≠ 0}
  else
    sInf {x : ℕ | (∀ i : Fin n, a i ≠ x) ∧ x &&& a (n / 2) &&& a (n - 1) ≠ 0}
termination_by n
decreasing_by
  all_goals first
    | exact i.isLt
    | omega

/-- The sequence is a permutation of the nonnegative integers. -/
theorem main : (∀ m : ℕ, ∃ n, a n = m) ∧ Function.Injective a := by sorry

end OMA.S_oeis_a372143
