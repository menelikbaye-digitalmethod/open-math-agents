import Mathlib

/-!
# OEIS A240809: `a(n) = a(n - a(n-2)) + a(n - a(n-4))`

Source: https://oeis.org/A240809
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = n` for `1 ≤ n ≤ 4`; thereafter `a(n) = a(n - a(n-2)) + a(n - a(n-4))` (offset 1:
`1, 2, 3, 4, 6, 6, 5, 6, 7, 8, 10, 10, 9, 10, 12, …`). The entry states: conjectured to be
infinite.

Conventions:
* Like Hofstadter's Q-sequence, such a recursion could die: it stops being defined as soon as an
  index `n - a(n-2)` or `n - a(n-4)` falls outside `1, …, n - 1`. Being infinite means that this
  never happens, i.e. that there is a sequence `a` with the initial values whose recursion uses
  only indices in `1, …, n - 1` for every `n ≥ 5`. Such a sequence is then unique and is
  A240809 (`a 0` is irrelevant).
* Every term is then positive (`a(1..4) > 0`, and each later term is a sum of earlier terms), so
  the indices are automatically `< n`; the conditions `a (n-2) < n` and `a (n-4) < n` say that
  they are `≥ 1`.
-/

namespace OMA.S_oeis_a240809

/-- `a` is a never-dying solution of the recursion of A240809. -/
def IsInfiniteSolution (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ 4 → a n = n) ∧
  ∀ n, 5 ≤ n → a (n - 2) < n ∧ a (n - 4) < n ∧
    a n = a (n - a (n - 2)) + a (n - a (n - 4))

/-- The conjecture stated in the entry: the sequence is infinite, i.e. the recursion never
dies. -/
theorem main : ∃ a : ℕ → ℕ, IsInfiniteSolution a := by
  sorry

end OMA.S_oeis_a240809
