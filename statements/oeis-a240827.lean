import Mathlib

/-!
# OEIS A240827: `a(n) = a(n - a(n-3)) + a(n - a(n-6))`

Source: https://oeis.org/A240827
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = n` for `1 ≤ n ≤ 6`; thereafter `a(n) = a(n - a(n-3)) + a(n - a(n-6))` (offset 1:
`1, 2, 3, 4, 5, 6, 9, 9, 9, 7, 8, 9, 10, 11, 12, 15, …`). The entry states: conjectured to be
infinite.

Conventions:
* Like Hofstadter's Q-sequence, such a recursion could die: it stops being defined as soon as an
  index `n - a(n-3)` or `n - a(n-6)` falls outside `1, …, n - 1`. Being infinite means that this
  never happens, i.e. that there is a sequence `a` with the initial values whose recursion uses
  only indices in `1, …, n - 1` for every `n ≥ 7`. Such a sequence is then unique and is
  A240827 (`a 0` is irrelevant).
* Every term is then positive (`a(1..6) > 0`, and each later term is a sum of earlier terms), so
  the indices are automatically `< n`; the conditions `a (n-3) < n` and `a (n-6) < n` say that
  they are `≥ 1`.
-/

namespace OMA.S_oeis_a240827

/-- `a` is a never-dying solution of the recursion of A240827. -/
def IsInfiniteSolution (a : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ n → n ≤ 6 → a n = n) ∧
  ∀ n, 7 ≤ n → a (n - 3) < n ∧ a (n - 6) < n ∧
    a n = a (n - a (n - 3)) + a (n - a (n - 6))

/-- The conjecture stated in the entry: the sequence is infinite, i.e. the recursion never
dies. -/
theorem main : ∃ a : ℕ → ℕ, IsInfiniteSolution a := by
  sorry

end OMA.S_oeis_a240827
