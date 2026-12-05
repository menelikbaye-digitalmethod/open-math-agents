import Mathlib

/-!
# A commuting integer sequence for `f(n) = (n^2 + n + 4)/2`

The question defines `f(n) = (n^2 + n + 4)/2` on positive integers and asks for integer
sequences `g` that are strictly increasing, satisfy `f (g n) = g (f n)`,
`f n + 1 < g n < f (f n) - 1` and `g n ≠ n`. It proposes the initial values
`g = 5, 9, 17, 29, 47, 73, 109, 155, ...`. Formalized here (only the finite data the
question lists, not an infinite sequence `g`): for the list `g(1..8) = 5, 9, 17, 29, 47, 73,
109, 155`, the strict increase, the bounds `f n + 1 < g n < f (f n) - 1`, `g n ≠ n` for
`n = 1..8`, and the commutation `f (g n) = g (f n)` for those `n` with `f n ≤ 8`
(that is `n = 1, 2, 3`, where `g (f n)` is determined by the listed values).

Source: https://mathoverflow.net/questions/449289

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_449289

/-- `f n = (n^2 + n + 4) / 2` (always an integer). -/
def f (n : ℕ) : ℕ := (n ^ 2 + n + 4) / 2

/-- The listed values `g 1, ..., g 8` (index 0 is a dummy). -/
def g : ℕ → ℕ := fun n => ([0, 5, 9, 17, 29, 47, 73, 109, 155] : List ℕ).getD n 0

theorem main : (∀ n, n ≥ 1 → n ≤ 7 → g n < g (n + 1)) ∧
    (∀ n, n ≥ 1 → n ≤ 8 → f n + 1 < g n ∧ g n + 1 < f (f n) ∧ g n ≠ n) ∧
    (∀ n, n ≥ 1 → f n ≤ 8 → f (g n) = g (f n)) := by
  sorry

end OMA.S_mo_449289
