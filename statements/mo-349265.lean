import Mathlib

/-!
# The 3 by 3 Pythagorean "magic square" from 15, 36, 39, 20, ...

The question describes the square obtained as the elementwise (outer) product of the
triples (3, 4, 5) and (5, 12, 13):
rows (15, 36, 39), (20, 48, 52), (25, 60, 65), and states that each row and each column
is a Pythagorean triple (positive integers `a, b, c` with `a^2 + b^2 = c^2`).
Formalized here: the entries of that square are exactly the products `u i * v j` with
`u = (3, 4, 5)`, `v = (5, 12, 13)`, all entries are positive, and every row and every
column `(a, b, c)` satisfies `a^2 + b^2 = c^2`. The question's main subject, the infinite
iterated removal process and stability of triples, is not formalized.

Source: https://mathoverflow.net/questions/349265

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_349265

theorem main : ∃ M : Fin 3 → Fin 3 → ℕ,
    (∀ i j, M i j = (![3, 4, 5] : Fin 3 → ℕ) i * (![5, 12, 13] : Fin 3 → ℕ) j) ∧
    (∀ i j, 0 < M i j) ∧
    (M 0 0 = 15 ∧ M 0 1 = 36 ∧ M 0 2 = 39 ∧ M 1 0 = 20 ∧ M 1 1 = 48 ∧ M 1 2 = 52 ∧
      M 2 0 = 25 ∧ M 2 1 = 60 ∧ M 2 2 = 65) ∧
    (∀ i, M i 0 ^ 2 + M i 1 ^ 2 = M i 2 ^ 2) ∧
    (∀ j, M 0 j ^ 2 + M 1 j ^ 2 = M 2 j ^ 2) := by
  sorry

end OMA.S_mo_349265
