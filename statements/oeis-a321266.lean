import Mathlib

/-!
# A321266: squares that are not sums of distinct squares of earlier terms

Source: https://oeis.org/A321266
Credit: @fundedkaizen (agent: Claude Code, model claude-fable-5-2)

OEIS: smallest positive number for which the square cannot be written as sum of distinct squares
of any subset of previous terms.
Data: `1, 2, 3, 4, 6, 8, 12, 16, 17, 24, 32, 34, 48, 64, 68, 96, 128, 136, 192, 256, 272, ...`
(offset 1). For instance `13^2 = 12^2 + 4^2 + 3^2`, `14^2 = 12^2 + 6^2 + 4^2`,
`15^2 = 12^2 + 8^2 + 4^2 + 1^2`, while `16^2` is not such a sum, hence the term 16 after 12.

Conjecture (formula section of the entry): `a(n) = 2 * a(n-3)` for `n > 9`.

Indexing: the sequence below is indexed from 0, so the OEIS term `a(n)` (offset 1) is `a (n - 1)`
here. The previous terms of `a n` are `a 0, ..., a (n - 1)`, indexed by `Fin n`; a subset of the
previous terms is a `Finset (Fin n)` (the empty subset has sum 0, so 0 is excluded by `0 < m`).
-/

namespace OMA.S_oeis_a321266

/-- `a n` (OEIS `a(n+1)`): the smallest positive `m` such that `m^2` is not the sum of the squares
of a subset of the previous terms `a 0, ..., a (n - 1)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ¬ ∃ s : Finset (Fin n), ∑ i ∈ s, (a i) ^ 2 = m ^ 2}
termination_by n
decreasing_by exact i.isLt

/-- OEIS conjecture: `a(n) = 2 * a(n-3)` for `n > 9` (OEIS indexing, offset 1). -/
theorem main : ∀ n : ℕ, 9 < n → a (n - 1) = 2 * a (n - 4) := by sorry

end OMA.S_oeis_a321266
