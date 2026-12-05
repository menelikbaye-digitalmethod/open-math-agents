import Mathlib

/-!
# A185145: smallest average `s` of a twin prime pair such that `n*s` is also such an average

Source: https://oeis.org/A185145
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A185145(n) (offset 1) is the smallest average of twin prime pairs `s` such that `n*s` is also
an average of twin prime pairs: 4, 6, 4, 18, 6, 12, 6, 30, 12, 6, 18, 6, 150, ... For instance
`a(13) = 150`: 149 and 151 are prime, and `13*150 = 1950` with 1949 and 1951 prime.

Conjecture (OEIS comment, first part): probably for all `n` there is at least one such average
`s`, that is, `a(n)` exists for every `n >= 1` (verified there for `n` up to `10^7`).

Formalization notes:
* `s` is the average of a twin prime pair when `s - 1` and `s + 1` are both prime (then
  `s >= 4`, so the subtraction in the natural numbers is exact; likewise for `n*s`).
* The second half of the comment (for every average `s` some multiple `n*s` is again an
  average) and the remark relating this to the twin prime conjecture are not stated here.
-/

namespace OMA.S_oeis_a185145

/-- For every `n ≥ 1` there is a twin prime average `s` such that `n s` is a twin prime average. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ s : ℕ,
      (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  sorry

end OMA.S_oeis_a185145
