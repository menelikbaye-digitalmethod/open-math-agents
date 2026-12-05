import Mathlib

/-!
# Baby abc for n-th roots: the explicit example 23^5 versus 109 * 9^5

The question describes a pseudo-abc triple from a close rational approximation `r/s` of
`(t/u)^(1/n)`: with `a = |u r^n - t s^n|` and `q = log c / log (a r s t u)`, where `c` is the
larger of `u r^n` and `t s^n`. Its example is the fifth root of 109, approximated by `23/9`.

This file formalizes only that explicit example (`n = 5`, `t = 109`, `u = 1`, `r = 23`, `s = 9`):
the identity `2 + 109 * 9^5 = 23^5`, i.e. `a = 2`, and the quoted value `q = 1.4628...`
(proved as the interval `1.4628 < q < 1.4629`). It is not an answer to the general question
about `q` in terms of `n`.

Source: https://mathoverflow.net/questions/414796
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* Here `c = 23^5` (the larger of `1 * 23^5` and `109 * 9^5`) and `a r s t u = 2 * 23 * 9 * 109 * 1`
  `= 45126`, the number quoted in the question.
* Controls: `23^5 = 6436343`, `109 * 9^5 = 6436341`.
-/

namespace OMA.S_mo_414796

/-- The explicit example: `u r^n - t s^n = 2` and `q = log c / log (a r s t u)` lies strictly
between `1.4628` and `1.4629` (the question quotes `1.4628`). -/
theorem main :
    (1 * 23 ^ 5 - 109 * 9 ^ 5 : ℤ) = 2 ∧
    (1.4628 : ℝ) < Real.log ((23 : ℝ) ^ 5) / Real.log (2 * 23 * 9 * 109 * 1) ∧
    Real.log ((23 : ℝ) ^ 5) / Real.log (2 * 23 * 9 * 109 * 1) < 1.4629 := by
  sorry

end OMA.S_mo_414796
