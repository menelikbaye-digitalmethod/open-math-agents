import Mathlib

/-!
# Rational points on x^p + y^p = 1 in the open unit square, p = 1 and p = 2

Source: https://mathoverflow.net/questions/445506
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

For real `p > 0` let `C_p = {(x, y) ∈ (0,1)^2 : x^p + y^p = 1}`. The question defines
`Y = {p : C_p ∩ ℚ^2 is infinite}` and remarks "clearly {1, 2} ⊂ Z ⊂ Y". Only the part `{1, 2} ⊂ Y`
is formalized: for `p = 1` and `p = 2` the curve `C_p` has infinitely many rational points.
The topology questions about `X, Y, Z`, and density (`Z`), are not formalized.

Formalization notes:
* Rational points are `q : ℚ × ℚ` with both coordinates cast to `ℝ`; the power is the real power
  `Real.rpow` with the real exponent `p`.
* Controls: `p = 1`: `(1/3, 2/3)`; `p = 2`: `(3/5, 4/5)`.
-/

namespace OMA.S_mo_445506

theorem main : ∀ p : ℝ, (p = 1 ∨ p = 2) →
    Set.Infinite {q : ℚ × ℚ | 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2 ∧ q.2 < 1 ∧
      ((q.1 : ℝ) ^ p + (q.2 : ℝ) ^ p = 1)} := by sorry

end OMA.S_mo_445506
