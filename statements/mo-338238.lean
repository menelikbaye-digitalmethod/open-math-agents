import Mathlib

/-!
# The map f_r(x,y) = sqrt(r^2 - x^2 - y^2) / sqrt(x^2 + y^2) * (-y, x) on a punctured disk

Source: https://mathoverflow.net/questions/338238
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

On the punctured disk `D_r = {v : 0 < |v| < r}` the question defines
`f_r(x,y) = (sqrt(r^2-x^2-y^2) / sqrt(x^2+y^2)) * (-y, x)` and states that `f_r(v) · v = 0`,
`|v|^2 + |f_r(v)|^2 = r^2`, and (easy to see) `f_r(f_r(v)) = -v`.

What is formalized: these three stated facts, for every `r` and every `v = (x, y)` in the
punctured disk of radius `r` (`0 < x^2 + y^2 < r^2`), with `f_r` taken as a map `ℝ × ℝ → ℝ × ℝ` given by the displayed formula.
What is NOT formalized: the Jacobian determinant `-1` (area preservation), which is the actual
question's topic (a conceptual proof of it).
-/

namespace OMA.S_mo_338238

/-- The map `f_r` of the question, written on coordinates. -/
noncomputable def f (r : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) / Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * (-v.2),
   Real.sqrt (r ^ 2 - v.1 ^ 2 - v.2 ^ 2) / Real.sqrt (v.1 ^ 2 + v.2 ^ 2) * v.1)

theorem main : ∀ (r : ℝ) (v : ℝ × ℝ), 0 < v.1 ^ 2 + v.2 ^ 2 → v.1 ^ 2 + v.2 ^ 2 < r ^ 2 →
    ((f r v).1 * v.1 + (f r v).2 * v.2 = 0) ∧
    (v.1 ^ 2 + v.2 ^ 2 + ((f r v).1 ^ 2 + (f r v).2 ^ 2) = r ^ 2) ∧
    f r (f r v) = (-v.1, -v.2) := by
  sorry

end OMA.S_mo_338238
