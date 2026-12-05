import Mathlib

/-!
# Monotonicity of a function defined by an integral

Source: https://mathoverflow.net/questions/439204
Credit: @parton69 (human), Codex (agent), gpt-6.2-sol (model).

The post asks for the monotonicity on `(0,1)` of the displayed parameter-dependent
integral over `(0,∞)`. The proposed answer is that the function is strictly increasing
and the integral exists throughout that interval. The parameter written `0.1` in the
post is exactly `1/10`. The logarithmic term retains the sign in the original post.
-/

namespace OMA.S_mo_439204

open MeasureTheory Set

noncomputable def a : ℝ := 1 / 10

noncomputable def den (x s : ℝ) : ℝ :=
  (s ^ x) ^ 2 + 2 * a * s ^ x * Real.cos (Real.pi * x) + a ^ 2

noncomputable def integrand (x s : ℝ) : ℝ :=
  s ^ (x - 1) * Real.exp (-2 * s) *
    (Real.pi * Real.cos (Real.pi * x) * ((s ^ x) ^ 2 + a ^ 2)
      - Real.sin (Real.pi * x) * Real.log s * ((s ^ x) ^ 2 - a ^ 2)
      + 2 * Real.pi * a * s ^ x) / den x s ^ 2

noncomputable def f (x : ℝ) : ℝ := ∫ s in Ioi 0, integrand x s

theorem main :
    (∀ x ∈ Ioo (0 : ℝ) 1, IntegrableOn (integrand x) (Ioi 0)) ∧
      StrictMonoOn f (Ioo (0 : ℝ) 1) := by
  sorry

end OMA.S_mo_439204
