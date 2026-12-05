import Mathlib

/-!
# A jump in the parameter-dependent integral

Source: https://mathoverflow.net/questions/257494
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

In the integral of the question, take the interval [0,1], h(v)=v
and y=1/4. The indicator makes the integral zero on the negative
side. On 0 ≤ x ≤ 3/4 it is the integral of a positive part,
giving a quadratic formula and a discontinuity at zero.
-/

namespace OMA.S_mo_257494

noncomputable def F (x : ℝ) : ℝ :=
  ∫ v in (0:ℝ)..1, if 0 ≤ v+x-v then max (v-1/4-x) 0 else 0

theorem main :
    (∀ x : ℝ, x < 0 → F x = 0) ∧
    (∀ x : ℝ, 0 ≤ x → x ≤ 3/4 → F x = (3/4-x)^2/2) ∧
    ¬ ContinuousAt F 0 := by
  sorry

end OMA.S_mo_257494