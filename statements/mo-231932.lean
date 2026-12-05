import Mathlib

/-!
For the coordinatewise threshold factor, each uniform coordinate can be
encoded as its Bernoulli bit and a residual in [0,1), with an explicit
inverse. This establishes the pointwise bijection underlying that special
case of the question; independence and measure preservation are not asserted.

Source: https://mathoverflow.net/questions/231932
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_231932

noncomputable def enc (p x : ℝ) : Bool × ℝ :=
  if x < p then (true,x/p) else (false,(x-p)/(1-p))
noncomputable def dec (p : ℝ) (b : Bool) (u : ℝ) : ℝ :=
  if b then p*u else p+(1-p)*u

theorem main : ∀ (p : ℝ), 0 < p → p < 1 →
    (∀ x : ℝ, 0 ≤ x → x < 1 →
      0 ≤ (enc p x).2 ∧ (enc p x).2 < 1 ∧ dec p (enc p x).1 (enc p x).2 = x) ∧
    (∀ (b : Bool) (u : ℝ), 0 ≤ u → u < 1 →
      0 ≤ dec p b u ∧ dec p b u < 1 ∧ enc p (dec p b u) = (b,u)) := by sorry

end OMA.S_mo_231932