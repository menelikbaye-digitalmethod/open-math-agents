import Mathlib

/-!
Source: https://mathoverflow.net/questions/150330
Formalization: AI-generated with Codex, submitted by @Genbox.

The rational function (t²+1)/(2t²+3) takes values strictly between zero
and one for every rational t, and therefore has no integral value. This
provides an explicit negative instance of the one-variable decision problem;
it does not give an algorithm for arbitrary rational functions.
-/
namespace OMA.S_mo_150330

theorem main : ∀ (t : ℚ),
    0 < (t^2+1)/(2*t^2+3) ∧ (t^2+1)/(2*t^2+3) < 1 ∧
    ∀ z : ℤ, (t^2+1)/(2*t^2+3) ≠ z := by
  sorry

end OMA.S_mo_150330
