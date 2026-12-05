import Mathlib

/-!
# No λ-decay for a linear phase

In dimension one with φ(y)=y, the oscillatory integral in the question is a
translate in x of the λ=0 integral. Its L¹ norm is therefore independent of
λ. This is the linear-phase special case and does not estimate the norm for
nonlinear phases.

Source: https://mathoverflow.net/questions/334521
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_334521

noncomputable def osc (f : ℝ → ℂ) (l x : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp (Complex.I * ((y*x+l*y : ℝ) : ℂ)) * f y

theorem main : ∀ (f : ℝ → ℂ) (l : ℝ),
  (∫ x : ℝ, ‖osc f l x‖) = ∫ x : ℝ, ‖osc f 0 x‖ := by sorry

end OMA.S_mo_334521