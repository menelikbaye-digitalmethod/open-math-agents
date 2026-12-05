import Mathlib

/-!
# An explicit entire function with a two-cycle

The function 1−z+sin(2πz) is entire and exchanges 0 and 1, so 0 has minimal
period two. This verifies an example related to the question; the general
transcendental-entire theorem and transcendence of this example are not proved.

Source: https://mathoverflow.net/questions/141603
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_141603

noncomputable def F (z : ℂ) : ℂ := 1-z+Complex.sin (2*Real.pi*z)

theorem main : Differentiable ℂ F ∧ F 0 = 1 ∧ F 1 = 0 ∧ (0:ℂ) ≠ 1 := by sorry

end OMA.S_mo_141603