import Mathlib
/-! # Pullback of harmonic forms
https://mathoverflow.net/questions/98690

Partial characterization for entire holomorphic maps of the flat Kähler line in top degree. A real two-form is encoded by its coefficient of dx ∧ dy. Hodge harmonic here means closed and coclosed; closedness is automatic and the Hodge star is the coefficient, so coclosedness is vanishing of its differential.
-/
namespace OMA.S_mo_98690
def HarmonicArea (a : ℂ → ℝ) : Prop := ∀ z, HasFDerivAt a (0 : ℂ →L[ℝ] ℝ) z
noncomputable def pullArea (f : ℂ → ℂ) (a : ℂ → ℝ) (z : ℂ) : ℝ := a (f z) * ‖deriv f z‖ ^ 2
theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → ((∀ a, HarmonicArea a → HarmonicArea (pullArea f a)) ↔ ∃ b c : ℂ, ∀ z, f z = b * z + c) := by sorry
end OMA.S_mo_98690
