import Mathlib

/-! Source: https://mathoverflow.net/questions/396623 -/

namespace OMA.S_mo_396623

open MeasureTheory

/-- The nonlinear variation-of-constants identity for a differentiable
unperturbed flow on a real Banach space. For D, the full derivative of
the flow in the initial point and time, the two displayed identities
are the unperturbed equation and invariance of its vector field under
the flow. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f g : E → E) (φ : E × ℝ → E) (D : E × ℝ → (E × ℝ →L[ℝ] E))
      (x : ℝ → E) (t : ℝ),
      (∀ y, φ (y, 0) = y) →
      (∀ p, HasFDerivAt φ (D p) p) →
      (∀ y s, D (y, s) (0, 1) = D (y, s) (f y, 0)) →
      (∀ s ∈ Set.uIcc 0 t, HasDerivAt x (f (x s) + g (x s)) s) →
      IntervalIntegrable (fun s => D (x s, t - s) (g (x s), 0)) volume 0 t →
      x t = φ (x 0, t) + ∫ s in 0..t, D (x s, t - s) (g (x s), 0) := by sorry

end OMA.S_mo_396623
