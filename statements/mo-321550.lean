import Mathlib

/-!
The question asks when an entire function is bounded on a ray. This file states the limiting case
of boundedness everywhere, Liouville's theorem: an entire function f : ℂ → ℂ with |f| bounded on
all of ℂ is constant.

Source: https://mathoverflow.net/questions/321550
-/

namespace OMA.S_mo_321550

/-- Liouville's theorem: a bounded entire function is constant. -/
theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ C : ℝ, ∀ z, ‖f z‖ ≤ C) → ∀ z w, f z = f w := by
  sorry

end OMA.S_mo_321550
