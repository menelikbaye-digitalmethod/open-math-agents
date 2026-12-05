import Mathlib

/-!
# Liouville's theorem for entire functions

The question starts from Liouville's theorem (a bounded harmonic function on `ℝⁿ` is constant) and asks
what polynomial growth allows. Formalized here: Liouville's theorem for complex functions: a bounded
entire function is constant.

Source: https://mathoverflow.net/questions/485603
-/

namespace OMA.S_mo_485603

theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ C, ∀ z, ‖f z‖ ≤ C) → ∀ z w, f z = f w := by
  sorry

end OMA.S_mo_485603
