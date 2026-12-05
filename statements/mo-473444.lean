import Mathlib

/-!
The question asks about entire functions in Bergman spaces. This file states the classical rigidity
theorem for entire functions such questions start from, Liouville's theorem: a bounded entire function
is constant.

Source: https://mathoverflow.net/questions/473444
-/

namespace OMA.S_mo_473444

/-- Liouville's theorem. -/
theorem main : ∀ f : ℂ → ℂ, Differentiable ℂ f → Bornology.IsBounded (Set.range f) →
    ∀ z w : ℂ, f z = f w := by
  sorry

end OMA.S_mo_473444
