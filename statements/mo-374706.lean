import Mathlib

/-!
The question asks about the automorphism groups of the complex numbers and of other fields, where
the axiom of choice gives many wild automorphisms of ℂ. This file states the continuous case: the
only continuous ring homomorphisms ℂ → ℂ are the identity and complex conjugation.

Source: https://mathoverflow.net/questions/374706
-/

namespace OMA.S_mo_374706

/-- A continuous ring homomorphism ℂ → ℂ is the identity or complex conjugation. -/
theorem main : ∀ f : ℂ →+* ℂ, Continuous f → f = RingHom.id ℂ ∨ f = starRingEnd ℂ := by
  sorry

end OMA.S_mo_374706
