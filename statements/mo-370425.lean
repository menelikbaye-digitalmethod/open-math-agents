import Mathlib

/-! # Wightman reconstruction theorem-details of the proof
Source: https://mathoverflow.net/questions/370425 -/

namespace OMA.S_mo_370425

/-- The algebraic Borchers test-function algebra is modeled by a complex algebra
with the involution given by conjugation and reversal. In this algebra the
Wightman pairing is the functional evaluated on `star f * g`. Hermiticity
of the functional suffices, as does positivity alone. -/
theorem main : ∀ (A : Type) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (W : A →ₗ[ℂ] ℂ),
    ((∀ a : A, W (star a) = star (W a)) ∨
      (∀ a : A, 0 ≤ (W (star a * a)).re ∧ (W (star a * a)).im = 0)) →
    ∀ f g : A, W (star f * g) = star (W (star g * f)) := by
  sorry

end OMA.S_mo_370425
