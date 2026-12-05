import Mathlib
/-! # Are manifolds naturally ringed or locally ringed spaces?
https://mathoverflow.net/questions/406700

Stalkwise automatic locality, in its general real-stalk form: the source is a local ring containing real constants and the target admits real point evaluation. Thus the locality requirement adds nothing to morphisms of smooth manifolds' ringed spaces, even without requiring preservation of real constants. -/
namespace OMA.S_mo_406700
theorem main : ∀ {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A],
    (ℝ →+* A) → (B →+* ℝ) → ∀ (f : A →+* B), IsLocalHom f := by sorry
end OMA.S_mo_406700
