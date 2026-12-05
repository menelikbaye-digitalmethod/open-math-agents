import Mathlib

/-! # When is the character group scheme of a group scheme representable? (Affine Case)
https://mathoverflow.net/questions/262835

A sufficient condition is that the group scheme be constant with finite abelian
fiber `C`. After base change to any test scheme `T` it is the disjoint union
of copies of `T` indexed by `C`: thus its characters are families of units
of `B = Γ(T,𝒪)` respecting multiplication. We express affine representability
in coordinates (maps to Spec of the group algebra), with naturality in `B`.
-/
namespace OMA.S_mo_262835
universe u
theorem main : ∀ (R C : Type u), [CommRing R] → [CommGroup C] → [Finite C] →
    ∃ e : ∀ (B : Type u) [CommRing B] [Algebra R B],
      (C →* Bˣ) ≃ (MonoidAlgebra R C →ₐ[R] B),
    ∀ (B D : Type u) [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
      (f : B →ₐ[R] D) (χ : C →* Bˣ),
      e D ((Units.map f.toMonoidHom).comp χ) = f.comp (e B χ) := by sorry
end OMA.S_mo_262835
