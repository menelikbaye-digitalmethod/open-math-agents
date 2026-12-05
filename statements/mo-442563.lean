import Mathlib

/-! # Explicit correspondence between quasi-coherent sheaves on [U/G] and representations
Source: https://mathoverflow.net/questions/442563
-/

namespace OMA.S_mo_442563

/-- In the affine Čech presentation of `[Spec A/G]`, the component of the
arrow scheme indexed by `g` has source ring map `id` and target ring map
`ρ g` (using the inverse pullback convention for the action on functions).
On that component an isomorphism between the two pullbacks is an additive
isomorphism with the indicated twisted scalar law. The composition equation
is descent on the components of the scheme of composable arrows. -/
def Descent {k A G M : Type} [Field k] [CommRing A] [Algebra k A]
    [Group G] [AddCommGroup M] [Module A M] (ρ : G →* (A ≃ₐ[k] A)) :=
  { d : G → (M ≃+ M) //
      (∀ g a m, d g (a • m) = ρ g a • d g m) ∧
      (∀ g h m, d (g * h) m = d g (d h m)) }

/-- The proposed correspondence, over the underlying module on the atlas.
Even existence in both directions is necessary for that correspondence.
A monoid homomorphism out of a group into the endomorphism monoid
(with multiplication given by composition) lands in the automorphisms. -/
theorem main : ∀ (k A G M : Type) [Field k] [CommRing A] [Algebra k A]
    [Group G] [Fintype G] [AddCommGroup M] [Module A M]
    (ρ : G →* (A ≃ₐ[k] A)),
    Nonempty (Descent (M := M) ρ) ↔ Nonempty (G →* Module.End A M) := by
  sorry

end OMA.S_mo_442563
