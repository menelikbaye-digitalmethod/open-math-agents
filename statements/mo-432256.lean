import Mathlib

/-! # Restricting perverse intermediate extension to closed complement
https://mathoverflow.net/questions/432256

Use the nearby/vanishing cycle quiver description on the complex affine line
stratified by the origin and its complement. A local system shifted by one
has nearby cycles V with invertible monodromy T. Writing d = T - 1, the
quivers for the intermediate and direct images have canonical maps respectively
V → im d and d : V → V (variation is inclusion and identity respectively).
Restriction to the origin is the two-term complex of the canonical map in
degrees -1,0. An isomorphism of restrictions would in particular identify
their degree-zero cohomology, the following cokernels.
-/
namespace OMA.S_mo_432256

noncomputable def diff {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : V ≃ₗ[ℂ] V) := T.toLinearMap - LinearMap.id

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V ≃ₗ[ℂ] V), Nonempty (((LinearMap.range (diff T)) ⧸
    LinearMap.range (diff T).rangeRestrict) ≃ₗ[ℂ] (V ⧸ LinearMap.range (diff T))) := by sorry
end OMA.S_mo_432256
