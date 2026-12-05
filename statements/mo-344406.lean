import Mathlib
/-! # Is the Lie algebra of a flat group scheme still flat?
https://mathoverflow.net/questions/344406

Use the cotangent-module description: for the identity section `e` of a group
scheme over `Spec R`, take `C` to be the module on `Spec R` corresponding to
`e^* Ω¹_{G/R}`. The relative tangent module at the identity (underlying Lie
module) is its `R`-dual. We state the stronger conclusion for any candidate
cotangent module, without needing smoothness, finiteness or even flatness of G.
-/
namespace OMA.S_mo_344406

def LieAtIdentity (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C] := Module.Dual R C

theorem main : ∀ (R C : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [AddCommGroup C] [Module R C], Module.Flat R (Module.Dual R C) := by sorry
end OMA.S_mo_344406
