import Mathlib
/-!
# How does "chain complex functor" from Top take mapping cones to mapping cones?
Source: https://mathoverflow.net/questions/315070

A counterexample for ordinary integral singular chains: the identity of a point.
Its topological mapping cone is the closed interval (the point is attached at 0,
and the top of the cylinder is already a singleton). We compare degree-zero
homology, which suffices to rule out even a quasi-isomorphism.

We give the degree 0 and 1 singular chains explicitly: free abelian groups on
points and continuous paths. The differential is endpoint minus startpoint.
For the algebraic cone of the identity, the degree 1 differential is
(b,a) ↦ ∂b + a, with degree 0 group C₀. No higher differentials affect H₀.
-/
namespace OMA.S_mo_315070
noncomputable section
abbrev C₀ (X : Type) := X →₀ ℤ
abbrev C₁ (X : Type) [TopologicalSpace X] := C(unitInterval, X) →₀ ℤ

def boundary (X : Type) [TopologicalSpace X] : C₁ X →+ C₀ X :=
  Finsupp.liftAddHom (fun p => Finsupp.singleAddHom (p 1) - Finsupp.singleAddHom (p 0))

abbrev singularH₀ (X : Type) [TopologicalSpace X] := C₀ X ⧸ (boundary X).range

def identityConeBoundary (X : Type) [TopologicalSpace X] : (C₁ X × C₀ X) →+ C₀ X :=
  (boundary X).comp (AddMonoidHom.fst _ _) + AddMonoidHom.snd _ _

abbrev identityConeH₀ (X : Type) [TopologicalSpace X] :=
  C₀ X ⧸ (identityConeBoundary X).range

/-- H₀ of the geometric cone of id(point) differs from H₀ of its algebraic cone. -/
theorem main : ¬ Nonempty (singularH₀ unitInterval ≃+ identityConeH₀ PUnit) := by
  sorry
end
end OMA.S_mo_315070
