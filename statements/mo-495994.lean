import Mathlib
/-! # What is the correct definition of a local deformation?
https://mathoverflow.net/questions/495994

For a quasi-compact total scheme, the desired specialization property is equivalent to the morphism sending closed points to the closed point. This asks about singleton images only, not arbitrary closed images. -/
namespace OMA.S_mo_495994
open AlgebraicGeometry CategoryTheory Topology
 theorem main : ∀ (R : CommRingCat) [IsLocalRing R] (X : Scheme) [CompactSpace X] (f : X ⟶ Spec R) [Flat f], Function.Surjective f →
 ((∀ x : X, ∃ y : X, x ⤳ y ∧ f y = IsLocalRing.closedPoint R) ↔ (∀ z : X, IsClosed ({z} : Set X) → f z = IsLocalRing.closedPoint R)) := by sorry
end OMA.S_mo_495994
