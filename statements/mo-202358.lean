import Mathlib

/-! # Finiteness of the connected components of a stack

Source: https://mathoverflow.net/questions/202358

There is no general finiteness for arbitrary test schemes, even for the
zero-dimensional finite scheme Spec(k × k) over Spec(k). Take the test
scheme to be the countable disjoint union of copies of Spec(k). A scheme
represents a stack with discrete point groupoids: isomorphism classes of
points are exactly the morphisms of schemes over the base, expressed here
as a hom type in the slice category.
-/
namespace OMA.S_mo_202358
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev base (k : Type) [Field k] : Scheme := Spec (CommRingCat.of k)
noncomputable abbrev two (k : Type) [Field k] : Over (base k) :=
  Over.mk (Spec.map (CommRingCat.ofHom ((RingHom.id k).prod (RingHom.id k))))
noncomputable abbrev test (k : Type) [Field k] : Over (base k) :=
  Over.mk (Limits.Sigma.desc (fun _ : ℕ => 𝟙 (base k)))

theorem main : ∀ (k : Type) [Field k], IsFinite (two k).hom ∧ Infinite (test k ⟶ two k) := by sorry
end OMA.S_mo_202358
