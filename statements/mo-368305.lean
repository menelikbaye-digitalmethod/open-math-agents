import Mathlib

/-! # A morphism of algebraic stacks is quasi-compact iff its map on points is quasi-compact?
https://mathoverflow.net/questions/368305

We test the proposed assertion on the atlas p : S → BΓ for a discrete constant
group Γ over the spectrum S of a field. In the étale groupoid presentation
Γ × S ⇉ S both structure maps are the projection (the action on S is trivial).
Stack points are therefore the orbit space of S. Pulling p back along p gives
the arrow scheme, the disjoint union of Γ copies of S. Quasi-compactness of p
requires this scheme to be quasi-compact, since S is quasi-compact.
-/
namespace OMA.S_mo_368305
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable abbrev pt (k : Type) [Field k] := Spec (CommRingCat.of k)

/-- Arrow scheme of the trivial action groupoid presenting the classifying stack. -/
noncomputable abbrev arrows (k Γ : Type) [Field k] [Group Γ] : Scheme :=
  ∐ (fun _ : Γ => pt k)

/-- Relation on atlas points induced by the two maps of the arrow scheme. -/
def orbitRel (k Γ : Type) [Field k] [Group Γ] (x y : pt k) : Prop :=
  ∃ _ : Γ, x = y

/-- Necessary instance of the proposed reverse implication, tested by the atlas itself. -/
theorem main : ∀ (k Γ : Type) [Field k] [Group Γ],
    (∀ U : Set (Quot (orbitRel k Γ)), IsOpen U → IsCompact U →
      IsCompact ((Quot.mk (orbitRel k Γ)) ⁻¹' U)) →
    CompactSpace (arrows k Γ) := by sorry
end OMA.S_mo_368305
