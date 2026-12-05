import Mathlib

/-! # Automorphisms of rationally connected varieties
Source: https://mathoverflow.net/questions/284862

A sufficient condition is a transitive subgroup of base-field automorphisms
on the geometric points, with at least two geometric points. This works for
all schemes over the field, hence in particular for the smooth rationally
connected varieties in the question.
-/
namespace OMA.S_mo_284862
open CategoryTheory AlgebraicGeometry

noncomputable abbrev base (k : Type) [Field k] :=
  Scheme.Spec.obj (Opposite.op (CommRingCat.of k))

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (base k)) (G : Subgroup (Aut X))
    [Nontrivial (Over.mk (𝟙 (base k)) ⟶ X)],
    (∀ p q : Over.mk (𝟙 (base k)) ⟶ X, ∃ g : G, p ≫ g.val.hom = q) →
    {p : Over.mk (𝟙 (base k)) ⟶ X | ∀ a : Aut X, p ≫ a.hom = p} = ∅ := by sorry
end OMA.S_mo_284862
