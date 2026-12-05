import Mathlib

/-!
# Exponentials of compact De Morgan cubical sets

Source: https://mathoverflow.net/questions/490927
Credit: @lozeio

The source asks in particular whether exponentiating two compact De Morgan cubical sets
again gives a compact object. Compact has the presheaf meaning of finitely presentable,
equivalently a finite colimit of representables. The internal hom is the presheaf exponential.

We use the finite dual description of the cube category. The dual of the free De Morgan
algebra on n generators is the n-th power of the four-point square, with order-reversing
involution (p,q) ↦ (¬q,¬p). Cube maps are monotone maps respecting this involution.
Equivalently, each output coordinate is specified by a monotone Boolean function of the
2m input bits. Such functions are exactly bounded distributive lattice terms in m
generators and their formal negations, by monotone disjunctive normal form.

Reference for the finite duality: S. Bova and L. Cabrer, Unification and Projectivity in
De Morgan and Kleene Algebras, https://arxiv.org/abs/1401.3576, Theorem 5 and Proposition 6.
-/

namespace OMA.S_mo_490927
open CategoryTheory

structure Cube where
  dim : ℕ

abbrev Vertices (a : Cube) := Fin a.dim → Bool × Bool

def reverse (a : Cube) (x : Vertices a) : Vertices a :=
  fun i => (!(x i).2, !(x i).1)

structure CubeMap (a b : Cube) where
  map : Vertices a →o Vertices b
  respects : ∀ x, map (reverse a x) = reverse b (map x)

instance : SmallCategory Cube where
  Hom a b := CubeMap a b
  id a := ⟨OrderHom.id, fun _ => rfl⟩
  comp f g := ⟨g.map.comp f.map,fun x => by
    change g.map (f.map _) = _
    rw [f.respects,g.respects]; rfl⟩
  id_comp := by rintro a b ⟨_,_⟩; rfl
  comp_id := by rintro a b ⟨_,_⟩; rfl
  assoc := by rintro a b c d ⟨_,_⟩ ⟨_,_⟩ ⟨_,_⟩; rfl

abbrev CubicalSet := Cubeᵒᵖ ⥤ Type

/-- The affirmative formulation of the compact-exponential question for De Morgan cubes. -/
theorem main : ∀ X Y : CubicalSet, IsFinitelyPresentable.{0} X →
    IsFinitelyPresentable.{0} Y → IsFinitelyPresentable.{0} ((ihom X).obj Y) := by
  sorry

end OMA.S_mo_490927
