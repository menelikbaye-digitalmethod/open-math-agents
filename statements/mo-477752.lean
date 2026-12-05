import Mathlib

/-!
# Is the category of locally compact Abelian groups regular?

Source: https://mathoverflow.net/questions/477752

MathOverflow 477752 asks whether the category `LCAb` of locally compact (Hausdorff) topological
abelian groups and continuous group homomorphisms is a regular category.

Conventions:
* Objects of `LCAb.{u}` are abelian groups in `Type u` equipped with a Hausdorff (`T2Space`),
  locally compact (`LocallyCompactSpace`) topological group structure (`IsTopologicalAddGroup`).
* Morphisms in `LCAb.{u}` are continuous additive group homomorphisms (`ContinuousAddMonoidHom`).
* Regularity is Mathlib's `CategoryTheory.Regular` (`HasFiniteLimits`, existence of coequalizers
  of kernel pairs, and pullback stability of regular epimorphisms).
-/

namespace OMA.S_mo_477752

open CategoryTheory

universe u

/-- An object of `LCAb`: a locally compact Hausdorff topological abelian group. -/
structure LCAb : Type (u + 1) where
  /-- The underlying type of the topological abelian group. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  [t2Space : T2Space carrier]
  [locallyCompactSpace : LocallyCompactSpace carrier]

instance : CoeSort LCAb.{u} (Type u) := ⟨LCAb.carrier⟩

instance (A : LCAb.{u}) : AddCommGroup A := A.addCommGroup
instance (A : LCAb.{u}) : TopologicalSpace A := A.topologicalSpace
instance (A : LCAb.{u}) : IsTopologicalAddGroup A := A.isTopologicalAddGroup
instance (A : LCAb.{u}) : T2Space A := A.t2Space
instance (A : LCAb.{u}) : LocallyCompactSpace A := A.locallyCompactSpace

/-- The category structure on `LCAb`, whose morphisms are continuous group homomorphisms. -/
instance : Category.{u} LCAb.{u} where
  Hom A B := ContinuousAddMonoidHom A B
  id A := ContinuousAddMonoidHom.id A
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The category `LCAb` of locally compact Hausdorff topological abelian groups is a regular
category. -/
theorem main : CategoryTheory.Regular LCAb.{u} := by
  sorry

end OMA.S_mo_477752
