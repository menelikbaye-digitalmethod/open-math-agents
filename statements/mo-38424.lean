import Mathlib
/-! # What are the logical morphisms from a topos E to Set?
https://mathoverflow.net/questions/38424

A counterexample to completeness and cocompleteness: the topos Type × Type.
We use natural transformations as arrows. The power-object comparison is defined
by the image of the membership span. Binary-sum and terminal-object preservation
are included explicitly among the (redundant) requirements for a logical functor.
-/
namespace OMA.S_mo_38424
open CategoryTheory Limits
abbrev E := Type × Type
abbrev powers (X : E) : E := (Set X.1, Set X.2)
abbrev mems (A : Type) := {p : Set A × A // p.2 ∈ p.1}
abbrev rel (X : E) : E := (mems X.1, mems X.2)
def left (X : E) : rel X ⟶ powers X := (TypeCat.ofHom (fun p => p.val.1), TypeCat.ofHom (fun p => p.val.1))
def right (X : E) : rel X ⟶ X := (TypeCat.ofHom (fun p => p.val.2), TypeCat.ofHom (fun p => p.val.2))
def powerMap (F : E ⥤ Type) (X : E) (s : F.obj (powers X)) : Set (F.obj X) := fun x => ∃ r : F.obj (rel X), F.map (left X) r = s ∧ F.map (right X) r = x
abbrev plus (X Y : E) : E := (Sum X.1 Y.1, Sum X.2 Y.2)
def inl (X Y : E) : X ⟶ plus X Y := (TypeCat.ofHom Sum.inl, TypeCat.ofHom Sum.inl)
def inr (X Y : E) : Y ⟶ plus X Y := (TypeCat.ofHom Sum.inr, TypeCat.ofHom Sum.inr)
def Logical (F : E ⥤ Type) : Prop := PreservesFiniteLimits F ∧ (∀ X, Function.Bijective (powerMap F X)) ∧ (∀ X Y, Function.Bijective (Sum.elim (F.map (inl X Y)) (F.map (inr X Y)))) ∧ Nonempty (F.obj (Unit,Unit)) ∧ Subsingleton (F.obj (Unit,Unit))
abbrev Models := ObjectProperty.FullSubcategory Logical
theorem main : (¬ HasBinaryProducts Models) ∧ (¬ HasBinaryCoproducts Models) := by sorry
end OMA.S_mo_38424
