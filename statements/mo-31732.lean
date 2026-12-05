import Mathlib

/-! # Folk Functorial Figuring
https://mathoverflow.net/questions/31732 -/

open CategoryTheory
namespace OMA.S_mo_31732

universe u v
variable {M : Type u} {H : Type v} [TopologicalSpace M] [TopologicalSpace H]
abbrev Chart := OpenPartialHomeomorph M H
abbrev Obj (A : Set (Chart (M := M) (H := H))) := Σ e : A, e.val.source

def point {A : Set (Chart (M := M) (H := H))} (x : Obj A) : M := x.2.val

instance (A : Set (Chart (M := M) (H := H))) : Category (Obj A) where
  Hom x y := PLift (point x = point y)
  id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

instance (A : Set (Chart (M := M) (H := H))) (x y : Obj A) : Subsingleton (x ⟶ y) :=
  inferInstanceAs (Subsingleton (PLift (point x = point y)))

def projection (A : Set (Chart (M := M) (H := H))) : Obj A ⥤ Discrete M where
  obj x := ⟨point x⟩
  map f := Discrete.eqToHom f.down

def enlarge {A B : Set (Chart (M := M) (H := H))} (h : A ⊆ B) : Obj A ⥤ Obj B where
  obj x := ⟨⟨x.1.val, h x.1.property⟩, x.2⟩
  map f := ⟨f.down⟩

/-- For the ordinary category of pointed charts and pointed changes of coordinates,
the category is equivalent to the discrete category of underlying points. This is
unchanged by enlarging the covering atlas, in particular to a maximal atlas. With
the disjoint union topology on pointed charts their orbit space instead recovers
the original topology. -/
theorem main : ∀ (A B : Set (Chart (M := M) (H := H))) (h : A ⊆ B),
    (∀ p : M, ∃ e ∈ A, p ∈ e.source) →
    (projection A).IsEquivalence ∧ (enlarge h).IsEquivalence ∧
    Topology.IsQuotientMap (point (A := A)) := by
  sorry

end OMA.S_mo_31732
