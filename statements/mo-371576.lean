import Mathlib

/-!
# Filled natural transformations
Source: https://mathoverflow.net/questions/371576

A filled transformation means existence of diagonals in its naturality squares,
not a coherent choice. The theorem relates this to the usual lifting property,
gives the composition formula for arbitrary chosen diagonals, and characterizes
when identity transformations are filled. In particular these transformations
are closed under composition but do not in general form a wide subcategory of
the functor category. On functors inverting every arrow, every transformation
out of the functor has unique fillers (hence this applies to groupoid sources).
Uniqueness here concerns the specified naturality squares, not all squares
between the pair of arrows, which would be the stronger orthogonality property.
-/
namespace OMA.S_mo_371576
open CategoryTheory
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

def Fills {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (f : X ⟶ Y)
    (l : F.obj Y ⟶ G.obj X) : Prop :=
  F.map f ≫ l = α.app X ∧ l ≫ G.map f = α.app Y

def Filled {F G : C ⥤ D} (α : F ⟶ G) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃ l, Fills α f l

def UniquelyFilled {F G : C ⥤ D} (α : F ⟶ G) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), ∃! l, Fills α f l

theorem main : ∀ (F G H : C ⥤ D) (α : F ⟶ G) (β : G ⟶ H),
    ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), HasLiftingProperty (F.map f) (G.map f)) →
      Filled α) ∧
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (l : F.obj Y ⟶ G.obj X)
      (m : G.obj Y ⟶ H.obj X), Fills α f l → Fills β f m →
      Fills (α ≫ β) f (l ≫ G.map f ≫ m)) ∧
    (Filled α → Filled β → Filled (α ≫ β)) ∧
    (Filled (𝟙 F) ↔ ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f)) ∧
    ((∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f)) → UniquelyFilled α) := by sorry
end OMA.S_mo_371576
