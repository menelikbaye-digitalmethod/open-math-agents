import Mathlib
/-! # Explicit computation of inertia stacks
https://mathoverflow.net/questions/442452

Fiberwise fully faithful and essentially surjective description, natural under restriction.
-/
namespace OMA.S_mo_442452
open CategoryTheory
universe u v
structure Crossing (C : Type u) [Groupoid.{v} C] where
  x : C
  y : C
  a : x ≅ y
  b : x ≅ y
variable {C : Type u} [Groupoid.{v} C]
def loop (P : Crossing C) : P.x ≅ P.x := P.a ≪≫ P.b.symm
def normal (x : C) (u : x ≅ x) : Crossing C := ⟨x,x,u,Iso.refl x⟩
def Square (P Q : Crossing C) := {fg : (P.x ⟶ Q.x) × (P.y ⟶ Q.y) //
  P.a.hom ≫ fg.2 = fg.1 ≫ Q.a.hom ∧ P.b.hom ≫ fg.2 = fg.1 ≫ Q.b.hom}
def Inter (P Q : Crossing C) := {f : P.x ⟶ Q.x // (loop P).hom ≫ f = f ≫ (loop Q).hom}
def restrict {D : Type*} [Groupoid D] (F : C ⥤ D) (P : Crossing C) : Crossing D :=
  ⟨F.obj P.x,F.obj P.y,F.mapIso P.a,F.mapIso P.b⟩
theorem main :
    (∀ P Q : Crossing C, ∃ e : Square P Q ≃ Inter P Q, ∀ s, (e s).val = s.val.1) ∧
    (∀ (x : C) (u : x ≅ x), loop (normal x u) = u) ∧
    (∀ (D : Type u) [Groupoid.{v} D] (F : C ⥤ D) (P : Crossing C),
      loop (restrict F P) = F.mapIso (loop P)) := by sorry
end OMA.S_mo_442452
