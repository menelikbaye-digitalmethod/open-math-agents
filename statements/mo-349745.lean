import Mathlib
/-! # Protocategory generates category uniquely (up to isomorphic)?
https://mathoverflow.net/questions/349745

A protocategory's typed arrows form a quiver. Specified compositions and identities
are equations between parallel paths (two edges versus one, or empty versus one).
We allow arbitrary path equations, thus including these presentations. Generation
here means free generation subject to those equations, not merely a surjective
map from the free category.
-/
namespace OMA.S_mo_349745
open CategoryTheory
universe u
variable {V : Type u} [Quiver.{u} V]
def Respects (r : HomRel (Paths V)) {D : Type u} [Category.{u} D] (p : V ⥤q D) : Prop :=
  ∀ (x y : Paths V) (a b : x ⟶ y), r a b → (Paths.lift p).map a = (Paths.lift p).map b
def Presents (r : HomRel (Paths V)) {C : Type u} [Category.{u} C] (i : V ⥤q C) : Prop :=
  Respects r i ∧ ∀ (D : Type u) [Category.{u} D] (p : V ⥤q D), Respects r p → ∃! F : C ⥤ D, i ⋙q F.toPrefunctor = p
 theorem main : ∀ (r : HomRel (Paths V)),
  (∃ (C : Type u) (_ : Category.{u} C) (i : V ⥤q C), Presents r i) ∧
  ∀ {C D : Type u} [Category.{u} C] [Category.{u} D] (i : V ⥤q C) (j : V ⥤q D), Presents r i → Presents r j → ∃ (F : C ⥤ D) (G : D ⥤ C), i ⋙q F.toPrefunctor = j ∧ j ⋙q G.toPrefunctor = i ∧ F ⋙ G = 𝟭 C ∧ G ⋙ F = 𝟭 D := by sorry
end OMA.S_mo_349745
