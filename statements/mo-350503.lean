import Mathlib

/-! # Does Farjoun's "fiberwise localization" have a universal property?
https://mathoverflow.net/questions/350503

The claim with a total-space local equivalence is false for the accessible
reflection onto 0-truncated spaces. The counterexample uses only 1-types,
represented by groupoids. A homotopy fiber has objects `(x, p : b ⟶ F.obj x)`;
its morphisms are the arrows `f` satisfying `p ≫ F.map f = q`. Such a groupoid
represents a 0-truncated space exactly when its hom sets are subsingletons.
A 0-local equivalence is detected by precomposition on maps into all sets
(the functions constant along arrows, representing a discrete mapping space).
-/
namespace OMA.S_mo_350503
open CategoryTheory

def HasSetFibers {X B : Type} [Groupoid.{0} X] [Groupoid.{0} B] (F : X ⥤ B) : Prop :=
  ∀ (b : B) (x y : X) (p : b ⟶ F.obj x) (q : b ⟶ F.obj y),
    Subsingleton {f : x ⟶ y // p ≫ F.map f = q}

def MapsToSet (X : Type) [Groupoid.{0} X] (A : Type) :=
  {g : X → A // ∀ ⦃x y : X⦄, (x ⟶ y) → g x = g y}

def IsZeroEquiv {X Y : Type} [Groupoid.{0} X] [Groupoid.{0} Y] (F : X ⥤ Y) : Prop :=
  ∀ A : Type, Function.Bijective (fun g : MapsToSet Y A =>
    (⟨g.val ∘ F.obj, by
      intro x y f
      exact g.property (F.map f)⟩ : MapsToSet X A))

theorem main :
    ∀ (E B X Y : Type) [Groupoid.{0} E] [Groupoid.{0} B] [Groupoid.{0} X] [Groupoid.{0} Y]
      (u : E ⥤ X) (v : E ⥤ Y) (p : X ⥤ B) (q : Y ⥤ B),
      Nonempty (u ⋙ p ≅ v ⋙ q) → HasSetFibers p → HasSetFibers q →
      IsZeroEquiv u → IsZeroEquiv v →
      ∃ e : X ≌ Y, Nonempty (e.functor ⋙ q ≅ p) := by sorry
end OMA.S_mo_350503
