import Mathlib

open CategoryTheory
open scoped unitInterval

namespace OMA.S_mo_504139

universe u v

/-- The homotopy lifting property for arbitrary parameter spaces. -/
def IsFibration {X Y : TopCat.{v}} (p : X ⟶ Y) : Prop :=
  ∀ (Z : TopCat.{v}) (l : Z ⟶ X) (H : C(I × Z, Y)),
    (∀ z, p (l z) = H (0, z)) →
    ∃ L : C(I × Z, X), (∀ z, L (0, z) = l z) ∧
      ∀ t z, p (L (t, z)) = H (t, z)

def IsHomotopyEquivalence {X Y : TopCat.{v}} (p : X ⟶ Y) : Prop :=
  ∃ q : Y ⟶ X,
    (p ≫ q).hom.Homotopic (TopCat.Hom.hom (𝟙 X)) ∧
    (q ≫ p).hom.Homotopic (TopCat.Hom.hom (𝟙 Y))

/-- The homotopy at each object commutes with every diagram map at every time. -/
structure DiagramHomotopy {J : Type u} [SmallCategory J] {F G : J ⥤ TopCat.{v}}
    (α β : F ⟶ G) where
  app (j : J) : (α.app j).hom.Homotopy (β.app j).hom
  naturality {i j : J} (f : i ⟶ j) (t : I) (x : F.obj i) :
    G.map f (app i (t, x)) = app j (t, F.map f x)

def LiftsUpToHomotopy {J : Type u} [SmallCategory J] (F : J ⥤ TopCat.{v}) : Prop :=
  ∀ (X Y : J ⥤ TopCat.{v}) (θ : X ⟶ Y) (φ : F ⟶ Y),
    (∀ j, IsHomotopyEquivalence (θ.app j)) →
    ∃ ξ : F ⟶ X, Nonempty (DiagramHomotopy (ξ ≫ θ) φ)

def ProjectivelyCofibrant {J : Type u} [SmallCategory J] (F : J ⥤ TopCat.{v}) : Prop :=
  ∀ (X Y : J ⥤ TopCat.{v}) (θ : X ⟶ Y) (φ : F ⟶ Y),
    (∀ j, IsHomotopyEquivalence (θ.app j)) →
    (∀ j, IsFibration (θ.app j)) →
    ∃ ξ : F ⟶ X, ξ ≫ θ = φ

theorem main :
    ∀ (J : Type) [SmallCategory J] (F : J ⥤ TopCat.{0}),
      LiftsUpToHomotopy F → ProjectivelyCofibrant F := by sorry

end OMA.S_mo_504139
