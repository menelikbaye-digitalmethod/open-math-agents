import Mathlib

/-! # An alternative (?) approach to differential ringoids
Source: https://mathoverflow.net/questions/429722

An algebraic description of differential ringoids: additive derivations are
exactly additive identity-on-objects sections of the dual-number projection.
Composition and units on the pair homs are verified as part of the statement.
-/
namespace OMA.S_mo_429722
open CategoryTheory
universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

def dualComp {X Y Z : C} (f : (X ⟶ Y) × (X ⟶ Y))
    (g : (Y ⟶ Z) × (Y ⟶ Z)) : (X ⟶ Z) × (X ⟶ Z) :=
  (f.1 ≫ g.1, f.2 ≫ g.1 + f.1 ≫ g.2)

def IsSection (s : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) × (X ⟶ Y)) : Prop :=
  (∀ {X Y} (f : X ⟶ Y), (s f).1 = f) ∧
  (∀ {X Y} (f g : X ⟶ Y), s (f + g) = s f + s g) ∧
  (∀ (X Y : C), s (0 : X ⟶ Y) = 0) ∧
  (∀ (X : C), s (𝟙 X) = (𝟙 X, 0)) ∧
  (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), s (f ≫ g) = dualComp (s f) (s g))

def IsDerivation (d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y)) : Prop :=
  (∀ {X Y} (f g : X ⟶ Y), d (f + g) = d f + d g) ∧
  (∀ (X Y : C), d (0 : X ⟶ Y) = 0) ∧
  (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), d (f ≫ g) = d f ≫ g + f ≫ d g)

/-- Dual-number composition is associative and unital, and additive sections
of the first projection correspond uniquely to additive Leibniz operators. -/
theorem main :
    (∀ {W X Y Z : C} (f : (W ⟶ X) × (W ⟶ X))
      (g : (X ⟶ Y) × (X ⟶ Y)) (h : (Y ⟶ Z) × (Y ⟶ Z)),
      dualComp (dualComp f g) h = dualComp f (dualComp g h)) ∧
    (∀ {X Y : C} (f : (X ⟶ Y) × (X ⟶ Y)),
      dualComp (𝟙 X, 0) f = f ∧ dualComp f (𝟙 Y, 0) = f) ∧
    (∀ d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y),
      IsDerivation d ↔ IsSection (fun f => (f, d f))) ∧
    (∀ s : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) × (X ⟶ Y),
      IsSection s → ∃! d : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y),
        IsDerivation d ∧ ∀ {X Y} (f : X ⟶ Y), s f = (f, d f)) := by
  sorry

end OMA.S_mo_429722
