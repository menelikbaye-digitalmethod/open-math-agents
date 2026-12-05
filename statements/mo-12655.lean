import Mathlib
/-!
# Methods for constructing Frobenius structures
Source: https://mathoverflow.net/questions/12655

A criterion not requiring the target structure to be split. For an exact F
the structure E of the question is E_A. We work with the classes of deflations
and inflations directly; no other exact-category data enter the proof. Assume
B has enough projectives and injectives, F preserves both admissible classes,
L preserves deflations and R preserves inflations. Then admissibility of the
counit and unit gives the two retract descriptions below, hence a test for
Frobenius. In the split-target case the preservation conditions on L and R
hold automatically for exact categories, since functors preserve splittings.
-/
namespace OMA.S_mo_12655
open CategoryTheory
universe u₁ u₂

def RetractClosure {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (L : B ⥤ A) (P : B → Prop) (X : A) : Prop :=
  ∃ Y : B, P Y ∧ ∃ i : X ⟶ L.obj Y, ∃ r : L.obj Y ⟶ X, i ≫ r = 𝟙 X

def IsProjective {A : Type u₁} [Category A]
    (D : ∀ {X Y : A}, (X ⟶ Y) → Prop) (P : A) : Prop :=
  ∀ {X Y : A} (f : X ⟶ Y), D f →
    ∀ g : P ⟶ Y, ∃ h : P ⟶ X, h ≫ f = g

def IsInjective {A : Type u₁} [Category A]
    (M : ∀ {X Y : A}, (X ⟶ Y) → Prop) (I : A) : Prop :=
  ∀ {X Y : A} (f : X ⟶ Y), M f →
    ∀ g : X ⟶ I, ∃ h : Y ⟶ I, f ≫ h = g

def EnoughProjectives {A : Type u₁} [Category A]
    (D : ∀ {X Y : A}, (X ⟶ Y) → Prop) : Prop :=
  ∀ X, ∃ Q, IsProjective D Q ∧ ∃ f : Q ⟶ X, D f

def EnoughInjectives {A : Type u₁} [Category A]
    (M : ∀ {X Y : A}, (X ⟶ Y) → Prop) : Prop :=
  ∀ X, ∃ Q, IsInjective M Q ∧ ∃ f : X ⟶ Q, M f

def Frobenius {A : Type u₁} [Category A]
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop) : Prop :=
  EnoughProjectives D ∧ EnoughInjectives M ∧
    ∀ X, IsProjective D X ↔ IsInjective M X

theorem main : ∀ {A : Type u₁} [Category A] {B : Type u₂} [Category B]
    (F : A ⥤ B) (L R : B ⥤ A) (adjL : L ⊣ F) (adjR : F ⊣ R)
    (D M : ∀ {X Y : A}, (X ⟶ Y) → Prop)
    (D' M' : ∀ {X Y : B}, (X ⟶ Y) → Prop),
    EnoughProjectives D' → EnoughInjectives M' →
    (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), D f → D g → D (f ≫ g)) →
    (∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), M f → M g → M (f ≫ g)) →
    (∀ {X Y} (f : X ⟶ Y), D f → D' (F.map f)) →
    (∀ {X Y} (f : X ⟶ Y), M f → M' (F.map f)) →
    (∀ {X Y} (f : X ⟶ Y), D' f → D (L.map f)) →
    (∀ {X Y} (f : X ⟶ Y), M' f → M (R.map f)) →
    (∀ X, D (adjL.counit.app X)) → (∀ X, M (adjR.unit.app X)) →
    EnoughProjectives D ∧ EnoughInjectives M ∧
    (∀ X, IsProjective D X ↔ RetractClosure L (IsProjective D') X) ∧
    (∀ X, IsInjective M X ↔ RetractClosure R (IsInjective M') X) ∧
    (Frobenius D M ↔ ∀ X, RetractClosure L (IsProjective D') X ↔ RetractClosure R (IsInjective M') X) := by sorry
end OMA.S_mo_12655
