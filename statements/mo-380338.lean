import Mathlib

/-! # Subclasses closed under extensions on both sides and the resulting torsion pairs
https://mathoverflow.net/questions/380338
-/
namespace OMA.S_mo_380338
open CategoryTheory CategoryTheory.Limits
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

def topClass (S : C → Prop) (X : C) := IsZero X ∨ ¬ S X

def Super (S : C → Prop) := (∀ X, IsZero X → S X) ∧
  (∀ {X Y}, (X ≅ Y) → S X → S Y) ∧
  ∀ (s : ShortComplex C), s.ShortExact →
    (S s.X₁ → S s.X₃ → S s.X₂) ∧ (¬ S s.X₁ → ¬ S s.X₃ → ¬ S s.X₂)

def qClass (S : C → Prop) (X : C) := ∀ (Y : C) (f : X ⟶ Y), Epi f → S Y

def sClass (S : C → Prop) (X : C) := ∀ (Y : C) (f : Y ⟶ X), Mono f → S Y

def Pair (T F : C → Prop) := (∀ X, T X → qClass T X) ∧ (∀ X, F X → sClass F X) ∧
  (∀ X Y, T X → F Y → ∀ f : X ⟶ Y, f = 0) ∧
  (∀ X : C, ∃ (s : ShortComplex C), s.X₂ = X ∧ s.ShortExact ∧ T s.X₁ ∧ F s.X₃)

def Link (b : ShortComplex C → Bool) (X Y : C) := Nonempty (X ≅ Y) ∨
  ∃ s : ShortComplex C, s.ShortExact ∧ s.X₂ = X ∧ (if b s then s.X₁ else s.X₃) = Y

theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C],
    (∀ X : C, WellFoundedLT (Subobject X) ∧ WellFoundedGT (Subobject X)) →
    ∀ (T F U V : C → Prop) (_ : Pair T F) (_ : Pair U V),
    (∃ S : C → Prop, Super S ∧ T = qClass S ∧ F = sClass (topClass S) ∧
      U = qClass (topClass S) ∧ V = sClass (topClass (topClass S))) ↔
    ∃ b : ShortComplex C → Bool, ∀ X Y : C,
      (IsZero X ∨ T X ∨ V X) → (¬ IsZero Y ∧ (F Y ∨ U Y)) →
      ¬ Relation.EqvGen (Link b) X Y := by sorry
end OMA.S_mo_380338
