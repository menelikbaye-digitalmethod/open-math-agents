import Mathlib

/-! # Which reflexive coequalizer diagrams are projectively cofibrant?
https://mathoverflow.net/questions/171961
-/
namespace OMA.S_mo_171961
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C]
structure Pair (C : Type u) [Category.{v} C] where
  A : C
  B : C
  f : A ⟶ B
  g : A ⟶ B
  h : B ⟶ A
  hf : h ≫ f = 𝟙 B
  hg : h ≫ g = 𝟙 B
structure Map (D E : Pair C) where
  a : D.A ⟶ E.A
  b : D.B ⟶ E.B
  cf : D.f ≫ b = a ≫ E.f
  cg : D.g ≫ b = a ≫ E.g
  ch : D.h ≫ a = b ≫ E.h

def ObjCof (T : MorphismProperty C) (X : C) : Prop :=
  ∀ {U V : C} (p : U ⟶ V), T p → ∀ t : X ⟶ V, ∃ l : X ⟶ U, l ≫ p = t

def ProjCof (T : MorphismProperty C) (D : Pair C) : Prop :=
  ∀ {E F : Pair C} (p : Map E F), T p.a → T p.b → ∀ t : Map D F,
    ∃ l : Map D E, l.a ≫ p.a = t.a ∧ l.b ≫ p.b = t.b

/-- Take T to be the trivial fibrations, so that T.llp is the cofibrations.
If A decomposes as B ⨿ K with the section as first inclusion, it suffices
that K be cofibrant and the two faces on K induce a cofibration K ⨿ K → B.
No cofibration condition is imposed on the fold on the degenerate summand.
We also record the invertible-section case, and the failure of injectivity of the fold on nonempty sets (applicable degreewise to simplicial sets). -/
theorem main :
  (∀ (T : MorphismProperty C) (D : Pair C) (K : C) [HasBinaryCoproduct K K] (j : K ⟶ D.A),
    Nonempty (IsColimit (BinaryCofan.mk D.h j)) → ObjCof T K →
    T.llp (coprod.desc (j ≫ D.f) (j ≫ D.g)) → ProjCof T D) ∧
  (∀ (T : MorphismProperty C) (D : Pair C), ObjCof T D.B → IsIso D.h → ProjCof T D) ∧
  (∀ (X : Type u) [Nonempty X], ¬ Function.Injective (Sum.elim id id : X ⊕ X → X)) := by sorry
end OMA.S_mo_171961
