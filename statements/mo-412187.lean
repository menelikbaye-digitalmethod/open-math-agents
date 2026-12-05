import Mathlib

/-! Source: https://mathoverflow.net/questions/412187 -/

namespace OMA.S_mo_412187

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

def inward {C : Type u} [Category.{v} C] {A Z : C} (f : A ⟶ Z) :
    Span (⊤ : MorphismProperty C) ⊤ A Z :=
  ⟨A, 𝟙 A, f, trivial, trivial⟩

def outward {C : Type u} [Category.{v} C] {B Z : C} (g : B ⟶ Z) :
    Span (⊤ : MorphismProperty C) ⊤ Z B :=
  ⟨B, g, 𝟙 B, trivial, trivial⟩

/-- Composition of spans gives pullbacks and, in the opposite category, pushouts, with their canonical legs. -/
theorem main : ∀ (C : Type u) [Category.{v} C] [HasPullbacks C] [HasPushouts C] (A B Z : C),
    (∀ (f : A ⟶ Z) (g : B ⟶ Z),
      let S := (inward f).comp (outward g)
      ∃ e : S.apex ≅ pullback f g,
        e.hom ≫ pullback.fst f g = S.l ∧ e.hom ≫ pullback.snd f g = S.r) ∧
    (∀ (f : Z ⟶ A) (g : Z ⟶ B),
      let S := (inward f.op).comp (outward g.op)
      ∃ e : pushout f g ≅ unop S.apex,
        pushout.inl f g ≫ e.hom = S.l.unop ∧ pushout.inr f g ≫ e.hom = S.r.unop) := by sorry

end OMA.S_mo_412187
