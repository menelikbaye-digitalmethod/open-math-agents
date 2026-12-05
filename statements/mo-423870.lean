import Mathlib

/-! # Codependent types in type theory
Source: https://mathoverflow.net/questions/423870

An arrow-model answer: reverse the display-map semantics of families and terms.
A family is a projection, a term a section; hence a cofamily is a map out of
its base (not necessarily monic), and a coterm is a retraction. These notions
apply in particular to the category of Lean types. For a coinductive carrier,
the dual of dependent induction supplies a coterm compatible with the
destructors whenever the coextension carries a compatible coalgebra. This
rule characterizes finality.
-/
namespace OMA.S_mo_423870
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C]

structure CoFamily (B : C) where
  total : C
  incl : B ⟶ total

abbrev CoTerm {B : C} (D : CoFamily B) := {r : D.total ⟶ B // D.incl ≫ r = 𝟙 B}

theorem main :
    ∀ {C : Type u} [Category.{v} C] [HasBinaryCoproducts C]
      (F : C ⥤ C) (B : C) (out : B ⟶ F.obj B),
    (∀ (A : C) (s : A ⟶ F.obj A), ∃! h : A ⟶ B, s ≫ F.map h = h ≫ out) ↔
    (∀ (D : CoFamily B) (step : D.total ⟶ F.obj D.total),
      out ≫ F.map D.incl = D.incl ≫ step →
      ∃! t : CoTerm D, step ≫ F.map t.val = t.val ≫ out) := by sorry

end OMA.S_mo_423870
