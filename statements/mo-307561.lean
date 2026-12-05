import Mathlib

/-!
# MathOverflow 307561

Source: https://mathoverflow.net/questions/307561

Write `Pr^L` for the category of locally presentable categories and
left adjoint functors, and `Pr^L_ω` for the non-full subcategory of
locally finitely presentable categories and left adjoints that preserve
finitely presentable objects ("finitary left adjoints"). The question
asks whether `Pr^L` is generated under small limits by `Pr^L_ω`. As the
post notes, an affirmative answer is already implied if every locally
presentable category is a limit of a diagram in `Pr^L_ω`. That is the
statement formalized here (in the 1-categorical setting).
-/

open CategoryTheory CategoryTheory.Limits Cardinal

namespace OMA.S_mo_307561

universe v

/-- Local finite presentability, with the regularity of `ℵ₀` supplied
explicitly so that no `attribute` command is needed. -/
def IsLFP (C : Type v) [Category.{v} C] : Prop :=
  have := fact_isRegular_aleph0.{v}
  IsCardinalLocallyPresentable.{v} C aleph0

/-- A functor is finitary (in the sense of the source) if it is a left
adjoint and sends finitely presentable objects to finitely presentable
objects. -/
def IsFinitaryLeftAdjoint {C D : Type v} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : Prop :=
  F.IsLeftAdjoint ∧
    ∀ (X : C), IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} (F.obj X)

/-- A diagram in `Cat` lands in `Pr^L_ω` if every vertex is locally
finitely presentable and every transition functor is a finitary left
adjoint. -/
def IsDiagramInPrLOmega {J : Type v} [Category.{v} J]
    (D : J ⥤ Cat.{v, v}) : Prop :=
  (∀ j : J, IsLFP (D.obj j)) ∧
    ∀ {i j : J} (f : i ⟶ j), IsFinitaryLeftAdjoint (D.map f).toFunctor

/-- Is every locally presentable category a limit of a small diagram of
locally finitely presentable categories and finitary left adjoints? -/
theorem main :
    ∀ (C : Type v) [Category.{v} C],
      IsLocallyPresentable.{v} C →
        ∃ (J : Type v) (_ : SmallCategory J) (D : J ⥤ Cat.{v, v})
          (_ : HasLimit (C := Cat.{v, v}) D),
          IsDiagramInPrLOmega D ∧
            Nonempty (C ≌ (limit (C := Cat.{v, v}) D : Cat.{v, v})) := by
  sorry

end OMA.S_mo_307561
