import Mathlib

/-! # Postprojective components of quiver algebras (Question 2)
https://mathoverflow.net/questions/349754

We work in the ambient abelian category (in particular the category of finite
 dimensional representations). A single inverse translate is specified by its
 almost-split sequence, with both almost-split mapping properties.
-/
namespace OMA.S_mo_349754
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]

def AlmostSplit (S : ShortComplex C) : Prop :=
  S.ShortExact ∧ (¬ IsSplitEpi S.g) ∧ (¬ IsSplitMono S.f) ∧
  (∀ (T : C) (h : T ⟶ S.X₃), ¬ IsSplitEpi h → ∃ k : T ⟶ S.X₂, k ≫ S.g = h) ∧
  (∀ (T : C) (h : S.X₁ ⟶ T), ¬ IsSplitMono h → ∃ k : S.X₂ ⟶ T, S.f ≫ k = h)

def Postprojective (M : C) : Prop :=
  ∃ S : ShortComplex C, Indecomposable S.X₁ ∧ Projective S.X₁ ∧ AlmostSplit S ∧ Nonempty (M ≅ S.X₃)

theorem main : ∀ M : C, Indecomposable M → Projective M → ¬ Postprojective M := by sorry
end OMA.S_mo_349754
