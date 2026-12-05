import Mathlib

/-! # Characterisations of functors such that postcomposition is faithful
https://mathoverflow.net/questions/468125 -/

universe v₁ v₂ u₁ u₂ v₃ u₃
open CategoryTheory

namespace OMA.S_mo_468125

theorem main : ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D),
    F.Faithful ↔ ∀ (X : Type u₃) [Category.{v₃} X],
      ((Functor.whiskeringRight X C D).obj F).Faithful := by sorry

end OMA.S_mo_468125
