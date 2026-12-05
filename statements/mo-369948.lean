import Mathlib

/-!
# Kan extensions and restriction

Source: https://mathoverflow.net/questions/369948

Let `i : A ⥤ B` be a fully faithful functor between locally small categories (with `A` small)
and `b : B`. For `F := i ⋙ coyoneda.obj (Opposite.op b) : A ⥤ Type`:
1. Any left Kan extension `L'` of `F` along `i` is isomorphic to `coyoneda.obj (Opposite.op b)`
   if and only if `b` is a retract of `i.obj a` for some `a : A`.
2. If `i` is codense (`i.op.IsDense`), then any right Kan extension `R'` of `F` along `i` is
   isomorphic to `coyoneda.obj (Opposite.op b)`.
-/

namespace OMA.S_mo_369948

open CategoryTheory

theorem main :
    (∀ {A B : Type} [SmallCategory A] [Category.{0} B]
      (i : A ⥤ B) [i.Full] [i.Faithful] (b : B)
      (L' : B ⥤ Type) (α : i ⋙ coyoneda.obj (Opposite.op b) ⟶ i ⋙ L')
      [L'.IsLeftKanExtension α],
      Nonempty (L' ≅ coyoneda.obj (Opposite.op b)) ↔
        ∃ a : A, Nonempty (CategoryTheory.Retract b (i.obj a))) ∧
    (∀ {A B : Type} [SmallCategory A] [Category.{0} B]
      (i : A ⥤ B) [i.Full] [i.Faithful] [i.op.IsDense] (b : B)
      (R' : B ⥤ Type) (α : i ⋙ R' ⟶ i ⋙ coyoneda.obj (Opposite.op b))
      [R'.IsRightKanExtension α],
      Nonempty (R' ≅ coyoneda.obj (Opposite.op b))) := by
  sorry

end OMA.S_mo_369948
