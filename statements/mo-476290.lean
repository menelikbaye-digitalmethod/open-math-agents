import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Left adjoint functor between categories of polygons?

Source: https://mathoverflow.net/questions/476290
Credit: @yhay81

The question constructs categories `T-Poly` and `Poly` of (triangulated) polygons and a
forgetful functor `U : T-Poly ⥤ Poly`, and asks whether `U` has a left adjoint. Both categories
turn out to be groupoids, and a comment (Qiaochu Yuan) settles the question: a functor between
groupoids has a left or right adjoint iff it is an equivalence, since all natural
transformations between functors into a groupoid are natural isomorphisms. The asker accepts
this as the answer provided size issues do not interfere, and another comment confirms that
the observation holds regardless of size.

Stated here is that general fact, for groupoids `C` and `D` in arbitrary universes (no
smallness assumption) and any functor `F : C ⥤ D`: `F` has a left adjoint iff `F` is an
equivalence, and `F` has a right adjoint iff `F` is an equivalence.

Not stated here: the polygon categories of the question themselves.
-/

namespace OMA.S_mo_476290

open CategoryTheory

universe v₁ v₂ u₁ u₂

theorem main :
    ∀ (C : Type u₁) [Groupoid.{v₁} C] (D : Type u₂) [Groupoid.{v₂} D] (F : C ⥤ D),
      ((∃ G : D ⥤ C, Nonempty (G ⊣ F)) ↔ F.IsEquivalence) ∧
      ((∃ G : D ⥤ C, Nonempty (F ⊣ G)) ↔ F.IsEquivalence) := by
  sorry

end OMA.S_mo_476290
