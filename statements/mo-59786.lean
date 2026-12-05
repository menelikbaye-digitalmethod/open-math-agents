import Mathlib

/-! # Classifying space of large category?
Source: https://mathoverflow.net/questions/59786

The nerve lives in the joint universe of objects and arrows, where it can
be geometrically realized. Its vertices are precisely the objects. Thus if
the objects do not fit in a chosen smaller universe, no simplicial set in
that universe can even have the right sets of simplices up to bijection.
-/
namespace OMA.S_mo_59786
open CategoryTheory
universe u v w

theorem main : ∀ (C : Type u) [Category.{v} C],
    let N : SSet.{max u v} := nerve C
    Nonempty (N.obj (Opposite.op (SimplexCategory.mk 0)) ≃ C) ∧
    (¬ Small.{w} C → ¬ ∃ X : SSet.{w}, ∀ n : ℕ,
      Nonempty (X.obj (Opposite.op (SimplexCategory.mk n)) ≃
        N.obj (Opposite.op (SimplexCategory.mk n)))) := by sorry

end OMA.S_mo_59786
