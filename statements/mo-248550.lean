import Mathlib

/-!
# Conditions for Isomorphism Classes of Objects in Category to Be Sets

Source: https://mathoverflow.net/questions/248550
Credit: @marcusbuffett
-/

namespace OMA.S_mo_248550

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

universe u v w

/-- For a locally small category, the isomorphism classes form a small
type exactly when a small family of objects meets every isomorphism class,
or equivalently when the category has a small equivalent model. The
ordinal poset has pullbacks and is locally small, while its skeleton
is too large for the universe of its hom sets. The class of representatives
of a single object can be treated separately. Smallness of the objects
themselves requires both a small quotient and small individual classes. -/
theorem main :
    (∀ (C : Type u) [Category.{v} C] [LocallySmall.{w} C],
      Small.{w} (Skeleton C) ↔
        (∃ (ι : Type w) (X : ι → C), ∀ Y : C, ∃ i, Nonempty (X i ≅ Y))) ∧
    (∀ (C : Type u) [Category.{v} C],
      Small.{w} C ↔ Small.{w} (Skeleton C) ∧
        ∀ Y : C, Small.{w} {X : C // Nonempty (X ≅ Y)}) ∧
    (LocallySmall.{w} Ordinal.{w} ∧ HasPullbacks Ordinal.{w} ∧
      ¬ Small.{w} (Skeleton Ordinal.{w})) := by
  sorry

end OMA.S_mo_248550
