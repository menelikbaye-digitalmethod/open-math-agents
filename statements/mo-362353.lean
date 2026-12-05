import Mathlib

/-!
# Realizing a *-algebra as an endomorphism algebra

Source: https://mathoverflow.net/questions/362353 (user30211, 6 June 2020)
Credit: @sobrien032

> Let $A$ be a $*$-algebra. Is there an $\text{Ab}$-enriched monoidal closed category $C$ and an object $V$ with a nondegenerate bilinear form in $C$ such that $A$ is isomorphic to the star ring $\text{End}_C(V)$?

`main` states the affirmative answer.

* The four source axioms are Mathlib's `StarRing` on a unital associative `Ring`.
  The question specifies no scalar ring and asks for an isomorphism of star rings.
  The quantifier covers arbitrary universe level, characteristic, and cardinality.
  The witness is locally small with object type in the next universe.
* The category is preadditive, its tensor is additive in both variables, and it
  is closed in Mathlib's convention, with a right adjoint to `V ⊗ -`.
  We use the internal dual `[V, 𝟙]` in a monoidal closed category.
  Nondegeneracy means that currying the form `V ⊗ V ⟶ 𝟙` gives an isomorphism
  `V ⟶ [V, 𝟙]`. The reference to dualizability is in the motivating example.
* An endomorphism corresponds to its adjoint by moving it between the two
  arguments of the form. The isomorphism of rings carries the input involution
  to this unique adjoint. Multiplication in `End V` is composition.
* The motivating example serves as context. All conditions in the question itself
  and its specification of the adjoint are included.
-/

namespace OMA.S_mo_362353

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe u

structure Realization (A : Type u) [Ring A] [StarRing A] where
  C : Type (u + 1)
  category : Category.{u} C
  preadditive : @Preadditive C category
  monoidal : @MonoidalCategory C category
  enrichedTensor : @MonoidalPreadditive C category preadditive monoidal
  closed : @MonoidalClosed C category monoidal
  V : C
  form : letI := category; letI := monoidal; V ⊗ V ⟶ 𝟙_ C
  perfect : letI := category; letI := monoidal; letI := closed; IsIso (MonoidalClosed.curry form)
  equiv : letI := category; letI := preadditive; A ≃+* End V
  adjoint : letI := category; letI := monoidal
    ∀ a : A, ((equiv a : V ⟶ V) ▷ V) ≫ form = (V ◁ (equiv (star a) : V ⟶ V)) ≫ form

theorem main : ∀ (A : Type u) [Ring A] [StarRing A], Nonempty (Realization A) := by
  sorry

end OMA.S_mo_362353
