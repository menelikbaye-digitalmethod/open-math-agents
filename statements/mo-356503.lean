import Mathlib

/-! # Relative completeness of a relative cocompletion of a subcategory
https://mathoverflow.net/questions/356503

Reflectivity suffices even in the absence of a commutation assumption.
-/
namespace OMA.S_mo_356503
open CategoryTheory CategoryTheory.Limits
universe u v a b j k w z
variable {C : Type u} [Category.{v} C]

/-- The least class of objects containing `P` and closed under the specified ambient colimits. -/
def completion {B : Type b} (K : B → Type k) [∀ t, Category.{z} (K t)]
    (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∀ Q : ObjectProperty C, P ≤ Q → (∀ t, Q.IsClosedUnderColimitsOfShape (K t)) → Q X

theorem main : ∀ {A : Type a} {B : Type b} (J : A → Type j) (K : B → Type k)
    [∀ s, Category.{w} (J s)] [∀ t, Category.{z} (K t)]
    [∀ s, HasLimitsOfShape (J s) C] [∀ t, HasColimitsOfShape (K t) C]
    (P : ObjectProperty C) [∀ s, P.IsClosedUnderLimitsOfShape (J s)]
    [Reflective (completion K P).ι], ∀ s, HasLimitsOfShape (J s) (completion K P).FullSubcategory := by sorry
end OMA.S_mo_356503
