import Mathlib

/-! # Analogy between Mac Lane's coherence theorem and independence of bracketing
https://mathoverflow.net/questions/238660 -/
namespace OMA.S_mo_238660
open CategoryTheory MonoidalCategory
inductive Bracketing (A : Type*) where
  | leaf : A → Bracketing A
  | node : Bracketing A → Bracketing A → Bracketing A
variable {A : Type*}
def leaves : Bracketing A → List A
  | .leaf a => [a]
  | .node s t => leaves s ++ leaves t
def value [Mul A] : Bracketing A → A
  | .leaf a => a
  | .node s t => value s * value t
def word : FreeMonoidalCategory A → List A
  | .of a => [a]
  | .unit => []
  | .tensor s t => word s ++ word t
universe u v w
theorem main :
    (∀ (A : Type u) [Semigroup A] (s t : Bracketing A),
      leaves s = leaves t → value s = value t) ∧
    (∀ (A : Type u) (s t : FreeMonoidalCategory A),
      word s = word t → ∃ i : s ≅ t, ∀ f : s ⟶ t, f = i.hom) ∧
    (∀ (A : Type u) (C : Type v) [Category.{w} C] [MonoidalCategory C]
      (F : A → C) (s t : FreeMonoidalCategory A) (f g : s ⟶ t),
      (FreeMonoidalCategory.project F).map f = (FreeMonoidalCategory.project F).map g) := by sorry
end OMA.S_mo_238660
