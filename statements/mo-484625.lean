import Mathlib

namespace OMA.S_mo_484625

open CategoryTheory MonoidalCategory

def principal {n : ℕ} (edges : Fin n → Fin n → ℕ) : AddSubgroup (Fin n → ℤ) :=
  AddSubgroup.closure (Set.range (fun v w =>
    (if w = v then ∑ j, (edges v j : ℤ) else 0) - (edges v w : ℤ)))

def degreeZero (n : ℕ) : AddSubgroup (Fin n → ℤ) where
  carrier := {x | ∑ v, x v = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change ∑ v, (a v + b v) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    change ∑ v, -(a v) = 0
    rw [Finset.sum_neg_distrib, ha, neg_zero]

def HasPicardPresentation (A : Type) [AddCommGroup A] (P : AddSubgroup A) : Prop :=
  ∃ (C : Type) (_ : Category.{0} C) (_ : Preadditive C) (_ : MonoidalCategory C)
    (_ : MonoidalPreadditive C) (_ : SymmetricCategory C) (L : A → C),
    Nonempty (L 0 ≅ 𝟙_ C) ∧
    (∀ a b, Nonempty (L (a+b) ≅ (L a ⊗ L b))) ∧
    (∀ a b, Nonempty (L a ≅ L b) ↔ a-b ∈ P) ∧
    (∀ X : C, ∃ a, Nonempty (X ≅ L a))

theorem main : ∀ (n : ℕ) (edges : Fin n → Fin n → ℕ),
    (∀ v w, edges v w = edges w v) →
    HasPicardPresentation (Fin n → ℤ) (principal edges) ∧
    HasPicardPresentation (degreeZero n) ((principal edges).comap (degreeZero n).subtype) := by sorry

end OMA.S_mo_484625
