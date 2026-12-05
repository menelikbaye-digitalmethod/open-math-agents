import Mathlib

/-! # Generic Sets and Category Theory
Source: https://mathoverflow.net/questions/77553 -/

namespace OMA.S_mo_77553

open CategoryTheory

/-- The inclusion category of nonempty subsets of a fixed set (the forcing conditions). -/
abbrev Condition (X : Type*) := {s : Set X // s.Nonempty}

/-- The object support of a flat covariant set-valued functor with at most one
point at each object: it is closed under outgoing arrows, and its full
subcategory is cofiltered (parallel arrows in an inclusion category agree). -/
def ArrowFilter {C : Type*} [Category C] (F : Set C) : Prop :=
  F.Nonempty ∧
  (∀ ⦃p q⦄, (p ⟶ q) → p ∈ F → q ∈ F) ∧
  (∀ ⦃p q⦄, p ∈ F → q ∈ F →
    ∃ r ∈ F, Nonempty (r ⟶ p) ∧ Nonempty (r ⟶ q))

/-- Every object admits an incoming arrow from a member of the family. -/
def ArrowDense {C : Type*} [Category C] (D : Set C) : Prop :=
  ∀ p : C, ∃ q ∈ D, Nonempty (q ⟶ p)

/-- Genericity is relative to a specified collection of dense families. -/
def ArrowGeneric {C : Type*} [Category C] (𝒟 : Set (Set C)) (F : Set C) : Prop :=
  ArrowFilter F ∧ ∀ D ∈ 𝒟, (F ∩ D).Nonempty

theorem main : ∀ (X : Type*),
    (∀ F : Set (Condition X), ArrowFilter F ↔
      F.Nonempty ∧
      (∀ ⦃p q : Condition X⦄, p.val ⊆ q.val → p ∈ F → q ∈ F) ∧
      (∀ ⦃p q : Condition X⦄, p ∈ F → q ∈ F →
        ∃ r ∈ F, r.val ⊆ p.val ∧ r.val ⊆ q.val)) ∧
    (∀ D : Set (Condition X), ArrowDense D ↔
      ∀ p : Condition X, ∃ q ∈ D, q.val ⊆ p.val) ∧
    (∀ (D : ℕ → Set (Condition X)), (∀ n, ArrowDense (D n)) →
      ∀ p : Condition X, ∃ F : Set (Condition X), p ∈ F ∧
        ArrowGeneric (Set.range D) F) := by sorry

end OMA.S_mo_77553
