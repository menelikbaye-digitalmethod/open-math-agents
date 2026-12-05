import Mathlib

/-! # Optimal set partition
Source: https://mathoverflow.net/questions/468146
-/

namespace OMA.S_mo_468146
open scoped BigOperators

/-- The columns of the incidence matrix: all nonempty subsets of `S`. -/
def columns {α : Type*} [DecidableEq α] (S : Finset α) : Finset (Finset α) :=
  S.powerset.erase ∅

/-- A partition into exactly `g` nonempty blocks with total cost at most `D`. -/
def PartitionOK {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z : Finset α → ℝ) (D : ℝ) (P : Finset (Finset α)) : Prop :=
  (∀ T ∈ P, T.Nonempty ∧ T ⊆ S) ∧
  (∀ a ∈ S, ∃! T : Finset α, T ∈ P ∧ a ∈ T) ∧
  P.card = g ∧ (∑ T ∈ P, z T) ≤ D

/-- Binary weighted set partitioning with a cardinality row and a budget row.
The binary vector is represented by its zero extension outside the columns. -/
def BinaryOK {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z : Finset α → ℝ) (D : ℝ) (x : Finset α → Bool) : Prop :=
  (∀ T, x T = true → T ∈ columns S) ∧
  (∀ a ∈ S, (∑ T ∈ columns S, if x T = true ∧ a ∈ T then (1 : ℕ) else 0) = 1) ∧
  (∑ T ∈ columns S, if x T = true then (1 : ℕ) else 0) = g ∧
  (∑ T ∈ columns S, if x T = true then z T else 0) ≤ D

/-- The exact reduction preserves costs and utilities; it holds for arbitrary
block weights, in particular for positive monotone costs. -/
theorem main : ∀ {α : Type*} [DecidableEq α] (S : Finset α) (g : ℕ)
    (z u : Finset α → ℝ) (D : ℝ),
    ∃ e : {P // PartitionOK S g z D P} ≃ {x // BinaryOK S g z D x},
      ∀ P, (∀ T, (e P).val T = true ↔ T ∈ P.val) ∧
        (∑ T ∈ columns S, if (e P).val T = true then z T else 0) =
          (∑ T ∈ P.val, z T) ∧
        (∑ T ∈ columns S, if (e P).val T = true then u T else 0) =
          (∑ T ∈ P.val, u T) := by sorry

end OMA.S_mo_468146
