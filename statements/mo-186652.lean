import Mathlib

open TopologicalSpace

namespace OMA.S_mo_186652

universe u

/-- The weight is the least cardinality of a basis for the topology. -/
def HasWeight (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  (∃ B : Set (Set X), IsTopologicalBasis B ∧ Cardinal.mk B = κ) ∧
    ∀ B : Set (Set X), IsTopologicalBasis B → κ ≤ Cardinal.mk B

/-- The subtype inherits the product topology of pointwise convergence. -/
abbrev SeparatelyContinuous (X : Type u) [TopologicalSpace X] :=
  { f : X × X → X // (∀ x, Continuous (fun y => f (x, y))) ∧
    (∀ y, Continuous (fun x => f (x, y))) }

/-- MathOverflow 186652. For every infinite cardinal κ, is there a
Tychonoff space of weight κ whose space of separately continuous maps from
its square to itself contains a discrete subspace of cardinality two to κ? -/
theorem main :
    ∀ κ : Cardinal.{u}, Cardinal.aleph0 ≤ κ →
      ∃ (X : Type u) (_ : TopologicalSpace X), T35Space X ∧ HasWeight X κ ∧
        ∃ D : Set (SeparatelyContinuous X), DiscreteTopology D ∧ Cardinal.mk D = 2 ^ κ := by
  sorry

end OMA.S_mo_186652
