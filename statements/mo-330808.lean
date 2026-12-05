import Mathlib

namespace OMA.S_mo_330808

/-- In a D-separable space, one can choose a discrete subset from each member
of any sequence of dense sets so that the selected subsets have dense union. -/
def IsDSeparable (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ D : ℕ → Set X, (∀ n, Dense (D n)) →
    ∃ E : ℕ → Set X,
      (∀ n, E n ⊆ D n ∧ DiscreteTopology (E n)) ∧ Dense (⋃ n, E n)

/-- MathOverflow 330808, also Question 59 in Bella–Matveev–Spadaro.
Does a regular hereditarily Lindelöf nonseparable space have a D-separable square? -/
theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      letI : TopologicalSpace X := t
      RegularSpace X ∧ (∀ S : Set X, IsLindelof S) ∧
        ¬ TopologicalSpace.SeparableSpace X ∧ IsDSeparable (X × X) := by
  sorry

end OMA.S_mo_330808
