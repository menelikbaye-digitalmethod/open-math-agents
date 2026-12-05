import Mathlib

open scoped lp

namespace OMA.S_mo_446647

/-- The standard realization of the complete Erdős space in real Hilbert space. -/
abbrev CompleteErdosSpace :=
  {x : ℓ²(ℕ, ℝ) // ∀ n, x n = 0 ∨ ∃ k : ℕ, x n = 1 / ((k : ℝ) + 1)}

/-- A compact metric continuum is chainable if it has arbitrarily fine
finite open covers arranged in a chain. -/
def Chainable (P : Type*) [MetricSpace P] : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (U : Fin n → Set P),
      (⋃ i, U i) = Set.univ ∧
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ Metric.diam (U i) < ε) ∧
      ∀ i j, (U i ∩ U j).Nonempty ↔ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1

/-- In a hereditarily indecomposable continuum, intersecting subcontinua are nested. -/
def IntersectingSubcontinuaNested (P : Type*) [TopologicalSpace P] : Prop :=
  ∀ A B : Set P, IsCompact A → IsConnected A → IsCompact B → IsConnected B →
    (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- MathOverflow 446647. The endpoint space of the Lelek fan is homeomorphic
to complete Erdős space. The pseudo-arc is characterized as the nondegenerate
hereditarily indecomposable chainable metric continuum. -/
theorem main :
    ∃ (P : Type) (m : MetricSpace P),
      letI : MetricSpace P := m
      Nontrivial P ∧ CompactSpace P ∧ ConnectedSpace P ∧ Chainable P ∧
        IntersectingSubcontinuaNested P ∧
        ∃ f : CompleteErdosSpace → P, Topology.IsEmbedding f := by
  sorry

end OMA.S_mo_446647
