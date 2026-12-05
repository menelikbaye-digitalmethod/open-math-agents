import Mathlib

namespace OMA.S_mo_32985

/-- Graphs that split as the disjoint union of a clique and an arbitrary
graph on the same number of vertices. -/
def splitClass {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∃ A : Finset V, 2 * A.card = Fintype.card V ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → H.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∉ A, ¬ H.Adj x y)

/-- A homogeneous induced copy for the first graph, tested against the second. -/
def homogeneousCopy {U V : Type} (G : SimpleGraph U) (F H : SimpleGraph V) : Prop :=
  ∃ e : U ↪ V, (∀ x y, F.Adj (e x) (e y) ↔ G.Adj x y) ∧
    ((∀ x y, x ≠ y → H.Adj (e x) (e y)) ∨ (∀ x y, ¬ H.Adj (e x) (e y)))

/-- The first class consists of all finite graphs. The second is
Geschke's equal-size clique and graph example. -/
theorem main : ∃ D : (V : Type) → [Fintype V] → SimpleGraph V → Prop,
    (∀ (V : Type) [Fintype V] (H : SimpleGraph V), D V H ↔ splitClass H) ∧
    ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
      ∃ (V : Type) (inst : Fintype V) (F : SimpleGraph V),
        Even (Fintype.card V) ∧ ∀ H : SimpleGraph V, D V H → homogeneousCopy G F H := by
  sorry

end OMA.S_mo_32985
