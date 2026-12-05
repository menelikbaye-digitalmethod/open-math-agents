import Mathlib

/-! Source: https://mathoverflow.net/questions/313721 -/

namespace OMA.S_mo_313721

open SimpleGraph

def IsSpanningPathCollection {V : Type*} (G : SimpleGraph V) (paths : List (List V)) : Prop :=
  (∀ p ∈ paths, p ≠ [] ∧ p.IsChain G.Adj) ∧
    paths.flatten.Nodup ∧ ∀ v : V, v ∈ paths.flatten

def edgeCount {V : Type*} (paths : List (List V)) : ℕ :=
  (paths.map (fun p => p.length - 1)).sum

/-- The spanning disjoint-path optimization has at most one fewer edge than vertices, and attains that bound exactly when there is a Hamiltonian path. -/
theorem main : ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V),
  (∀ paths, IsSpanningPathCollection G paths → edgeCount paths ≤ Fintype.card V - 1) ∧
  ((∃ paths, IsSpanningPathCollection G paths ∧ edgeCount paths = Fintype.card V - 1) ↔
    ∃ p : List V, p.IsChain G.Adj ∧ p.Nodup ∧ ∀ v : V, v ∈ p) := by sorry

end OMA.S_mo_313721
