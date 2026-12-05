import Mathlib

/-!
# Full-size intersections in infinite 3-chromatic hypergraphs

Source: https://mathoverflow.net/questions/275037
Author: Dominic van der Zypen

Edges are sets of vertices. A coloring is proper when every edge
contains two vertices of different colors. All edges have the same
infinite cardinality, and every pair of edges meets.
-/

namespace OMA.S_mo_275037

universe u

def Colorable {V : Type u} (edges : Set (Set V)) (k : ℕ) : Prop :=
  ∃ color : V → Fin k, ∀ e ∈ edges,
    ∃ x ∈ e, ∃ y ∈ e, color x ≠ color y

theorem main :
    ∀ (V : Type u) (edges : Set (Set V)) (κ : Cardinal.{u}),
      Cardinal.aleph0 ≤ κ →
      (∀ e ∈ edges, Cardinal.mk e = κ) →
      (∀ e ∈ edges, ∀ f ∈ edges, (e ∩ f).Nonempty) →
      Colorable edges 3 → ¬ Colorable edges 2 →
      ∃ e ∈ edges, ∃ f ∈ edges,
        e ≠ f ∧ Cardinal.mk (e ∩ f : Set V) = κ := by
  sorry

end OMA.S_mo_275037
