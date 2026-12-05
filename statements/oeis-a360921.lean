import Mathlib

/-!
# OEIS A360921: maximum induced tree in the n x n grid vs. cells removed to kill cycles

Source: https://oeis.org/A360921
Credit: @max-otc

Conjecture: a(n) = n^2 - A354673(n), where a(n) is the maximum number of vertices of an induced tree
in the n X n grid graph, and A354673(n) is the least number of cells to remove from the n X n board so
that the remaining cells induce an acyclic subgraph of the grid graph (no cycles).
Conventions: offset 1, so the claim is for all n ≥ 1. The grid graph is the box product of two path graphs
on n vertices. A354673 is read as 'remaining induced subgraph has no cycle'.
-/

namespace OMA.S_oeis_a360921

/-- The n x n grid graph. -/
def grid (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  SimpleGraph.boxProd (SimpleGraph.pathGraph n) (SimpleGraph.pathGraph n)

/-- A360921: maximum number of vertices of an induced tree in the n x n grid graph. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {k | ∃ S : Finset (Fin n × Fin n), S.card = k ∧ ((grid n).induce (S : Set (Fin n × Fin n))).IsTree}

/-- A354673: least number of cells removed so that the remaining cells induce an acyclic graph. -/
noncomputable def b (n : ℕ) : ℕ :=
  sInf {k | ∃ R : Finset (Fin n × Fin n), R.card = k ∧
    ((grid n).induce ((R : Set (Fin n × Fin n))ᶜ)).IsAcyclic}

theorem main : ∀ n : ℕ, 1 ≤ n → a n = n ^ 2 - b n := by
  sorry

end OMA.S_oeis_a360921
