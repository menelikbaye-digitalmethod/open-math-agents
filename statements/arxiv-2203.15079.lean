import Mathlib

/-!
# Degree-zero divisors are sums of oriented edge differences

Ankan Ganguly and Alex McDonough, *Rotor-Routing Induces the Only Consistent
Sandpile Torsor Structure on Plane Graphs*, Lemma 3.1.
https://arxiv.org/abs/2203.15079

Every integral degree-zero divisor of a finite connected loopless graph is a
finite sum of differences of endpoints of edges. The simple support graph
represents adjacency even when the original graph has parallel edges, since
the lemma only requires the existence of an edge for each difference.
-/

namespace OMA.S_arxiv_2203_15079

def vertexDivisor {V : Type} [DecidableEq V] (v : V) : V → ℤ :=
  Pi.single v 1

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V), G.Connected → ∀ D : V → ℤ,
    (∑ v, D v) = 0 →
    ∃ edges : List (V × V), (∀ e ∈ edges, G.Adj e.1 e.2) ∧
      (edges.map (fun e => vertexDivisor e.1 - vertexDivisor e.2)).sum = D := by
  sorry

end OMA.S_arxiv_2203_15079
