import Mathlib

/-!
# Approximating a max-cut's intersection with other cuts

Source: https://mathoverflow.net/questions/204320
Credit: @zarnab222-dev

For a graph G, a cut is the edge set delta(S) between a vertex set S and its complement, and a max cut is one
with at least as many edges as any other cut. The source states (with a proof): delta(S) is a max cut if
and only if |delta(S) cap delta(T)| >= |delta(T)| / 2 for all cuts delta(T).
This states that equivalence for every finite simple graph, in the division-free form
2 |delta(S) cap delta(T)| >= |delta(T)|.
Conventions: vertex sets are finsets of the finite vertex type; delta(S) is the set of edges s(a, b) of G
with a in S and b not in S.
-/

namespace OMA.S_mo_204320

/-- The cut delta(S): the edges of G with one endpoint in S and the other outside S. -/
def cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ a ∈ S, ∃ b, b ∉ S ∧ e = s(a, b)

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V),
    (∀ S' : Finset V, (cut G S').card ≤ (cut G S).card) ↔
      ∀ T : Finset V, (cut G T).card ≤ 2 * (cut G S ∩ cut G T).card := by
  sorry

end OMA.S_mo_204320
