import Mathlib

/-!
# Bondy's small cycle double cover conjecture

Source: https://arxiv.org/abs/2506.10604
Credit: @crapimge

Conjecture (J. A. Bondy, Small cycle double covers of graphs, in Cycles and Rays, NATO ASI Ser. C
301, 1990): every simple bridgeless graph on n ≥ 3 vertices has a cycle double cover (a family of
cycles covering every edge exactly twice) consisting of at most n - 1 cycles. This strengthens the
cycle double cover conjecture. Known for planar graphs (Seyffarth) and other classes; Jooken,
Seamone and Zamfirescu (arXiv:2506.10604, 2025) treat the conjecture as open.

Conventions:
* A cycle of G is a closed walk c with c.IsCycle, i.e. a closed walk with no repeated vertex and no
  repeated edge, so its edge list c.edges is repetition free.
* A family of m cycles covers an edge e exactly twice when the total number of occurrences of e in
  the edge lists of the m cycles is 2 (sum over the cycles of the multiplicity of e in c.edges).
* Bridgeless means no edge is a bridge: for every edge e in G.edgeSet, not G.IsBridge e, where
  G.IsBridge e says that the endpoints of e are not connected in G with e deleted.
* The graph is simple by type (SimpleGraph) and is not assumed connected, as in the source.
-/

namespace OMA.S_bondy_small_cycle_double_cover

/-- G has a cycle double cover by m cycles: m cycles of G such that every edge of G occurs in their
edge lists exactly twice in total. -/
def HasCycleDoubleCoverOf {V : Type} [DecidableEq V] (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ (v : Fin m → V) (c : (i : Fin m) → G.Walk (v i) (v i)),
    (∀ i, (c i).IsCycle) ∧
      ∀ e : Sym2 V, e ∈ G.edgeSet → (∑ i : Fin m, (c i).edges.count e) = 2

/-- Every simple bridgeless graph on n ≥ 3 vertices has a cycle double cover by at most n - 1
cycles. -/
theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      3 ≤ Fintype.card V →
        (∀ e : Sym2 V, e ∈ G.edgeSet → ¬ G.IsBridge e) →
          ∃ m : ℕ, m ≤ Fintype.card V - 1 ∧ HasCycleDoubleCoverOf G m := by
  sorry

end OMA.S_bondy_small_cycle_double_cover
