import Mathlib

/-!
# Complete bipartite graphs with a matching added inside each part are W_5-free

Source: https://arxiv.org/abs/2609.28556, Lemma 2.4, first assertion (Jing Gao, Xianya Geng
and Shuchao Li, "Spectral extremal graphs for W_5-free graphs with odd size")

The wheel `W_5 = K_1 ∨ C_4` is a hub joined to every vertex of a 4-cycle, and a graph is
`W_5`-free if it has no (not necessarily induced) subgraph isomorphic to `W_5`. For
`0 ≤ p ≤ ⌊a/2⌋` and `0 ≤ q ≤ ⌊b/2⌋` the paper lets `R(a,b;p,q)` be the graph obtained from
the complete bipartite graph `K_{a,b}` by adding a matching with `p` edges inside the part
of size `a` and a matching with `q` edges inside the part of size `b`; for even `a`, `b`
the graph `E_{a,b} = R(a,b;a/2,b/2)` (perfect matchings in both parts) is the extremal
graph of the paper. Lemma 2.4 says, for `ab ≥ 2`, that every `R(a,b;p,q)` is `W_5`-free.

Modelling notes. The two parts are `Fin a` and `Fin b`, and the matchings are arbitrary
graphs `MA`, `MB` on them in which every vertex has at most one neighbour; quantifying
over all such graphs covers every `p` and `q` (the number of edges plays no role) and in
particular `E_{a,b}`. Containment is `SimpleGraph.Free`, i.e. there is no injective graph
homomorphism from `W_5`. The other assertions of Lemma 2.4 (the equation for the spectral
radius and the count of eigenvalues above `1`) are not stated here, and neither is the
open extremal question of the paper for odd size; only this lemma is formalized.
-/

namespace OMA.S_arxiv_2609_28556

/-- The wheel `W_5 = K_1 ∨ C_4`: the hub is `none`, the rim vertices `some 0, …, some 3`
form a 4-cycle (`some i` is adjacent to `some (i + 1)`, indices mod 4), and the hub is
adjacent to every rim vertex. -/
def wheelFive : SimpleGraph (Option (Fin 4)) :=
  SimpleGraph.fromRel fun x y =>
    match x, y with
    | none, some _ => True
    | some i, some j => j = i + 1
    | _, _ => False

/-- A graph is a matching if every vertex has at most one neighbour. -/
def IsMatchingGraph {V : Type} (M : SimpleGraph V) : Prop :=
  ∀ u v w : V, M.Adj u v → M.Adj u w → v = w

/-- The graph obtained from the complete bipartite graph with parts `Fin a` and `Fin b` by
adding the edges of `MA` inside the first part and those of `MB` inside the second. -/
def bipartitePlus {a b : ℕ} (MA : SimpleGraph (Fin a)) (MB : SimpleGraph (Fin b)) :
    SimpleGraph (Fin a ⊕ Fin b) :=
  (MA ⊕g MB) ⊔ completeBipartiteGraph (Fin a) (Fin b)

/-- Lemma 2.4 (first assertion): for `ab ≥ 2`, the complete bipartite graph `K_{a,b}` with
a matching added inside each part contains no copy of the wheel `W_5`. -/
theorem main :
    ∀ (a b : ℕ), 2 ≤ a * b →
      ∀ (MA : SimpleGraph (Fin a)) (MB : SimpleGraph (Fin b)),
        IsMatchingGraph MA → IsMatchingGraph MB →
        wheelFive.Free (bipartitePlus MA MB) := by
  sorry

end OMA.S_arxiv_2609_28556
