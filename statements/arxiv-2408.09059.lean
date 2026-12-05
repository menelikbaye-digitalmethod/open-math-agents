import Mathlib

/-!
# B-colourings of the 4-cycle, of K_4 minus an edge and of K_{2,n}

Source: https://arxiv.org/abs/2408.09059, Theorem 1.6 (i) and the sharpness remark following
Theorem 1.4 in Section 1.2 (András Gyárfás, Ryan R. Martin, Miklós Ruszinkó and Gábor N. Sárközy,
"Proper edge colorings of planar graphs with rainbow C_4-s")

A B-colouring of a graph G is a proper edge colouring of G in which every 4-cycle of G receives
four different colours, and q_B(G) is the least number of colours in a B-colouring of G.
Theorem 1.6 (i) of the paper records the two exceptional values q_B(C_4) = 4 and
q_B(K_4 - e) = 5 among 2-connected outerplanar graphs, and the remark after Theorem 1.4 observes
that in the complete bipartite graph K_{2,Δ} all edges must receive different colours in any
B-colouring, so that q_B(K_{2,n}) = 2n for every n ≥ 2. These three evaluations are what is
stated here.

Modelling notes. A 4-cycle is a subgraph isomorphic to C_4 (not necessarily induced), given by
vertices a, b, c, d with a ~ b ~ c ~ d ~ a, a ≠ c and b ≠ d. A colouring with k colours is a map
from unordered pairs of vertices to `Fin k`; only its values on edges matter. C_4 is
`SimpleGraph.cycleGraph 4`, K_4 - e is the complete graph on `Fin 4` with the edge {2, 3}
deleted, and K_{2,n} is `completeBipartiteGraph (Fin 2) (Fin n)`. The general bound
q_B(G) ≤ Δ + 1 of Theorem 1.6 (i), part (ii) of that theorem, and Conjecture 1.7 of the paper
are not stated here.
-/

namespace OMA.S_arxiv_2408_09059

/-- `col` is a B-colouring of `G`: edges sharing a vertex receive different colours, and the four
edges of every 4-cycle `a ~ b ~ c ~ d ~ a` of `G` receive four different colours. -/
def IsBColouring {V α : Type*} (G : SimpleGraph V) (col : Sym2 V → α) : Prop :=
  (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → col e ≠ col f) ∧
  ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d →
    ([s(a, b), s(b, c), s(c, d), s(d, a)].map col).Nodup

/-- `q_B(G)`: the least number of colours in a B-colouring of `G`. -/
noncomputable def qB {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ col : Sym2 V → Fin k, IsBColouring G col}

theorem main :
    qB (SimpleGraph.cycleGraph 4) = 4 ∧
    qB ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(2, 3)}) = 5 ∧
    ∀ n : ℕ, 2 ≤ n → qB (completeBipartiteGraph (Fin 2) (Fin n)) = 2 * n := by
  sorry

end OMA.S_arxiv_2408_09059
