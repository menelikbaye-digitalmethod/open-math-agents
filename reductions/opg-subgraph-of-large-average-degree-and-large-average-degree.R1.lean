import OMAStatements.S_opg_subgraph_of_large_average_degree_and_large_average_degree

/-!
# Subgraphs of large average degree and large girth: an integer core

The target uses real average degrees `2|E|/|V|`. `H2` is the integer core: for `g, k > 0` there is
`d` such that every graph with `d |V| ≤ 2 |E(G)|` has a nonempty subgraph `H` with
`k |V(H)| ≤ 2 |E(H)|` and girth greater than `g`. `H1` is the bridge: for a graph with `|V| > 0`
the real hypothesis `d ≤ 2|E|/|V|` is `d |V| ≤ 2|E|` (and it is trivial when `|V| = 0`), and since
`V(H)` is a nonempty finite set, `k |V(H)| ≤ 2 |E(H)|` is `k ≤ 2|E(H)|/|V(H)|`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1



/-- Bridge: the cross-multiplied integer form of both average-degree conditions gives the real form. -/
def H1 : Prop :=
  (∀ g k : ℕ, 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
        ∃ H : G.Subgraph, H.verts.Nonempty ∧
          k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth) →
    ∀ g k : ℕ, 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (d : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) / (Fintype.card V : ℝ) →
        ∃ H : G.Subgraph, H.verts.Nonempty ∧
          (k : ℝ) ≤ 2 * (H.edgeSet.ncard : ℝ) / (H.verts.ncard : ℝ) ∧ (g : ℕ∞) < H.coe.egirth

/-- Integer core: average-degree conditions in cross-multiplied integer form. -/
def H2 : Prop :=
  ∀ g k : ℕ, 0 < g → 0 < k → ∃ d : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    d * Fintype.card V ≤ 2 * G.edgeSet.ncard →
      ∃ H : G.Subgraph, H.verts.Nonempty ∧
        k * H.verts.ncard ≤ 2 * H.edgeSet.ncard ∧ (g : ℕ∞) < H.coe.egirth

theorem main : H1 → H2 → type_of% @OMA.S_opg_subgraph_of_large_average_degree_and_large_average_degree.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_subgraph_of_large_average_degree_and_large_average_degree_R1
