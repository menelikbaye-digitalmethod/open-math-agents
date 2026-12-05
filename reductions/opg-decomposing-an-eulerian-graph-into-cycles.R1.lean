import OMAStatements.S_opg_decomposing_an_eulerian_graph_into_cycles

-- Reduction opg-decomposing-an-eulerian-graph-into-cycles.R1 of Decomposing an eulerian graph into cycles
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Hajós' cycle decomposition conjecture: no edges proved here, maximum degree at most four, the rest

The case of maximum degree zero is proved in this file: the graph has no edges, so the empty
family of cycles is a decomposition, and `2 * 0 ≤ n - 1`.

What is left is split by the maximum degree `Δ` (which is even, because all degrees are even).

* `H1`: `1 ≤ Δ ≤ 4`, that is, every vertex has degree `0`, `2` or `4`.
* `H2`: `Δ ≥ 5`.
-/

namespace OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1

open OMA.S_opg_decomposing_an_eulerian_graph_into_cycles

/-- Maximum degree between one and four. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 1 ≤ G.maxDegree → G.maxDegree ≤ 4 →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

/-- Maximum degree at least five. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → (∀ v, Even (G.degree v)) → 5 ≤ G.maxDegree →
      ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
        (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
        2 * D.card ≤ Fintype.card V - 1

/-- A graph of maximum degree zero has no edges, and the empty family decomposes it. -/
lemma edgeless_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h0 : G.maxDegree = 0) :
    ∃ D : Finset (Finset (Sym2 V)), (∀ S ∈ D, IsCycleEdgeSet G S) ∧
      (D : Set (Finset (Sym2 V))).PairwiseDisjoint id ∧ D.sup id = G.edgeFinset ∧
      2 * D.card ≤ Fintype.card V - 1 := by
  have hno : ∀ a b, ¬ G.Adj a b := by
    intro a b hab
    have hpos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
    have hle := G.degree_le_maxDegree a
    omega
  have hE : G.edgeFinset = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    revert he
    refine Sym2.ind (fun a b => ?_) e
    intro hab
    exact hno a b hab
  refine ⟨∅, by simp, by simp, ?_, by simp⟩
  rw [hE, Finset.sup_empty]
  rfl

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_decomposing_an_eulerian_graph_into_cycles.main := by
  intro h1 h2 V _ _ G _ hc heven
  rcases Nat.eq_zero_or_pos G.maxDegree with h0 | hpos
  · exact edgeless_case G h0
  · rcases Nat.lt_or_ge G.maxDegree 5 with h5 | h5
    · exact h1 V G hc heven hpos (by omega)
    · exact h2 V G hc heven h5

end OMA.R_opg_decomposing_an_eulerian_graph_into_cycles_R1
