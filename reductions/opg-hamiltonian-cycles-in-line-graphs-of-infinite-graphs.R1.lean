import OMAStatements.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

-- Reduction opg-hamiltonian-cycles-in-line-graphs-of-infinite-graphs.R1 of Hamiltonian cycles in line graphs of infinite graphs
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Line graphs of infinite graphs: the edge-connectivity assertion follows from the other one

The statement has two assertions about a locally finite graph `G`: a Hamiltonian circle in the
line graph when `G` is four-edge-connected, and a Hamiltonian circle in the line graph when the
line graph is four-vertex-connected. This is not the split into those two assertions: the first
one is removed.

* `H1` is the second assertion, word for word.
* `H2` is a connectivity lemma with no Hamiltonian circle and no local finiteness in it: the
  line graph of a four-edge-connected graph is four-vertex-connected. (Every vertex of such a
  graph has at least four neighbours, which gives five edges; and deleting fewer than four edges
  leaves the graph connected, so the remaining edges still form a connected line graph.)

The reduction derives the first assertion by passing through `H2` and then `H1`.
-/

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1

open OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs

/-- A locally finite graph whose line graph is four-vertex-connected has a Hamiltonian circle in
its line graph (second assertion of the target). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), (∀ v : V, (G.neighborSet v).Finite) →
    IsFourVertexConnected G.lineGraph → HasHamiltonianCircle G.lineGraph

/-- The line graph of a four-edge-connected graph is four-vertex-connected. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), IsFourEdgeConnected G → IsFourVertexConnected G.lineGraph

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs.main := by
  intro h1 h2 V G hfin
  refine ⟨fun hedge => ?_, h1 V G hfin⟩
  have hconn : IsFourVertexConnected G.lineGraph := h2 V G hedge
  exact h1 V G hfin hconn

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_of_infinite_graphs_R1
