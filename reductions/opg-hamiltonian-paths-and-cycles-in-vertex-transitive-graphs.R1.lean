import OMAStatements.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

-- Reduction opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1 of Hamiltonian paths and cycles in vertex transitive graphs
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lovász's problem: at most two vertices proved here, prime order, the open rest

The graphs with at most two vertices are proved in this file (vertex-transitivity is not
needed for them).

* One vertex: the walk of length zero visits it once.
* Two vertices: a connected graph on two vertices has an edge, and the edge is a Hamiltonian
  path.

What is left is split by the number of vertices.

* `H1`: a prime number of vertices, at least three. Published: Turner 1967, "Point-symmetric
  graphs with a prime number of points" (such a graph is a circulant, and a connected circulant
  of prime order has a Hamiltonian cycle).
* `H2`: a composite number of vertices, the open part of the problem.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

/-- A prime number of vertices, at least three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- A composite number of vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Connected → IsVertexTransitive G →
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian

/-- A walk between two different vertices starts with an edge. -/
lemma exists_adj_of_walk {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

/-- A connected graph on at most two vertices has a Hamiltonian path. -/
lemma small_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hc : G.Connected)
    (h2 : Fintype.card V ≤ 2) : ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨u⟩ := hc.nonempty
  by_cases hs : ∀ a : V, a = u
  · refine ⟨u, u, SimpleGraph.Walk.nil, fun a => ?_⟩
    rw [hs a]
    simp
  · push_neg at hs
    obtain ⟨b, hb⟩ := hs
    obtain ⟨p⟩ := hc.preconnected u b
    obtain ⟨z, hz⟩ := exists_adj_of_walk p (Ne.symm hb)
    have hcard : ({u, z} : Finset V).card = 2 := Finset.card_pair hz.ne
    have huniv : ({u, z} : Finset V) = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle := Finset.card_le_univ ({u, z} : Finset V)
      omega
    refine ⟨u, z, hz.toWalk, fun a => ?_⟩
    have ha : a ∈ ({u, z} : Finset V) := by
      rw [huniv]
      exact Finset.mem_univ a
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · simp [SimpleGraph.Adj.toWalk, hz.ne]
    · have hne : u ≠ a := hz.ne
      first
        | simp [SimpleGraph.Adj.toWalk, List.count_cons, hne]
        | (simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil]
           rw [List.count_cons_of_ne hne, List.count_singleton_self])
        | (simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
            SimpleGraph.Walk.support_nil]
           rw [List.count_cons_of_ne hne.symm, List.count_singleton_self])

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs.main := by
  intro h1 h2 V _ _ G hc hvt
  rcases Nat.lt_or_ge (Fintype.card V) 3 with h3 | h3
  · exact small_case G hc (by omega)
  · by_cases hp : (Fintype.card V).Prime
    · exact h1 V G h3 hp hc hvt
    · exact h2 V G h3 hp hc hvt

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1
