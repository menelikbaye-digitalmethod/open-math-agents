import OMAStatements.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs

-- Reduction wp-lovasz-conjecture-on-hamiltonian-paths-in-symmetric-graphs.R1 of Lovász conjecture on Hamiltonian paths in symmetric graphs
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Lovász conjecture: at most two vertices proved here, prime order, composite order

The graphs with at most two vertices are proved in this file (vertex-transitivity is not
needed for them).

* One vertex: the walk of length zero visits it once.
* Two vertices: a connected graph on two vertices has an edge, and the edge is a Hamiltonian
  path.

What is left is split by the number of vertices.

* `H1`: a prime number of vertices, at least three.
* `H2`: a composite number of vertices.
-/

namespace OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1

open OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs

/-- A prime number of vertices, at least three. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → (Fintype.card V).Prime →
    G.Preconnected → IsVertexTransitive G →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- A composite number of vertices. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    3 ≤ Fintype.card V → ¬ (Fintype.card V).Prime →
    G.Preconnected → IsVertexTransitive G →
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian

/-- A walk between two different vertices starts with an edge. -/
lemma exists_adj_of_walk {V : Type} {G : SimpleGraph V} :
    ∀ {x y : V}, G.Walk x y → x ≠ y → ∃ z, G.Adj x z
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj _, _ => ⟨_, hadj⟩

/-- A connected graph on one or two vertices has a Hamiltonian path. -/
lemma small_case {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hc : G.Preconnected) (hne : Nonempty V)
    (h2 : Fintype.card V ≤ 2) : ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨u⟩ := hne
  by_cases hs : ∀ a : V, a = u
  · refine ⟨u, u, SimpleGraph.Walk.nil, fun a => ?_⟩
    rw [hs a]
    simp
  · push_neg at hs
    obtain ⟨b, hb⟩ := hs
    obtain ⟨p⟩ := hc u b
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
      simp [SimpleGraph.Adj.toWalk, List.count_cons, hne]

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs.main := by
  intro h1 h2 V _ _ G hc hne hvt
  rcases Nat.lt_or_ge (Fintype.card V) 3 with h3 | h3
  · exact small_case G hc hne (by omega)
  · by_cases hp : (Fintype.card V).Prime
    · exact h1 G h3 hp hc hvt
    · exact h2 G h3 hp hc hvt

end OMA.R_wp_lovasz_conjecture_on_hamiltonian_paths_in_symmetric_graphs_R1
