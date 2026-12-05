import Mathlib

/-!
# Genus of a graph versus the genera of edge-disjoint subgraphs sharing at most two vertices

Source: https://mathoverflow.net/questions/159627

Let `G` be a finite simple undirected graph and let `G₁, …, Gₙ` be subgraphs of `G` such that
for all `i ≠ j` the subgraphs `Gᵢ` and `Gⱼ` have no common edge and at most two common
vertices. The question asks whether the genus of `G` is at least the sum of the genera of the
`Gᵢ`. This is the statement formalized here (as asked; the answer on MathOverflow claims it is
false for the orientable genus).

Conventions.
* Genus means the orientable genus: the least `g` such that the graph embeds in the closed
  orientable surface of genus `g`. Mathlib has no surfaces, so we use the standard combinatorial
  description by rotation systems (Heffter, Edmonds, Ringel; Gross and Tucker, Topological Graph
  Theory, Ch. 3). A rotation system is a permutation `σ` of the darts (oriented edges) whose
  cycles are exactly the sets of darts leaving a common vertex. Its faces are the cycles of the
  permutation `d ↦ σ (d.symm)`, plus one face for each isolated vertex. For a connected graph,
  the cellular embeddings in orientable surfaces correspond to rotation systems, the surface
  genus `g` being given by Euler's formula `V - E + F = 2 - 2g`, and the genus of the graph is
  the minimum of these `g`. For a graph with `c` connected components, rotation systems are
  tuples of rotation systems of the components, and we take the least `g` with
  `V - E + F = 2c - 2g`; this is the sum of the genera of the components, which by the theorem of
  Battle, Harary, Kodama and Youngs is the genus of the whole graph.
* A subgraph is a `SimpleGraph.Subgraph G`, and its genus is the genus of the corresponding
  simple graph `Gᵢ.coe` on its own vertex set. Common edges are measured by `edgeSet`, common
  vertices by `verts`.
-/

namespace OMA.S_mo_159627

open SimpleGraph

/-- `σ` is a rotation system for `G`: two darts lie in the same cycle of `σ` exactly when they
leave the same vertex. -/
def IsRotation {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart) : Prop :=
  ∀ d d' : G.Dart, σ.SameCycle d d' ↔ d.fst = d'.fst

/-- The face permutation `d ↦ σ (d.symm)` of a rotation system `σ`. -/
def facePerm {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart) : Equiv.Perm G.Dart :=
  (Function.Involutive.toPerm _ Dart.symm_involutive).trans σ

/-- Number of faces of the embedding given by `σ`: the cycles of the face permutation, plus one
face for each isolated vertex. -/
noncomputable def numFaces {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm G.Dart) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (facePerm G σ))) +
    Set.ncard {v : V | ∀ w : V, ¬ G.Adj v w}

/-- The orientable genus of a finite simple graph: the least `g` such that some rotation system
satisfies Euler's formula `V - E + F = 2c - 2g`, where `c` is the number of components. -/
noncomputable def genus {V : Type*} [Finite V] (G : SimpleGraph V) : ℕ :=
  sInf {g : ℕ | ∃ σ : Equiv.Perm G.Dart, IsRotation G σ ∧
    (Nat.card V : ℤ) - (G.edgeSet.ncard : ℤ) + (numFaces G σ : ℤ) =
      2 * (Nat.card G.ConnectedComponent : ℤ) - 2 * (g : ℤ)}

theorem main : ∀ (V : Type) [Finite V] (G : SimpleGraph V) (n : ℕ) (H : Fin n → G.Subgraph),
    (∀ i j : Fin n, i ≠ j →
      Disjoint (H i).edgeSet (H j).edgeSet ∧ ((H i).verts ∩ (H j).verts).ncard ≤ 2) →
    ∑ i : Fin n, genus (H i).coe ≤ genus G := by
  sorry

end OMA.S_mo_159627
