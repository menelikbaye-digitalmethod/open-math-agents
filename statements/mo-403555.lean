import Mathlib

/-!
# Minimal Laplacian spread of a graph

Source: https://mathoverflow.net/questions/403555
Credit: @lucataco

The question (quoted in full): Laplacian spread of a graph is the difference among the largest and
the second smallest Laplacian eigenvalue of the graph. Is there any result or conjecture that
discusses about the graphs having minimum Laplacian spread in the class of all connected graphs
with prescribed order n.

Status on the page: one answer, by the user caduk (answer 404538, not accepted), and no comments.
It points to Corollary 4.3 of Gregory, Hershkowitz and Kirkland, The spread of the spectrum of a
graph (Linear Algebra Appl. 332-334, 2001), and says that the minimum is attained only by path
graphs. That does not fit the quantity defined in the question: the path on three vertices has
Laplacian eigenvalues 0, 1, 3, hence Laplacian spread 2, while the triangle has 0, 3, 3, hence
Laplacian spread 0. (As far as we know, the cited paper is about the spread of the adjacency
spectrum, largest minus smallest adjacency eigenvalue, which is a different quantity; we could
not consult it.) The statement below is the elementary answer for the quantity exactly as the
question defines it. The page does not contain it; the argument in the proof file is ours, and
the fact itself is easy and surely known, so nothing here is claimed as new.

What `main` states. Fix a finite vertex set `V` with `n = |V| ≥ 2`. Then
* the complete graph on `V` has Laplacian spread `0`;
* every connected graph on `V` has Laplacian spread `≥ 0`;
* a connected graph on `V` with Laplacian spread `0` is the complete graph.
So among connected graphs of order `n` the minimum Laplacian spread is `0`, and the complete graph
is the unique graph attaining it.

Conventions and encoding.
* Graphs are Mathlib simple graphs (`SimpleGraph V`: undirected, no loops, no multiple edges) on a
  fixed finite vertex type `V`; the order is `Fintype.card V`.
* The Laplacian is Mathlib's `SimpleGraph.lapMatrix ℝ G`, the degree matrix minus the adjacency
  matrix, a real symmetric matrix.
* Its eigenvalues are taken with multiplicity and in decreasing order: this is Mathlib's
  `Matrix.IsHermitian.eigenvalues₀`, a function on `Fin (Fintype.card V)` which is antitone
  (`Matrix.IsHermitian.eigenvalues₀_antitone`) and lists the roots of the characteristic polynomial
  (`Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀`). So index `0` is the largest eigenvalue
  and index `n - 2` is the second smallest one; `lapSpread` is their difference.
* The hypothesis `2 ≤ Fintype.card V` is needed for a second smallest eigenvalue to exist; with one
  vertex the Laplacian spread is not defined, and that case is not stated.
* Adjacency is made decidable classically inside `lapSpread` (the Laplacian matrix needs it); this
  does not affect the matrix.

Not stated here: the question literally asks whether there is a result or conjecture in the
literature; `main` states the mathematical fact behind it (which connected graphs of a given order
minimise the Laplacian spread) and makes no bibliographic claim.
-/

namespace OMA.S_mo_403555

/-- The Laplacian spread of a simple graph `G` on a finite vertex type with at least two vertices:
the largest eigenvalue of the Laplacian matrix `D - A` minus its second smallest eigenvalue, the
eigenvalues being counted with multiplicity (`eigenvalues₀` lists them in decreasing order). -/
noncomputable def lapSpread {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (h : 2 ≤ Fintype.card V) : ℝ :=
  haveI : DecidableRel G.Adj := Classical.decRel _
  (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ -
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨Fintype.card V - 2, by omega⟩

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (h : 2 ≤ Fintype.card V),
    lapSpread (⊤ : SimpleGraph V) h = 0 ∧
      ∀ G : SimpleGraph V, G.Connected →
        0 ≤ lapSpread G h ∧ (lapSpread G h = 0 → G = ⊤) := by
  sorry

end OMA.S_mo_403555
