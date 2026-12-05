import Mathlib

/-!
# A tree with j leaves has localization capture time 1 with j cops

Source: https://arxiv.org/abs/2105.09806, Lemma 3.1 (Natalie C. Behague, Anthony Bonato,
Melissa A. Huggan, Trent G. Marbach and Brittany Pittman, "The localization capture time of a
graph")

In the localization game on a finite connected graph, an invisible robber sits on a vertex; in
each round every one of the k cops probes a vertex and learns its distance to the robber, and
the cops capture the robber once the probes so far determine the robber's vertex. The capture
time with k cops is the least number of rounds in which the cops can guarantee capture.

Lemma 3.1 of the paper: for an integer j ≥ 2, a tree with exactly j leaves (vertices of
degree 1) has capture time 1 when j cops play.

Modelling notes. Capture in the first round means that the cops can choose probe vertices
`p 0, ..., p (j - 1)` such that the vector of distances `(d(p i, v))_i` determines the robber's
vertex `v`, that is, such that the map sending a vertex to its distance vector is injective.
This is what `main` states. (At least one round is always needed on a tree with at least two
vertices, since nothing is known before the first probe, so capture time 1 amounts to this
one-round capture.) A tree is a `SimpleGraph` with `IsTree` on a finite vertex type, and
distances are `SimpleGraph.dist`. Only this lemma is formalized, not the capture time conjecture
(LCTC) posed in the paper.
-/

namespace OMA.S_arxiv_2105_09806

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (j : ℕ), 2 ≤ j → G.IsTree →
    (Finset.univ.filter (fun v : V => G.degree v = 1)).card = j →
    ∃ p : Fin j → V, Function.Injective (fun (v : V) (i : Fin j) => G.dist (p i) v) := by
  sorry

end OMA.S_arxiv_2105_09806
