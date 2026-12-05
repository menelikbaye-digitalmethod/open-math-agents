import Mathlib

/-!
# Conway's 99-graph problem

Source: https://math.stackexchange.com/questions/4740065/five-new-results-on-conways-99-graph-problem
Credit: @CrimsonSithria

Conway's 99-graph problem asks whether there exists an undirected graph with 99
vertices in which each two adjacent vertices have exactly one common neighbor, and in
which each two non-adjacent vertices have exactly two common neighbors. Equivalently,
every edge is part of a unique triangle and every non-adjacent pair is one of the two
diagonals of a unique 4-cycle. John Horton Conway offered a $1000 prize for its
solution; the problem is open.

Formalisation choices, following the canonical treatment in google-deepmind's
formal-conjectures (`FormalConjectures/Wikipedia/Conway99Graph.lean`):

* The positive existential form is used, as is standard for yes-no existence questions
  whose answer is unknown in either direction.
* "Each two adjacent vertices have exactly one common neighbor" is Mathlib's
  `SimpleGraph.LocallyLinear`: the triangles of the graph are edge-disjoint and every
  edge lies in some triangle.
* The strong regularity parameters `(99, 14, 1, 2)` are not hypotheses: 14-regularity
  is a consequence of the two stated conditions, so they are omitted, matching the
  source phrasing exactly.
-/

namespace OMA.S_mse_4740065

open SimpleGraph

/-- Each two non-adjacent vertices have exactly two common neighbors. -/
def NonEdgesAreDiagonals (G : SimpleGraph (Fin 99)) : Prop :=
  Pairwise fun i j => ¬ G.Adj i j → (G.neighborSet i ∩ G.neighborSet j).ncard = 2

/-- Conway's 99-graph problem: there exists a graph on 99 vertices in which every edge
belongs to a unique triangle and every two non-adjacent vertices have exactly two
common neighbors. -/
theorem main : ∃ G : SimpleGraph (Fin 99), G.LocallyLinear ∧ NonEdgesAreDiagonals G := by
  sorry

end OMA.S_mse_4740065
