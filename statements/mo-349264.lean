import Mathlib

/-!
# Maximizing the total number of shortest paths in a complete graph

Source: https://mathoverflow.net/questions/349264

The second question asks how to weight the edges of a complete graph to maximize
the sum of the numbers of shortest paths over all unordered vertex pairs.
The proposed assignment puts the vertices at consecutive points on a line
and uses their distances as the edge weights.

Formalization notes:
* The vertices are `Fin n`. An edge is an unordered pair, with a positive real
  weight whenever its endpoints are distinct.
* Paths are Mathlib walks with no repeated vertices. A path is counted in the
  direction from the smaller endpoint to the larger endpoint, once per unordered
  pair. For positive weights, a shortest walk between distinct endpoints is a
  path, since deleting any repeated-vertex segment strictly decreases its length.
* The cardinality of the subtype of all such shortest paths is the sum in the
  question. The subtype is finite because the walks visited no vertex twice.
* The first question concerns a prescribed family of disjoint endpoint pairs.
  The statement here addresses the all-pairs question.
-/

namespace OMA.S_mo_349264

open SimpleGraph

abbrev EdgeWeights (n : ℕ) := Sym2 (Fin n) → ℝ

def PositiveWeights {n : ℕ} (w : EdgeWeights n) : Prop :=
  ∀ u v : Fin n, u ≠ v → 0 < w s(u, v)

noncomputable def walkCost {n : ℕ} (w : EdgeWeights n) {u v : Fin n}
    (p : (completeGraph (Fin n)).Walk u v) : ℝ :=
  (p.edges.map w).sum

def IsShortest {n : ℕ} (w : EdgeWeights n) {u v : Fin n}
    (p : (completeGraph (Fin n)).Walk u v) : Prop :=
  ∀ q : (completeGraph (Fin n)).Walk u v, walkCost w p ≤ walkCost w q

def ShortestPaths (n : ℕ) (w : EdgeWeights n) :=
  {p : Σ u v : Fin n, (completeGraph (Fin n)).Walk u v //
    p.1 < p.2.1 ∧ p.2.2.IsPath ∧ IsShortest w p.2.2}

noncomputable def lineWeights (n : ℕ) : EdgeWeights n :=
  Sym2.lift ⟨fun u v : Fin n => |(u.val : ℝ) - v.val|, fun _ _ => abs_sub_comm _ _⟩

theorem main : ∀ n : ℕ, PositiveWeights (lineWeights n) ∧
    ∀ w : EdgeWeights n, PositiveWeights w →
      Cardinal.mk (ShortestPaths n w) ≤ Cardinal.mk (ShortestPaths n (lineWeights n)) := by
  sorry

end OMA.S_mo_349264
