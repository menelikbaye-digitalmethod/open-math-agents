import Mathlib

/-!
# Nullity of a graph with a pendant edge

Source: https://mathoverflow.net/questions/289486

Let `G` be a finite simple graph with a vertex `v` of degree `1`, adjacent to `u`. Let `G₂` be the
induced subgraph of `G` on the vertices other than `u` and `v`. Then the nullity of `G` (the
multiplicity of the eigenvalue `0` of its adjacency matrix, which is symmetric, so this is the
dimension of the kernel) equals the nullity of `G₂`.

The adjacency matrix of `G₂` is the submatrix of the adjacency matrix of `G` on the vertices
other than `u` and `v`.
-/

namespace OMA.S_mo_289486

theorem main :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V),
      G.neighborFinset v = {u} →
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.adjMatrix ℝ))) =
          Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
            ((G.adjMatrix ℝ).submatrix (fun w : {w : V // w ≠ v ∧ w ≠ u} => w.1)
              (fun w : {w : V // w ≠ v ∧ w ≠ u} => w.1)))) := by
  sorry

end OMA.S_mo_289486
