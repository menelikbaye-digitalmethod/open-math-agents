import Mathlib

/-!
The question asks about Laplacians in spectral decompositions of graphs, where eigenvectors of small
eigenvalues reveal sparse cuts. This file states the classical fact at the bottom of that picture: a
real vector is in the kernel of the Laplacian of a finite graph exactly when it is constant on each
connected component.

Source: https://mathoverflow.net/questions/29586
-/

namespace OMA.S_mo_29586

open Matrix

/-- The kernel of the graph Laplacian is the functions constant on components. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V → ℝ), G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ i j : V, G.Reachable i j → x i = x j := by
  sorry

end OMA.S_mo_29586
