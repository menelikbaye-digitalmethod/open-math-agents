import Mathlib

/-!
The question asks what the median eigenvalue of a graph Laplacian means. This file states the
basic spectral fact such questions start from: the Laplacian matrix of a finite simple graph is
positive semidefinite, so all its eigenvalues are nonnegative.

Source: https://mathoverflow.net/questions/184984
-/

namespace OMA.S_mo_184984

/-- The graph Laplacian is positive semidefinite. -/
theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (G.lapMatrix ℝ).PosSemidef := by
  sorry

end OMA.S_mo_184984
