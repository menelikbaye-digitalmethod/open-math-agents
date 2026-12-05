import Mathlib
/-! # Optimization over Spectral Laplacian in cycles and trees
https://mathoverflow.net/questions/132405

A minimization SDP, valid for the Laplacian of every finite simple graph.
Here `d` lists its eigenvalues in decreasing order, via orthogonal diagonalization.
-/
namespace OMA.S_mo_132405
open Matrix
open scoped BigOperators
theorem main : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin (n+1)), 0 < k.val → ∀ (d : Fin n → ℝ), Antitone d → ∀ (U : Matrix (Fin n) (Fin n) ℝ),
    U.transpose * U = 1 → U * U.transpose = 1 →
    G.lapMatrix ℝ = U * diagonal d * U.transpose →
    IsLeast {v : ℝ | ∃ (t : ℝ) (Z : Matrix (Fin n) (Fin n) ℝ),
      Z.PosSemidef ∧ (Z + t • (1 : Matrix (Fin n) (Fin n) ℝ) - G.lapMatrix ℝ).PosSemidef ∧
      v = k.val * t + Z.trace}
      (∑ i : Fin n, if i.val < k.val then d i else 0) := by sorry
end OMA.S_mo_132405
