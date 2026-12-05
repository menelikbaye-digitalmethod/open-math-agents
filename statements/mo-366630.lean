import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/366630

An upper bound on the number of closed trails alone gives no universal
upper bound on adjacency eigenvalues. For every positive integer n a
finite graph has eigenvalue n and no closed trail of positive length.
-/

namespace OMA.S_mo_366630

theorem main :
    ∀ n : ℕ, 0 < n → ∃ (G : SimpleGraph (Fin (n * n + 1))) (d : DecidableRel G.Adj),
      (∀ v (w : G.Walk v v), w.IsTrail → w.length = 0) ∧
      ∃ f : Fin (n * n + 1) → ℝ, f ≠ 0 ∧
        (G.adjMatrix ℝ).mulVec f = (n : ℝ) • f := by
  sorry

end OMA.S_mo_366630
