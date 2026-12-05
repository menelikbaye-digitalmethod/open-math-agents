import Mathlib

namespace OMA.S_arxiv_2312_15956

open Filter
open scoped Topology

/-- The two endpoint functions describe a multigraph with m labelled edges
on v vertices. Distinct edge labels may have the same endpoints. -/
private def hasRainbowCopy {v m k n : ℕ} (left right : Fin m → Fin v)
    (G : Fin k → SimpleGraph (Fin n)) : Prop :=
  ∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
    ∀ e, (G (color e)).Adj (place (left e)) (place (right e))

/-- The greatest simultaneous lower bound on the sizes of the color graphs.
This equals the maximum, over rainbow-free systems, of the minimum size
of a color graph. -/
private noncomputable def rainbowExtremal {v m : ℕ} (left right : Fin m → Fin v)
    (k n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
    ¬ hasRainbowCopy left right G ∧ ∀ i, d ≤ (G i).edgeSet.ncard}

/-- The conjecture in Section 1.1 of https://arxiv.org/abs/2312.15956.
For every loopless multigraph with an edge and every positive number of
colors, the rainbow Turán density is algebraic over the rationals. -/
theorem main :
    ∀ {v m : ℕ} (left right : Fin m → Fin v),
      0 < m → (∀ e, left e ≠ right e) →
      ∀ k : ℕ, 0 < k →
        ∃ density : ℝ, IsAlgebraic ℚ density ∧
          Tendsto (fun n : ℕ => (rainbowExtremal left right k n : ℝ) / n.choose 2)
            atTop (𝓝 density) := by
  sorry

end OMA.S_arxiv_2312_15956
