import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Logic.Function.Iterate
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2510_11723

open Filter
open scoped Topology

/-- For positive q, this integer formula is the ceiling of p*x/q. -/
def ceilStep (p q x : ℕ) : ℕ :=
  (p * x + (q - 1)) / q

def visits (p q x k N : ℕ) (residue : Fin (q ^ k)) : ℕ :=
  ((Finset.range N).filter (fun j => (ceilStep p q)^[j] x % (q ^ k) = residue.val)).card

/-- Conjecture 1.6, the residue-distribution formulation of normality. -/
theorem main :
    ∀ (p q x : ℕ), 0 < q → q < p → p.Coprime q → 0 < x →
      ∀ (k : ℕ) (residue : Fin (q ^ k)),
        Tendsto (fun N : ℕ => (visits p q x k N residue : ℝ) / (N : ℝ))
          atTop (𝓝 (1 / ((q ^ k : ℕ) : ℝ))) := by
  sorry

end OMA.S_arxiv_2510_11723
