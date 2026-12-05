import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace OMA.S_arxiv_2506_01739

open Filter
open scoped Topology

def AvoidsEightInTen {n : ℕ} (edges : Finset (Finset (Fin n))) : Prop :=
  ∀ chosen ⊆ edges, chosen.card = 8 →
    10 < (chosen.biUnion (fun e => e)).card

/-- The largest number of edges in a simple 3-uniform hypergraph on
n vertices with no eight distinct edges supported on at most ten vertices. -/
noncomputable def extremalCount (n : ℕ) : ℕ :=
  sSup {m | ∃ edges : Finset (Finset (Fin n)),
    (∀ e ∈ edges, e.card = 3) ∧ AvoidsEightInTen edges ∧ edges.card = m}

/-- Conjecture 1.3, the sharp quadratic constant for uniformity three. -/
theorem main :
    Tendsto (fun n : ℕ => (extremalCount n : ℝ) / (n : ℝ) ^ 2)
      atTop (𝓝 (3 / 16 : ℝ)) := by
  sorry

end OMA.S_arxiv_2506_01739
