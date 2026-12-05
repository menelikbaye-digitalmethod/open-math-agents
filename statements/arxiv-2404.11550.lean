import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order

namespace OMA.S_arxiv_2404_11550

open Filter
open scoped Asymptotics Topology BigOperators

/-- Equation (30). Absolute convergence to the right of α controls the Dirichlet
coefficients and their absolute partial sums. For a negative exponent the
partial sums are bounded, so the partial-sum exponent is truncated at zero. -/
theorem main : ∀ (A : ℕ → ℂ) (α : ℝ),
    (∀ β : ℝ, α < β → Summable (fun m : ℕ => ‖A m‖ / ((m : ℝ) + 1) ^ β)) →
    ∀ ε : ℝ, 0 < ε →
      (fun m : ℕ => ‖A m‖) =o[atTop] (fun m : ℕ => ((m : ℝ) + 1) ^ (α + ε)) ∧
      (fun N : ℕ => ∑ m ∈ Finset.range N, ‖A m‖) =O[atTop]
        (fun N : ℕ => ((N : ℝ) + 1) ^ max 0 (α + ε)) := by
  sorry

end OMA.S_arxiv_2404_11550
