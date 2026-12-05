import Mathlib

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2608_24930

noncomputable def upperEndpoint (C x : ℝ) : ℝ :=
  x + C * Real.sqrt x * (Real.log x) ^ 2

noncomputable def windowSum (C x : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ (Finset.range (⌊upperEndpoint C x⌋₊ + 1)).filter
    (fun n : ℕ => 2 ≤ n ∧ ¬ n.Prime ∧ x ≤ (n : ℝ)),
    (n.minFac : ℝ) / (n : ℝ)

/-- Conjecture 1.8 on the uniform asymptotic for the least-prime-factor window sum. -/
theorem main :
    ∀ C : ℝ, 0 < C →
      Tendsto (windowSum C) atTop (nhds (4 * C)) := by
  sorry

end OMA.S_arxiv_2608_24930
