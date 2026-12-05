import Mathlib

open Filter Topology

namespace OMA.S_mo_414280

private def divisorCount (n : ℕ) : ℕ := n.divisors.card

/-- The length counts the starting integer and stops at the first failed
comparison between consecutive divisor counts. -/
private noncomputable def runLength (r : ℕ → ℕ → Prop) (n : ℕ) : ℕ :=
  1 + sInf {k : ℕ | ¬ r (divisorCount (n + k)) (divisorCount (n + k + 1))}

private noncomputable def meanRun (r : ℕ → ℕ → Prop) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.range N, (runLength r (n + 1) : ℝ)) / N

/-- MathOverflow 414280, question 2. Do the average lengths of the strictly
increasing and strictly decreasing runs have the same limit? -/
theorem main :
    ∃ L : ℝ,
      Tendsto (meanRun (· < ·)) atTop (𝓝 L) ∧
      Tendsto (meanRun (· > ·)) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_414280
