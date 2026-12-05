import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Exponential

/-!
# Exponential decay rate of a running-minimum barrier event

Source: https://mathoverflow.net/questions/468731 (Xiao)
Credit: @OriRune

The stated exponential decay is expressed as a strictly negative finite limit of
the logarithmic probability divided by the number of increments.
-/

namespace OMA.S_mo_468731

open Filter MeasureTheory ProbabilityTheory

def prefixSum {n : ℕ} (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin n, if i.val < k then x i else 0

/-- The standardized prefix sum stays at least `√n` at every time from 1 to n. -/
def barrierEvent (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ k : ℕ, 0 < k → k ≤ n →
    (k : ℝ) + Real.sqrt (k : ℝ) * Real.sqrt (n : ℝ) ≤ prefixSum x k}

noncomputable def barrierProbability (n : ℕ) : ℝ :=
  (Measure.pi fun _ : Fin n => expMeasure 1).real (barrierEvent n)

theorem main :
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun n : ℕ => Real.log (barrierProbability n) / (n : ℝ))
        atTop (nhds (-C)) := by
  sorry

end OMA.S_mo_468731
