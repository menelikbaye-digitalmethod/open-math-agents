import Mathlib

namespace OMA.S_mo_65973

open scoped BigOperators

/-- Lower endpoint of the Wilson score confidence interval with continuity correction
(Newcombe 1998, Method 4) for sample size `n`, observed successes `k`, and critical
value `z > 0`. -/
noncomputable def wilsonCCLower (n k : ℕ) (z : ℝ) : ℝ :=
  if k = 0 then 0
  else
    let phat : ℝ := (k : ℝ) / (n : ℝ)
    max 0 ((2 * (k : ℝ) + z ^ 2 - 1 -
      z * Real.sqrt (z ^ 2 - 2 - 1 / (n : ℝ) +
        4 * phat * ((n : ℝ) * (1 - phat) + 1))) / (2 * ((n : ℝ) + z ^ 2)))

/-- Upper endpoint of the Wilson score confidence interval with continuity correction
(Newcombe 1998, Method 4) for sample size `n`, observed successes `k`, and critical
value `z > 0`. -/
noncomputable def wilsonCCUpper (n k : ℕ) (z : ℝ) : ℝ :=
  if k = n then 1
  else
    let phat : ℝ := (k : ℝ) / (n : ℝ)
    min 1 ((2 * (k : ℝ) + z ^ 2 + 1 +
      z * Real.sqrt (z ^ 2 + 2 - 1 / (n : ℝ) +
        4 * phat * ((n : ℝ) * (1 - phat) - 1))) / (2 * ((n : ℝ) + z ^ 2)))

/-- Nominal two-sided normal confidence level `2 * Φ(z) - 1` associated with critical
value `z > 0`. -/
noncomputable def nominalConfidence (z : ℝ) : ℝ :=
  ∫ t in (-z)..z, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2)

/-- Actual binomial coverage probability of the continuity-corrected Wilson score
interval at true proportion `p ∈ (0, 1)`. -/
noncomputable def wilsonCCCoverage (n : ℕ) (z p : ℝ) : ℝ := by
  classical
  exact ∑ k ∈ (Finset.range (n + 1)).filter
    (fun k => wilsonCCLower n k z ≤ p ∧ p ≤ wilsonCCUpper n k z),
    (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Claim that the Wilson score confidence interval with continuity correction is
strictly conservative: for every sample size `n ≥ 1`, critical value `z > 0`, and
proportion `p ∈ (0, 1)`, its actual coverage probability is at least its nominal
confidence level. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (z : ℝ), 0 < z →
    ∀ (p : ℝ), 0 < p → p < 1 →
      nominalConfidence z ≤ wilsonCCCoverage n z p := by
  sorry

end OMA.S_mo_65973
