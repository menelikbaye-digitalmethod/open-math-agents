import Mathlib

namespace OMA.S_oeis_a070318

/-- The running maximum of the proper-divisor sums through n, with value 0 at n=0. -/
def running (n : ℕ) : ℕ := (Finset.range (n+1)).sup (fun k => ∑ d ∈ k.properDivisors, d)

/-- Includes a zero term at index 0. -/
noncomputable def total (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n+1), (running k : ℝ)

/-- Eldar's conjecture that the normalized limit exists and begins with the decimal digit 7. -/
def Statement : Prop := ∃ C : ℝ, 7/10 ≤ C ∧ C < 8/10 ∧
  Filter.Tendsto (fun n : ℕ => total n / ((n : ℝ)^2 * Real.log (Real.log n))) Filter.atTop (nhds C)

theorem main : Statement := by sorry

end OMA.S_oeis_a070318
