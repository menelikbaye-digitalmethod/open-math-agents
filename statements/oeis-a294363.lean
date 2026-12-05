import Mathlib

namespace OMA.S_oeis_a294363

open Finset Filter

/-- Coefficients of the m-th power of the ordinary divisor-count series. -/
def powerCoeff : ℕ → ℕ → ℝ
  | 0, n => if n=0 then 1 else 0
  | m+1, n => ∑ k ∈ range (n+1), (n-k).divisors.card * powerCoeff m k

/-- The coefficients of the exponential of the divisor-count series.
The series being exponentiated has zero constant term. -/
noncomputable def ordinary (n : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), powerCoeff m n / (m.factorial : ℝ)

/-- A294363 is the corresponding exponential generating sequence. -/
noncomputable def a (n : ℕ) : ℝ := n.factorial * ordinary n

def Statement : Prop := Tendsto (fun n : ℕ =>
  Real.log (a n / n.factorial) / Real.sqrt (2*n*Real.log n)) atTop (nhds 1)

theorem main : Statement := by sorry

end OMA.S_oeis_a294363
