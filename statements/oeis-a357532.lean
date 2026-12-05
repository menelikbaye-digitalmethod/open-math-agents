import Mathlib

namespace OMA.S_oeis_a357532

/-- Manyama's factorial sum; each quotient is an integer. -/
noncomputable def a (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n/3+1), ((n-2*k).factorial : ℝ) / (n-3*k).factorial

noncomputable def normal (n : ℕ) : ℝ :=
  (n:ℝ)^((n:ℝ)/3+1/2) / ((3:ℝ)^((n:ℝ)/3) *
    Real.exp ((n:ℝ)/3 - ((n:ℝ)/3)^(2/3:ℝ) - (2/9)*((n:ℝ)/3)^(1/3:ℝ)))

noncomputable def constant : ℝ := Real.exp (4/81) * Real.sqrt (2*Real.pi)/(3*Real.sqrt 3)

open Filter in
def Statement : Prop := Tendsto (fun n => a n / normal n) atTop (nhds constant)

theorem main : Statement := by sorry
end OMA.S_oeis_a357532
