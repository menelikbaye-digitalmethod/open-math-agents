import Mathlib
open MeasureTheory Set

namespace OMA.S_mo_121134

/-- The denominator in MathOverflow 121134 can introduce a genuinely
nonintegrable pole: on the slice `(ω₀/c)²=1`, `ρ=0`, the bare kernel
`1/(1-k²)` is not Lebesgue-integrable across `k=1`. The actual oscillatory
numerator may cancel a pole for special parameters; this statement isolates
the denominator and does not evaluate the original double integral.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ¬ IntervalIntegrable (fun k : ℝ => 1/(1-k^2)) volume (1/2) (3/2) := by
  sorry

end OMA.S_mo_121134