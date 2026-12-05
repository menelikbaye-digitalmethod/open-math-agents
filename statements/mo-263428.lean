import Mathlib

/-!
The question asks for a Stirling-type approximation of the incomplete gamma function. This file
states Stirling's formula for the complete case n!: the ratio n! / (√(2n)·(n/e)ⁿ) tends to √π, that
is, n! ~ √(2πn)·(n/e)ⁿ.

Source: https://mathoverflow.net/questions/263428
-/

namespace OMA.S_mo_263428

/-- Stirling's formula: n! / (√(2n)·(n/e)ⁿ) → √π. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (n.factorial : ℝ) / (Real.sqrt (2 * n) * (n / Real.exp 1) ^ n))
      Filter.atTop (nhds (Real.sqrt Real.pi)) := by
  sorry

end OMA.S_mo_263428
