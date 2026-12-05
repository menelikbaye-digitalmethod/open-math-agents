import Mathlib

/-!
The question asks about transformations of Ramanujan's series for 1/π. This file states the
classical product for π that such formulas refine, Wallis's product:
∏ (2i + 2)/(2i + 1) · (2i + 2)/(2i + 3) = π/2.

Source: https://mathoverflow.net/questions/446778
-/

namespace OMA.S_mo_446778

open Filter Topology

/-- Wallis's product for π/2. -/
theorem main : Tendsto (fun k : ℕ => ∏ i ∈ Finset.range k,
    ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) atTop (𝓝 (Real.pi / 2)) := by
  sorry

end OMA.S_mo_446778
