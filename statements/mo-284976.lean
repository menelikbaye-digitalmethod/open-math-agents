import Mathlib

open Filter
open scoped BigOperators Topology

namespace OMA.S_mo_284976

/-- An infinite product of square roots for cosine. The sign factor extends
the formula from the interval where cosine is positive to the whole real line. -/
theorem main : ∀ x : ℝ,
    Tendsto
      (fun n : ℕ => (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ *
        ∏ k ∈ Finset.range n, (Real.sqrt (1 + (Real.sin x ^ 2) ^ (2 ^ k : ℕ)))⁻¹)
      atTop (𝓝 (Real.cos x)) := by
  sorry

end OMA.S_mo_284976
