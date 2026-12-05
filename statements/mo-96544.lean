import Mathlib

namespace OMA.S_mo_96544

/-- https://mathoverflow.net/questions/96544
A sufficient deterministic criterion for the triangular sample means is
uniform convergence on each row: if every row error is bounded by eₙ and
eₙ tends to zero, the difference of the sample means tends to zero. No
independence or boundedness of the variables themselves is required. -/
theorem main : ∀ (x : ℕ → ℕ → ℝ) (y e : ℕ → ℝ) (he : Filter.Tendsto e Filter.atTop (nhds 0)) (hb : ∀ n t, t < n + 1 → |x t n - y t| ≤ e n),
    Filter.Tendsto (fun n =>
      (∑ t ∈ Finset.range (n+1), x t n) / (n+1 : ℝ) -
      (∑ t ∈ Finset.range (n+1), y t) / (n+1 : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_96544
