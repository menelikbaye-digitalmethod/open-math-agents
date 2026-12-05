import Mathlib

/-!
The question asks about Ramanujan-like series for 1/π^m and their link to Dirichlet L-values. This
file states the simplest such link, Leibniz's series: L(1, χ₋₄) = Σ (−1)ⁱ / (2i + 1) = π/4.

Source: https://mathoverflow.net/questions/473746
-/

namespace OMA.S_mo_473746

open Filter Topology

/-- Leibniz's series for π/4. -/
theorem main : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, (-1 : ℝ) ^ i / (2 * i + 1)) atTop
    (𝓝 (Real.pi / 4)) := by
  sorry

end OMA.S_mo_473746
