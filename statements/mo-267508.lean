import Mathlib

/-! When a PDE add a Laplacian term
Source: https://mathoverflow.net/questions/267508 -/

namespace OMA.S_mo_267508

open Filter
open scoped Topology

/-- The high spatial frequency interpretation of Laplacian dominance. For a constant
coefficient PDE with spatial part `c Δ + b ⋅ ∇ + a`, use the convention that a
plane wave has frequency `ξ` and that differentiation multiplies by `i ξ`.
The real-linear map `L` represents the first-order symbol `ξ ↦ i (b ⋅ ξ)`,
including complex coefficients. This applies in particular to the spatial part
of an advection–diffusion–reaction equation. Frequencies are in Euclidean `n`-space. -/
theorem main : ∀ (n : ℕ) (a c : ℂ) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ),
    c ≠ 0 →
    Tendsto (fun ξ => ‖(a + L ξ) / (-c * (↑(‖ξ‖ ^ 2 : ℝ) : ℂ))‖)
      (comap (fun ξ : EuclideanSpace ℝ (Fin n) => ‖ξ‖) atTop) (𝓝 0) := by
  sorry

end OMA.S_mo_267508
