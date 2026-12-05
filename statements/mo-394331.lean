import Mathlib

/-!
# Exterior Riesz potential constancy vs constant boundary distance

Source: https://mathoverflow.net/questions/394331
Credit: @CydeWeys

Let `α > 0`, `Ω ⊂ ℝ^N`, and `U ⊂ Ω`. Does
`∫_{ℝ^N \ Ω} |x - z|^{-N - α} dz = c` for all `x ∈ ∂U`
imply that `dist(x, ∂Ω)` is constant on `∂U`?

Formalisation choices:
* `ℝ^N` is `EuclideanSpace ℝ (Fin N)` with `N ≥ 1` (`[NeZero N]`).
* `Ω` and `U` are open subsets with `U.Nonempty` and `U ⊆ Ω`.
* Integrability on `Ωᶜ` is assumed for every `x ∈ ∂U` so the Bochner integral represents a
  convergent Lebesgue integral.
* `dist(x, ∂Ω)` is `Metric.infDist x (frontier Ω)`.
-/

namespace OMA.S_mo_394331

/-- Does constancy of the exterior Riesz potential on `∂U` imply constant distance to `∂Ω`? -/
theorem main : ∀ (N : ℕ) [NeZero N] (α : ℝ) (_ : 0 < α)
    (Ω U : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ),
    IsOpen Ω → IsOpen U → U.Nonempty → U ⊆ Ω →
    (∀ x ∈ frontier U, MeasureTheory.IntegrableOn (fun z => ‖x - z‖ ^ (-(N : ℝ) - α)) Ωᶜ) →
    (∀ x ∈ frontier U, (∫ z in Ωᶜ, ‖x - z‖ ^ (-(N : ℝ) - α)) = c) →
    ∃ d : ℝ, ∀ x ∈ frontier U, Metric.infDist x (frontier Ω) = d := by
  sorry

end OMA.S_mo_394331
