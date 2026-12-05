import Mathlib

/-!
# Estimates for tensors using local coordinates
Source: https://mathoverflow.net/questions/362278

Pointwise in unitary normal coordinates, `R i j k` denotes the component
R_{i ī j k̄}, `v` the complex gradient components, and `h` the diagonal
complex Hessian. A component bound B (for instance the metric tensor norm
of the curvature) gives C = n B. We take real parts; the Hermitian
curvature contraction is real.
-/
namespace OMA.S_mo_362278

theorem main : ∀ (n : ℕ) (R : Fin n → Fin n → Fin n → ℂ) (v : Fin n → ℂ)
    (h : Fin n → ℝ), (∀ i, 0 < 1 + h i) → ∀ (B : ℝ), 0 ≤ B →
    (∀ i j k, ‖R i j k‖ ≤ B) →
    -((n : ℝ) * B) * (∑ j, ‖v j‖ ^ 2) * (∑ i, 1 / (1 + h i)) ≤
      ∑ i, (∑ j, ∑ k, (R i j k * v j * (starRingEnd ℂ) (v k)).re) / (1 + h i) := by
  sorry

end OMA.S_mo_362278
