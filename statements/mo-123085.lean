import Mathlib

/-! Source: https://mathoverflow.net/questions/123085 -/

open Matrix

namespace OMA.S_mo_123085

/-- Write (D) for the diagonal matrix of standard deviations.
Ordinary eigenspaces of the correlation matrix correspond, under (v = Du),
to generalized eigenspaces of the covariance matrix with weight (D^2). -/
theorem main : ∀ (n : ℕ) (S R : Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ), (∀ i, 0 < d i) → (∀ i, S i i = d i ^ 2) →
    (∀ i j, R i j = S i j / (d i * d j)) →
    ∀ (l : ℝ) (u : Fin n → ℝ),
      (R *ᵥ (diagonal d *ᵥ u) = l • (diagonal d *ᵥ u)) ↔
      (S *ᵥ u = l • (diagonal (fun i => d i ^ 2) *ᵥ u)) := by sorry

end OMA.S_mo_123085
