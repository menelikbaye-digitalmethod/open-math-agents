import Mathlib

/-!
# Generalizing Autonne-Takagi factorization

Source: https://mathoverflow.net/questions/302741
Credit: @marcusbuffett
-/

namespace OMA.S_mo_302741

open scoped BigOperators

open Matrix Complex

/-- The ordinary Takagi factorization is equivalent to a factorization with
any prescribed determinant in the indicated subgroup, when a common scalar
phase on the diagonal is permitted. Taking determinants gives the displayed
restriction on that phase. -/
theorem main : ∀ (n k : ℕ), 0 < n → 0 < k →
    ∀ A : Matrix (Fin n) (Fin n) ℂ,
    (∃ (U : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ),
      Uᴴ * U = 1 ∧ (∀ i, 0 ≤ d i) ∧
      U * A * Uᵀ = diagonal (fun i => (d i : ℂ))) ↔
    (∀ ζ : ℂ, ζ ^ k = 1 →
      ∃ (W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (phase : ℂ),
        Wᴴ * W = 1 ∧ W.det = ζ ∧ (∀ i, 0 ≤ d i) ∧ ‖phase‖ = 1 ∧
        W * A * Wᵀ = phase • diagonal (fun i => (d i : ℂ)) ∧
        phase ^ n * (diagonal (fun i => (d i : ℂ))).det = ζ ^ 2 * A.det) := by
  sorry

end OMA.S_mo_302741
