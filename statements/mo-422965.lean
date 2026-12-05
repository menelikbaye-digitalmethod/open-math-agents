import Mathlib

/-!
# Proving some properties of the Landweber–Fridman iterates

Source: https://mathoverflow.net/questions/422965
Credit: @faddat

The question: let `B` be a real symmetric positive definite `n × n` matrix, let
`‖z‖_B ^ 2 = zᵀ B z`, and let `μ_min`, `μ_max` be the smallest and the largest eigenvalue of `B`.
The first item asked is:

  Show that `μ_min ^ (1/2) * ‖z‖ ≤ ‖z‖_B ≤ μ_max ^ (1/2) * ‖z‖` for all `z ∈ ℝ^n`, where `‖·‖` is
  the standard Euclidean norm.

Formalisation choices.
* `B.PosDef` over `ℝ` means `B` is symmetric (Hermitian) and positive definite.
* The eigenvalues of `B` are Mathlib's `Matrix.IsHermitian.eigenvalues` (the `n` real eigenvalues
  with multiplicity, indexed by `Fin n`). `μ_min` is the eigenvalue at an index `i_min` at which
  the eigenvalue family is minimal, and `μ_max` the one at an index `i_max` at which it is maximal.
* The Euclidean norm of `z` is written `√(z ⬝ᵥ z)` and `‖z‖_B` is written `√(z ⬝ᵥ B *ᵥ z)`.
-/

namespace OMA.S_mo_422965

/-- For symmetric positive definite `B`: `√μ_min * ‖z‖ ≤ ‖z‖_B ≤ √μ_max * ‖z‖`. -/
theorem main : ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosDef) (i_min i_max : Fin n),
    (∀ j, hB.isHermitian.eigenvalues i_min ≤ hB.isHermitian.eigenvalues j) →
    (∀ j, hB.isHermitian.eigenvalues j ≤ hB.isHermitian.eigenvalues i_max) →
    ∀ z : Fin n → ℝ,
      Real.sqrt (hB.isHermitian.eigenvalues i_min) * Real.sqrt (z ⬝ᵥ z)
          ≤ Real.sqrt (z ⬝ᵥ B.mulVec z) ∧
        Real.sqrt (z ⬝ᵥ B.mulVec z)
          ≤ Real.sqrt (hB.isHermitian.eigenvalues i_max) * Real.sqrt (z ⬝ᵥ z) := by
  sorry

end OMA.S_mo_422965
