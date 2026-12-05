import Mathlib

namespace OMA.S_mo_355376

open scoped Matrix.Norms.Frobenius

abbrev Coordinates (n : ℕ) := Fin n → ℝ

/-- The Hessian matrix records the second derivative on pairs of standard basis vectors. -/
noncomputable def hessianMatrix {n : ℕ} (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => B (Pi.single i 1) (Pi.single j 1)

/-- MathOverflow 355376 asks whether a quadratic-form lower bound on the Hessian forces
a lower bound on its Frobenius norm. The first and second derivatives are taken within
the given set, and the denominator ε is nonzero. -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (Coordinates n)) (u : Coordinates n → ℝ)
      (Du : Coordinates n → Coordinates n →L[ℝ] ℝ)
      (D₂u : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
      (K ε : ℝ), ε ≠ 0 →
      (∀ x ∈ Ω, HasFDerivWithinAt u (Du x) Ω x) →
      (∀ x ∈ Ω, HasFDerivWithinAt Du (D₂u x) Ω x) →
      (∀ x ∈ Ω, (hessianMatrix (D₂u x) + (Real.sqrt (1 + K ^ 2) / ε) • 1).PosSemidef) →
      ∀ x ∈ Ω, 1 ≤ ε * ‖hessianMatrix (D₂u x)‖ := by
  sorry

end OMA.S_mo_355376
