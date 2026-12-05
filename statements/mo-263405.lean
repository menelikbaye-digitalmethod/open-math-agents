import Mathlib

/-! # Integration of Weyl operators multiplied by quasifree state over a symplectic space
https://mathoverflow.net/questions/263405

In finite dimensions, a Weyl family with a nondegenerate symplectic commutator
cannot be Bochner-integrated after multiplication by a nowhere-vanishing Gaussian:
the integrand is not strongly measurable. -/
namespace OMA.S_mo_263405
open MeasureTheory
abbrev H (n : ℕ) := EuclideanSpace ℝ (Fin (2*n))
theorem main : ∀ (n : ℕ) (_ : 0 < n) (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    (σ : H n →ₗ[ℝ] H n →ₗ[ℝ] ℝ) (_ : ∀ x, σ x x = 0)
    (_ : ∀ x ≠ 0, ∃ k, σ k x ≠ 0) (W : H n → A) (_ : ∀ x, ‖W x‖ = 1)
    (conjW : H n → A ≃ₗᵢ[ℂ] A)
    (_ : ∀ k x, conjW k (W x) = Complex.exp ((σ k x : ℂ) * Complex.I) • W x),
    ¬ Integrable (fun x => (Real.exp (-‖x‖^2 / 2) : ℂ) • W x) := by sorry
end OMA.S_mo_263405
