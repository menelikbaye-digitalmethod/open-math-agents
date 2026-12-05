import Mathlib

namespace OMA.S_mo_149163

open scoped Matrix

/-- Spatial modes of the unnormalized spatial covariance. -/
def spatialModes {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Module.End.eigenspace (X * Xᵀ).mulVecLin μ

/-- Temporal modes of the unnormalized temporal covariance. -/
def temporalModes {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) :
    Submodule ℝ (Fin T → ℝ) :=
  Module.End.eigenspace (Xᵀ * X).mulVecLin μ

/-- Positive spatial and temporal modes have the same Euclidean geometry
under the normalized transpose-data map. The characteristic polynomial
factor accounts for the additional zero eigenvalues. -/
theorem main : ∀ (n T : ℕ) (X : Matrix (Fin n) (Fin T) ℝ), n ≤ T →
    (Xᵀ * X).charpoly = Polynomial.X ^ (T - n) * (X * Xᵀ).charpoly ∧
    ∀ μ : ℝ, 0 < μ →
      ∃ e : spatialModes X μ ≃ₗ[ℝ] temporalModes X μ,
        (∀ v, (e v).val = (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.val)) ∧
        (∀ w, (e.symm w).val = (Real.sqrt μ)⁻¹ • (X *ᵥ w.val)) ∧
        ∀ v w, dotProduct (e v).val (e w).val = dotProduct v.val w.val := by
  sorry

end OMA.S_mo_149163
