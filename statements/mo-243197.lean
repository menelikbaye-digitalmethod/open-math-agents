import Mathlib

namespace OMA.S_mo_243197

/-- Squared Euclidean norm `∑ j, ‖v j‖²` on `ℂⁿ`. -/
noncomputable def sqNormC {n : ℕ} (v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ‖v j‖ ^ 2

/-- Coordinate partial derivative of a vector-valued map `F : ℝᵐ → ℂⁿ`. -/
noncomputable def partialDerivC {m n : ℕ} (i : Fin m)
    (F : (Fin m → ℝ) → (Fin n → ℂ)) (x : Fin m → ℝ) : Fin n → ℂ :=
  fderiv ℝ F x (Pi.single i 1)

/-- Componentwise Laplacian `ΔF = ∑ i, ∂ᵢ² F` on `ℝᵐ → ℂⁿ`. -/
noncomputable def laplacianC {m n : ℕ}
    (F : (Fin m → ℝ) → (Fin n → ℂ)) (x : Fin m → ℝ) : Fin n → ℂ :=
  ∑ i : Fin m, partialDerivC i (partialDerivC i F) x

/-- Classical solution of the semi-linear vector Poisson equation
`-ΔF + ∑ i Aᵢ(x) ∂ᵢF + B(x) F + |F|² F = 0` on `ℝᵐ`. -/
def IsVectorPoissonSol {m n : ℕ}
    (A : Fin m → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (B : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (F : (Fin m → ℝ) → (Fin n → ℂ)) : Prop :=
  ContDiff ℝ 2 F ∧
  ∀ x : Fin m → ℝ,
    -(laplacianC F x) + (∑ i : Fin m, (A i x).mulVec (partialDerivC i F x)) +
      (B x).mulVec (F x) + (sqNormC (F x) : ℂ) • F x = 0

/-- MathOverflow #243197 (A priori `C⁰` estimates for a semi-linear vector Poisson equation):
Given `C²`, bounded, Hermitian-matrix-valued functions `A₁, ..., Aₘ, B : ℝᵐ → ℂⁿˣⁿ`, does there
exist an a priori constant `C` (depending only on `A` and `B`) such that every global `C²`
solution `F : ℝᵐ → ℂⁿ` of `-ΔF + ∑ᵢ Aᵢ(x) ∇ᵢF + B(x) F + |F|² F = 0` satisfies
`|F(x)|² ≤ C` for all `x ∈ ℝᵐ`? -/
theorem main :
    ∀ (m n : ℕ)
      (A : Fin m → (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ)
      (B : (Fin m → ℝ) → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j k, ContDiff ℝ 2 (fun x => A i x j k)) →
      (∀ j k, ContDiff ℝ 2 (fun x => B x j k)) →
      (∀ i x, (A i x).IsHermitian) →
      (∀ x, (B x).IsHermitian) →
      (∃ M_A : ℝ, ∀ i x j k, ‖A i x j k‖ ≤ M_A) →
      (∃ M_B : ℝ, ∀ x j k, ‖B x j k‖ ≤ M_B) →
      ∃ C : ℝ, ∀ F : (Fin m → ℝ) → (Fin n → ℂ),
        IsVectorPoissonSol A B F →
        ∀ x : Fin m → ℝ, sqNormC (F x) ≤ C := by
  sorry

end OMA.S_mo_243197
