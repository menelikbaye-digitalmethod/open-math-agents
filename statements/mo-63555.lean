import Mathlib

/-! Source: https://mathoverflow.net/questions/63555 -/

open Matrix Finset

namespace OMA.S_mo_63555

def lower {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.BlockTriangular (OrderDual.toDual : Fin n → (Fin n)ᵒᵈ)

def applyUpdate {n : ℕ} (d z c : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => d i * M i j + z i * ∑ k ∈ Iio i, c k * M k j

/-- L and J are Cholesky factors before and after the downdate by vvᵀ.
One triangular solve gives z. The recurrence for c uses a running sum
of squares. Each application of the update uses one running sum per
column, so computing the new S takes quadratic arithmetic work. -/
theorem main : ∀ (n : ℕ) (L J D : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
    lower L → lower J → (∀ i, 0 < L i i) → (∀ i, 0 < J i i) →
    L * Lᵀ = J * Jᵀ + vecMulVec v v →
    let z := J⁻¹ *ᵥ v
    let d := fun i => L i i / J i i
    let S := L⁻¹ * D * (L⁻¹)ᵀ
    ∃ c : Fin n → ℝ,
      (∀ i, c i = z i * (1 - ∑ k ∈ Iio i, c k ^ 2) / d i) ∧
      J⁻¹ * D * (J⁻¹)ᵀ = (applyUpdate d z c (applyUpdate d z c S)ᵀ)ᵀ := by sorry

end OMA.S_mo_63555
