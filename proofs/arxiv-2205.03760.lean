import OMAStatements.S_arxiv_2205_03760
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_03760.main := by
  intro m n S γ hγ Q A B
  have hA : A.PosDef := by
    have h1 : (Sᵀ * S).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self S
    have h2 : (γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
    have := h2.add_posSemidef h1
    simpa [A, add_comm] using this
  have hB : B.PosDef := by
    have h1 : (S * Sᵀ).PosSemidef := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.posSemidef_conjTranspose_mul_self Sᵀ
    have h2 : (γ • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef := Matrix.PosDef.one.smul hγ
    have := h2.add_posSemidef h1
    simpa [B, Q, add_comm] using this
  have uA : IsUnit A := hA.isUnit
  have uB : IsUnit B := hB.isUnit
  have dA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp uA
  have dB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp uB
  have key : Sᵀ * B = A * Sᵀ := by
    simp only [A, B, Q, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have h3 : Sᵀ * B⁻¹ = A⁻¹ * Sᵀ := by
    calc Sᵀ * B⁻¹ = A⁻¹ * (A * Sᵀ) * B⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ dA, Matrix.one_mul]
      _ = A⁻¹ * (Sᵀ * B) * B⁻¹ := by rw [key]
      _ = A⁻¹ * Sᵀ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ dB, Matrix.mul_one]
  refine ⟨⟨Matrix.mulVec_injective_iff_isUnit.mpr uA, Matrix.mulVec_surjective_iff_isUnit.mpr uA⟩,
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr uB, Matrix.mulVec_surjective_iff_isUnit.mpr uB⟩, h3, ?_, ?_⟩
  · intro c
    rw [← h3, ← Matrix.mulVec_mulVec]
    funext j
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  · have e : S * A⁻¹ * Sᵀ = 1 - γ • B⁻¹ := by
      calc S * A⁻¹ * Sᵀ = S * (Sᵀ * B⁻¹) := by rw [Matrix.mul_assoc, h3]
        _ = (B - γ • (1 : Matrix (Fin m) (Fin m) ℝ)) * B⁻¹ := by
            rw [← Matrix.mul_assoc]; simp [B, Q]
        _ = 1 - γ • B⁻¹ := by
            rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ dB, Matrix.smul_mul, Matrix.one_mul]
    rw [e]; abel
