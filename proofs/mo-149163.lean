import OMAStatements.S_mo_149163
import Mathlib

/-!
MathOverflow 149163. The characteristic polynomial identity is Mathlib's
`Matrix.charpoly_mul_comm_of_le` for the rectangular pair `(Xᵀ, X)`. For `μ > 0`, if
`X Xᵀ v = μ v` then `Xᵀ X (Xᵀ v) = Xᵀ (X Xᵀ v) = μ Xᵀ v`, and symmetrically; the maps
`v ↦ μ^(-1/2) Xᵀ v` and `w ↦ μ^(-1/2) X w` between the two eigenspaces are inverse to each other
because `μ^(-1/2) μ^(-1/2) μ = 1`, and
`(Xᵀ v) ⬝ (Xᵀ w) = v ⬝ (X Xᵀ w) = μ (v ⬝ w)` gives the isometry.
-/

namespace OMA.MO149163

open OMA.S_mo_149163 Matrix

lemma mem_spatial {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) (v : Fin n → ℝ) :
    v ∈ spatialModes X μ ↔ (X * Xᵀ) *ᵥ v = μ • v := by
  unfold spatialModes
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

lemma mem_temporal {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) (w : Fin T → ℝ) :
    w ∈ temporalModes X μ ↔ (Xᵀ * X) *ᵥ w = μ • w := by
  unfold temporalModes
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

end OMA.MO149163

open OMA.S_mo_149163 OMA.MO149163 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_149163.main := by
  intro n T X hnT
  constructor
  · have h := Matrix.charpoly_mul_comm_of_le Xᵀ X (by simpa using hnT)
    simpa using h
  · intro μ hμ
    have hs : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
    have hinv : (Real.sqrt μ)⁻¹ * (Real.sqrt μ)⁻¹ * μ = 1 := by
      rw [← mul_inv, hs]
      exact inv_mul_cancel₀ hμ.ne'
    have key1 : ∀ v : Fin n → ℝ, (X * Xᵀ) *ᵥ v = μ • v →
        (Xᵀ * X) *ᵥ (Xᵀ *ᵥ v) = μ • (Xᵀ *ᵥ v) := by
      intro v hv
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]
    have key2 : ∀ w : Fin T → ℝ, (Xᵀ * X) *ᵥ w = μ • w →
        (X * Xᵀ) *ᵥ (X *ᵥ w) = μ • (X *ᵥ w) := by
      intro w hw
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]
    let F : (Fin n → ℝ) →ₗ[ℝ] (Fin T → ℝ) := (Real.sqrt μ)⁻¹ • Xᵀ.mulVecLin
    let G : (Fin T → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Real.sqrt μ)⁻¹ • X.mulVecLin
    have hF : ∀ v ∈ spatialModes X μ, F v ∈ temporalModes X μ := by
      intro v hv
      rw [mem_temporal]
      rw [mem_spatial] at hv
      show (Xᵀ * X) *ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v)) = μ • ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v))
      rw [Matrix.mulVec_smul, key1 v hv, smul_comm]
    have hG : ∀ w ∈ temporalModes X μ, G w ∈ spatialModes X μ := by
      intro w hw
      rw [mem_spatial]
      rw [mem_temporal] at hw
      show (X * Xᵀ) *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ w)) = μ • ((Real.sqrt μ)⁻¹ • (X *ᵥ w))
      rw [Matrix.mulVec_smul, key2 w hw, smul_comm]
    have hGF : ∀ v : Fin n → ℝ, (X * Xᵀ) *ᵥ v = μ • v → G (F v) = v := by
      intro v hv
      show (Real.sqrt μ)⁻¹ • (X *ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v))) = v
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hv, smul_smul, smul_smul, hinv, one_smul]
    have hFG : ∀ w : Fin T → ℝ, (Xᵀ * X) *ᵥ w = μ • w → F (G w) = w := by
      intro w hw
      show (Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ ((Real.sqrt μ)⁻¹ • (X *ᵥ w))) = w
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hw, smul_smul, smul_smul, hinv, one_smul]
    refine ⟨LinearEquiv.ofLinear (F.restrict hF) (G.restrict hG) ?_ ?_, ?_, ?_, ?_⟩
    · apply LinearMap.ext
      intro w
      apply Subtype.ext
      exact hFG w.1 ((mem_temporal X μ w.1).mp w.2)
    · apply LinearMap.ext
      intro v
      apply Subtype.ext
      exact hGF v.1 ((mem_spatial X μ v.1).mp v.2)
    · intro v
      rfl
    · intro w
      rfl
    · intro v w
      show ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ v.1)) ⬝ᵥ ((Real.sqrt μ)⁻¹ • (Xᵀ *ᵥ w.1)) = v.1 ⬝ᵥ w.1
      have hw := (mem_spatial X μ w.1).mp w.2
      rw [smul_dotProduct, dotProduct_smul, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, hw, dotProduct_smul]
      simp only [smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, hinv, one_mul]
