import OMAStatements.S_mo_288100

open Matrix OMA.S_mo_288100
open scoped Matrix Matrix.Norms.Operator

namespace OMA.GLSProof

variable {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (S : Matrix (Fin n) (Fin n) ℝ)

private theorem leftFit (h : IsUnit (gram A S).det) : fit A S * A = 1 := by
  rw [fit, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ h

private theorem orth (h : IsUnit (gram A S).det) : Aᵀ * residualPrecision A S = 0 := by
  unfold residualPrecision
  rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc]
  change Aᵀ * S⁻¹ - gram A S * ((gram A S)⁻¹ * (Aᵀ * S⁻¹)) = 0
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h, Matrix.one_mul, sub_self]

private theorem fitCov (hs : IsUnit S.det) : fit A S * S = (gram A S)⁻¹ * Aᵀ := by
  simp [fit, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hs]

private theorem pDesign (h : IsUnit (gram A S).det) : residualPrecision A S * A = 0 := by
  unfold residualPrecision
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, leftFit A S h,
    Matrix.mul_one, sub_self, Matrix.mul_zero]

private theorem pCovVec (hs : IsUnit S.det) (z : Fin n → ℝ) (hz : Aᵀ *ᵥ z = 0) :
    residualPrecision A S *ᵥ (S *ᵥ z) = z := by
  have zeroFit : fit A S *ᵥ (S *ᵥ z) = 0 := by
    rw [Matrix.mulVec_mulVec, fitCov A S hs, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  unfold residualPrecision
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    zeroFit, Matrix.mulVec_zero, sub_zero, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hs,
    Matrix.one_mulVec]

end OMA.GLSProof

theorem OMA.solution : type_of% @OMA.S_mo_288100.main := by
  classical
  intro n p A S E y hs hs' hg hg'
  dsimp only
  have u := (Matrix.isUnit_iff_isUnit_det S).mp hs.isUnit
  have u' := (Matrix.isUnit_iff_isUnit_det (S + E)).mp hs'.isUnit
  let T := fit A S
  let P := residualPrecision A S
  let b := fit A (S + E) *ᵥ y
  let z := residualPrecision A (S + E) *ᵥ y
  have normal : Aᵀ *ᵥ z = 0 := by
    dsimp only [z]
    rw [Matrix.mulVec_mulVec, OMA.GLSProof.orth A (S+E) hg', Matrix.zero_mulVec]
  have splitY : y = A *ᵥ b + S *ᵥ z + E *ᵥ z := by
    have eq : (S + E) *ᵥ z = y - A *ᵥ b := by
      dsimp only [z, residualPrecision]
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u',
        Matrix.one_mul, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec] at eq
    rw [add_assoc, eq]
    abel
  have teq : T *ᵥ y = b + (T * E) *ᵥ z := by
    have cancel : T *ᵥ (S *ᵥ z) = 0 := by
      dsimp only [T]
      rw [Matrix.mulVec_mulVec, OMA.GLSProof.fitCov A S u, ← Matrix.mulVec_mulVec, normal,
        Matrix.mulVec_zero]
    calc
      T *ᵥ y = T *ᵥ (A *ᵥ b + S *ᵥ z + E *ᵥ z) := congrArg _ splitY
      _ = _ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, cancel, add_zero, Matrix.mulVec_mulVec,
          OMA.GLSProof.leftFit A S hg, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have peq : P *ᵥ y = z + (P * E) *ᵥ z := by
    calc
      P *ᵥ y = P *ᵥ (A *ᵥ b + S *ᵥ z + E *ᵥ z) := congrArg _ splitY
      _ = _ := by
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
          OMA.GLSProof.pDesign A S hg, Matrix.zero_mulVec, zero_add,
          OMA.GLSProof.pCovVec A S u z normal, Matrix.mulVec_mulVec]
  have delta : b - T *ᵥ y = -((T * E) *ᵥ z) := by rw [teq]; abel
  refine ⟨delta, ?_⟩
  change ‖P * E‖ < 1 → _
  intro small
  have zle : ‖z‖ ≤ ‖P *ᵥ y‖ + ‖P * E‖ * ‖z‖ := by
    calc
      ‖z‖ = ‖P *ᵥ y - (P * E) *ᵥ z‖ := by rw [peq, add_sub_cancel_right]
      _ ≤ ‖P *ᵥ y‖ + ‖(P * E) *ᵥ z‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr; exact Matrix.linfty_opNorm_mulVec _ _
  have zbound : ‖z‖ ≤ ‖P *ᵥ y‖ / (1 - ‖P * E‖) := by
    apply (le_div_iff₀ (sub_pos.mpr small)).mpr
    linarith
  change ‖b - T *ᵥ y‖ ≤ _ ∧ ‖b - T *ᵥ y + (T * E) *ᵥ (P *ᵥ y)‖ ≤ _
  constructor
  · rw [delta, norm_neg]
    exact (Matrix.linfty_opNorm_mulVec _ _).trans
      ((mul_le_mul_of_nonneg_left zbound (norm_nonneg (T * E))).trans_eq (mul_div_assoc _ _ _).symm)
  · have rem : b - T *ᵥ y + (T * E) *ᵥ (P *ᵥ y) = (T * E) *ᵥ ((P * E) *ᵥ z) := by
      rw [delta, peq, Matrix.mulVec_add]
      abel
    rw [rem]
    calc
      _ ≤ ‖T * E‖ * ‖(P * E) *ᵥ z‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ ‖T * E‖ * (‖P * E‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (norm_nonneg _)
      _ ≤ ‖T * E‖ * (‖P * E‖ * (‖P *ᵥ y‖ / (1 - ‖P * E‖))) := by gcongr
      _ = _ := by ring
