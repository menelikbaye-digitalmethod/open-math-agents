import OMAStatements.S_mo_163111

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_163111.main := by
  intro a d f A B C D E F hM
  dsimp only
  intro S hS
  have hF : F.PosDef := hM.submatrix Sum.inr_injective
  have hu : IsUnit F.det := isUnit_iff_ne_zero.mpr hF.det_pos.ne'
  refine ⟨F⁻¹ * Eᵀ, ⟨Matrix.mul_nonsing_inv_cancel_left F Eᵀ hu, ?_⟩, ?_⟩
  · simp only [← Matrix.mul_assoc, hS, sub_add_cancel]
  · intro Z hZ
    rw [← hZ.1, Matrix.nonsing_inv_mul_cancel_left F Z hu]
