import OMAStatements.S_mo_301329

open OMA.S_mo_301329

-- Replace the two membership implications with the inverse-image equivalence.
theorem OMA.solution : type_of% @OMA.S_mo_301329.main := by
  intro n A t _ _ _ _ _ hdet x
  let M := realMatrix A
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  have hh : M.mulVecLin '' stdSimplex ℝ (Fin (n+1)) = convexHull ℝ (Set.range M.col) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull, ← Set.range_comp]
    simp [Function.comp_def]
  change x ∈ _ ↔ M⁻¹.mulVec x ∈ stdSimplex ℝ _
  rw [← hh]
  apply Set.mem_image_iff_of_inverse <;> intro v <;>
    simp [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M hu, Matrix.mul_nonsing_inv M hu]
