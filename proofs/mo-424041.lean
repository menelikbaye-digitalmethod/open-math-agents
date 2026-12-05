import OMAStatements.S_mo_424041

open Matrix OMA.S_mo_424041

theorem OMA.solution : type_of% @OMA.S_mo_424041.main := by
  intro n k V b
  dsimp only
  intro hdet hweights x hx
  let A := V.submatrix b id
  let R := (V * V.transpose).submatrix b id
  let G := R * R.transpose
  let w := weights R
  change G.det ≠ 0 at hdet
  change ∀ i, 0 < w i at hweights
  have hR : R = A * V.transpose := rfl
  have hG : G = A * (V.transpose * (V * A.transpose)) := by
    change R * R.transpose = _
    rw [hR, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hA : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hdet
    rw [hG, det_mul, hz, zero_mul]
  have hRw : R.mulVec w = 0 := by
    change R *ᵥ ((fun _ => (1 : ℝ)) - R.transpose *ᵥ G⁻¹ *ᵥ R *ᵥ (fun _ => 1)) = 0
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec]
    change R *ᵥ (fun _ => (1 : ℝ)) - (G * G⁻¹) *ᵥ (R *ᵥ (fun _ => 1)) = 0
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec, sub_self]
  have hVw : V.transpose.mulVec w = 0 := by
    have h := congrArg (fun y => A⁻¹ *ᵥ y) hRw
    change A⁻¹ *ᵥ (R *ᵥ w) = A⁻¹ *ᵥ 0 at h
    rw [hR, ← mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_zero] at h
    exact h
  have hzero : w ⬝ᵥ V *ᵥ x = 0 := by
    rw [dotProduct_mulVec, ← transpose_transpose V, vecMul_transpose, hVw,
      dotProduct_comm, dotProduct_zero]
  have hVx : V.mulVec x = 0 := by
    funext i
    have hprod := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hweights j).le (hx j))).mp hzero
      i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt (hweights i))
  have hAx : A.mulVec x = 0 := by
    funext j
    exact congrFun hVx (b j)
  have h := congrArg (fun y => A⁻¹ *ᵥ y) hAx
  change A⁻¹ *ᵥ (A *ᵥ x) = A⁻¹ *ᵥ 0 at h
  rwa [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_zero] at h
