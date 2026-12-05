import OMAStatements.S_mo_94401

namespace OMA.S_mo_94401

open Matrix

private theorem gram_cauchy_schwarz {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) (x y : Fin n → ℝ) :
    ((B *ᵥ y) ⬝ᵥ x) ^ 2 ≤ ((B *ᵥ x) ⬝ᵥ x) * ((B *ᵥ y) ⬝ᵥ y) := by
  letI := B.toSeminormedAddCommGroup hB.posSemidef
  letI := B.toInnerProductSpace hB.posSemidef
  have h := real_inner_mul_inner_self_le x y
  change ((B *ᵥ y) ⬝ᵥ star x) * ((B *ᵥ y) ⬝ᵥ star x) ≤
    ((B *ᵥ x) ⬝ᵥ star x) * ((B *ᵥ y) ⬝ᵥ star y) at h
  simpa only [star_trivial, pow_two] using h

private theorem entry_bound {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef)
    (P : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |P i j| ≤ Real.sqrt ((P * B * Pᵀ) i i * B⁻¹ j j) := by
  let y := B⁻¹ *ᵥ (Pi.single j 1)
  have hy : B *ᵥ y = Pi.single j 1 := by
    dsimp only [y]
    rw [mulVec_mulVec, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hB.isUnit), one_mulVec]
  have hyj : y j = B⁻¹ j j := by rw [show y = B⁻¹.col j from mulVec_single_one _ _]; rfl
  have hdiag : (B *ᵥ P i) ⬝ᵥ P i = (P * B * Pᵀ) i i := by
    rw [dotProduct_comm, dotProduct_mulVec]
    rfl
  apply Real.abs_le_sqrt
  simpa only [hy, single_one_dotProduct, hdiag, hyj] using gram_cauchy_schwarz hB (P i) y

private theorem finite_test : type_of% @main := by
  intro n A B _ hB
  constructor
  · rintro ⟨U, hU⟩
    let Q : Matrix (Fin n) (Fin n) ℤ := U
    let P := Q.map (Int.cast : ℤ → ℝ)
    change A = P * B * Pᵀ at hU
    refine ⟨Q, ?_, Int.isUnit_iff.mp (Q.isUnit_iff_isUnit_det.mp U.isUnit), hU⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_Icc.mpr
    apply abs_le.mp
    apply Int.le_floor.mpr
    rw [Int.cast_abs]
    have h := entry_bound hB P i j
    rwa [← hU] at h
  · rintro ⟨Q, _, hdet, hQ⟩
    have hu : IsUnit Q := Q.isUnit_iff_isUnit_det.mpr (Int.isUnit_iff.mpr hdet)
    exact ⟨hu.unit, hQ⟩

end OMA.S_mo_94401

theorem OMA.solution : type_of% @OMA.S_mo_94401.main := OMA.S_mo_94401.finite_test
