import OMAStatements.S_mo_394073

namespace OMA.S_mo_394073

open MeasureTheory
open scoped Matrix

private theorem volume_matrix (Ω : Set Point) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    deformedVolume Ω (matrixDisplacement A) = |A.det| * volume.real Ω := by
  have h : (fun x ↦ x + matrixDisplacement A x) = A.mulVecLin := by
    funext x
    simp [matrixDisplacement]
  rw [deformedVolume, h, Measure.real, Measure.addHaar_image_linearMap,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [show A.mulVecLin = A.toLin' from rfl, LinearMap.det_toLin']
  rfl

private theorem smooth_matrix (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) :
    SmoothDeformation (matrixDisplacement A) := by
  let e : Point ≃L[ℝ] Point :=
    (A.toLin'.equivOfDetNeZero (by simpa [LinearMap.det_toLin'] using hA)).toContinuousLinearEquiv
  refine ⟨e.toHomeomorph, ?_, e.contDiff, e.symm.contDiff⟩
  intro x
  change A *ᵥ x = x + (A *ᵥ x - x)
  abel

private def turn (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -t, 0; t, 1, 0; 0, 0, 1]

private theorem turn_det (t : ℝ) : (turn t).det = 1 + t ^ 2 := by
  simp [turn, Matrix.det_fin_three]
  ring

private def rotationDirection : Point →ₗ[ℝ] Point :=
  (!![0, -1, 0; 1, 0, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).mulVecLin

private theorem turn_displacement (t : ℝ) :
    matrixDisplacement (turn t) = fun x ↦ t • rotationDirection x := by
  funext x i
  fin_cases i <;>
    simp [matrixDisplacement, rotationDirection, turn, dotProduct, Fin.sum_univ_three]

private theorem volume_turn (Ω : Set Point) (t : ℝ) :
    deformedVolume Ω (fun x ↦ t • rotationDirection x) = (1 + t ^ 2) * volume.real Ω := by
  rw [← turn_displacement, volume_matrix, turn_det, abs_of_pos (by positivity)]

private theorem volume_zero (Ω : Set Point) : deformedVolume Ω 0 = volume.real Ω := by
  simp [deformedVolume]

private theorem smooth_turn (t : ℝ) : SmoothDeformation (fun x ↦ t • rotationDirection x) := by
  rw [← turn_displacement]
  exact smooth_matrix _ (by rw [turn_det]; positivity)

private theorem column_mix (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3)
    (v w : Point) (a b : ℝ) :
    (A.updateCol j (a • v + b • w)).det =
      a * (A.updateCol j v).det + b * (A.updateCol j w).det := by
  rw [Matrix.det_updateCol_add, Matrix.det_updateCol_smul, Matrix.det_updateCol_smul]

private theorem convex_column (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    Convex ℝ (positiveColumn A j) := by
  intro v hv w hw a b ha hb hab
  change 0 < (A.updateCol j v).det at hv
  change 0 < (A.updateCol j w).det at hw
  change 0 < (A.updateCol j (a • v + b • w)).det
  rw [column_mix]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp at hab
    simpa [hab] using hw
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hv) (mul_nonneg hb hw.le)

private theorem volume_column_mix (Ω : Set Point) (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3)
    {v w : Point} (hv : v ∈ positiveColumn A j) (hw : w ∈ positiveColumn A j)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    deformedVolume Ω (matrixDisplacement (A.updateCol j (a • v + b • w))) =
      a * deformedVolume Ω (matrixDisplacement (A.updateCol j v)) +
      b * deformedVolume Ω (matrixDisplacement (A.updateCol j w)) := by
  have hmix := convex_column A j hv hw ha hb hab
  rw [volume_matrix, volume_matrix, volume_matrix, abs_of_pos hmix, abs_of_pos hv, abs_of_pos hw,
    column_mix]
  ring

private theorem volume_column_pos {Ω : Set Point} (hΩ : 0 < volume.real Ω)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {j : Fin 3} {v : Point} (hv : v ∈ positiveColumn A j) :
    0 < deformedVolume Ω (matrixDisplacement (A.updateCol j v)) := by
  rw [volume_matrix, abs_of_pos hv]
  exact mul_pos hv hΩ

end OMA.S_mo_394073

open MeasureTheory OMA.S_mo_394073

theorem OMA.solution : type_of% @OMA.S_mo_394073.main := by
  intro Ω hΩ p C hp hC
  constructor
  · refine ⟨rotationDirection, fun t ht ↦ ?_⟩
    have hpos : 0 < (1 + t ^ 2) * volume.real Ω := by positivity
    have hlt : volume.real Ω < (1 + t ^ 2) * volume.real Ω := by
      nlinarith [mul_pos (sq_pos_of_pos ht) hΩ]
    have hlog := Real.log_lt_log hΩ hlt
    have hneg : (-t) ^ 2 = t ^ 2 := by ring
    have hzero : SmoothDeformation (0 : Displacement) := by
      have h : (fun x ↦ (0 : ℝ) • rotationDirection x) = (0 : Displacement) := by
        ext x i
        simp
      exact h ▸ smooth_turn 0
    refine ⟨smooth_turn t, smooth_turn (-t), hzero, ?_, ?_, ?_, ?_⟩
    · simpa only [volume_turn] using hpos
    · simpa only [volume_turn, hneg] using hpos
    · unfold constantPressure
      rw [volume_turn, volume_turn, volume_zero, hneg]
      nlinarith [mul_pos hp (sub_pos.mpr hlt)]
    · unfold inverseVolumePressure
      rw [volume_turn, volume_turn, volume_zero, hneg]
      nlinarith [mul_pos hC (sub_pos.mpr hlog)]
  · intro A j
    have hconv := convex_column A j
    refine ⟨fun v hv ↦ smooth_matrix _ (ne_of_gt hv), ⟨hconv, ?_⟩, ⟨hconv, ?_⟩⟩
    · intro v hv w hw a b ha hb hab
      dsimp [constantPressure]
      rw [volume_column_mix Ω A j hv hw ha hb hab]
      ring_nf
      exact le_rfl
    · intro v hv w hw a b ha hb hab
      have hlog := strictConcaveOn_log_Ioi.concaveOn.2
        (show deformedVolume Ω (matrixDisplacement (A.updateCol j v)) ∈ Set.Ioi 0
          from volume_column_pos hΩ hv)
        (show deformedVolume Ω (matrixDisplacement (A.updateCol j w)) ∈ Set.Ioi 0
          from volume_column_pos hΩ hw) ha hb hab
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hlog
      dsimp [inverseVolumePressure]
      rw [volume_column_mix Ω A j hv hw ha hb hab]
      nlinarith [mul_nonneg hC.le (sub_nonneg.mpr hlog)]
