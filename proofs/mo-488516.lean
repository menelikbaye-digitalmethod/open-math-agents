import OMAStatements.S_mo_488516

open MeasureTheory OMA.S_mo_488516

theorem scaledMoment_eq (f : ℝ → ℝ) (μ s : ℝ) (k : ℕ) (hs : 0 < s) :
    scaledMoment f μ s k = s ^ k * referenceMoment f k := by
  let q : ℝ → ℝ := fun x => x ^ k * f x
  have hfactor (x : ℝ) :
      (x - μ) ^ k * (s⁻¹ * f ((x - μ) / s)) =
        (s ^ k * s⁻¹) * q ((x - μ) / s) := by
    dsimp [q]
    rw [div_pow]
    field_simp
  unfold scaledMoment
  simp_rw [hfactor]
  rw [integral_const_mul]
  have hshift : (∫ x : ℝ, q ((x - μ) / s)) = ∫ x : ℝ, q (x / s) := by
    simpa only [sub_eq_add_neg, add_comm] using
      (integral_add_left_eq_self (-μ) (μ := volume) (f := fun x => q (x / s)))
  rw [hshift, Measure.integral_comp_div, abs_of_pos hs, smul_eq_mul]
  change (s ^ k * s⁻¹) * (s * referenceMoment f k) = _
  field_simp

theorem OMA.solution : type_of% @OMA.S_mo_488516.main := by
  intro f μ k
  refine ⟨fun s hs => scaledMoment_eq f μ s k hs, ?_⟩
  intro scale hpos ha
  refine ⟨fun t => scale t ^ k * referenceMoment f k, ha.mul analyticAt_const, ?_⟩
  intro t ht
  exact (scaledMoment_eq f μ (scale t) k (hpos t ht)).symm
