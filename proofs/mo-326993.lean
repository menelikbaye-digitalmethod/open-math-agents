import OMAStatements.S_mo_326993

-- Credit: @artnoage

open MeasureTheory Set Metric
open scoped ENNReal

private abbrev E := EuclideanSpace ℝ (Fin 3)
private noncomputable def dens (a x : E) : ℝ := ‖x - a‖ ^ (-(8 / 3) : ℝ)

private lemma dens_int (a : E) {R : ℝ} (hR : 0 < R) : IntegrableOn (dens a) (ball a R) := by
  have hRad : IntegrableOn (fun x : E => ‖x‖ ^ (-(8 / 3) : ℝ)) (ball 0 R) := by
    refine (integrableOn_fun_norm_addHaar (volume : Measure E)
      (f := fun y : ℝ => y ^ (-(8 / 3) : ℝ))).2 ?_
    refine ((intervalIntegral.integrableOn_Ioo_rpow_iff hR).2 (by norm_num : (-1 : ℝ) < -(2 / 3))).congr_fun
      (fun y hy => ?_) measurableSet_Ioo
    simp only [finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add hy.1]; congr 1; norm_num
  have hEmb : MeasurableEmbedding (fun x : E => x - a) := by
    simpa [sub_eq_add_neg] using (MeasurableEquiv.addRight (-a)).measurableEmbedding
  have hTr := ((measurePreserving_sub_right (volume : Measure E) a).integrableOn_comp_preimage hEmb).2 hRad
  rwa [show (fun x : E => x - a) ⁻¹' ball 0 R = ball a R by ext; simp [dist_eq_norm]] at hTr

private lemma dens_lo (a x : E) {t : ℝ} (ht : 0 < t) (hx : x ∈ ball a (t ^ 3)) (hxa : x ≠ a) :
    (t ^ 8)⁻¹ ≤ dens a x := by
  have h := Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hxa))
    (by simpa [dist_eq_norm] using (mem_ball.mp hx).le : ‖x - a‖ ≤ t ^ 3) (by norm_num : (-(8 / 3) : ℝ) ≤ 0)
  rwa [← Real.rpow_natCast_mul ht.le 3, show (3 : ℕ) * (-(8 / 3) : ℝ) = -8 by norm_num,
    Real.rpow_neg ht.le, show t ^ (8 : ℝ) = t ^ 8 by norm_cast] at h

theorem OMA.solution : type_of% @OMA.S_mo_326993.main := by
  intro U hOpen hConn hBdd
  obtain ⟨a, ha⟩ := hConn.nonempty
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hOpen a ha
  obtain ⟨R, hR, hU⟩ := hBdd.subset_ball_lt 0 a
  refine ⟨dens a, fun _ => Real.rpow_nonneg (norm_nonneg _) _, (dens_int a hR).mono_set hU, ?_⟩
  set en := fun S : Set E => ∫⁻ x in S, ∫⁻ y in S, ENNReal.ofReal (dens a x * dens a y / ‖x - y‖)
  by_contra hFin
  let c : ℝ := (Real.pi * 4 / 3) ^ 2 / 2
  let u := (en U).toReal
  have hc : 0 < c := by dsimp [c]; positivity
  have hu : 0 ≤ u := ENNReal.toReal_nonneg
  let t := min 1 (min r (c / (u + 1))) / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htMin : t < min 1 (min r (c / (u + 1))) := by dsimp [t] at ht ⊢; linarith
  have ht1 := htMin.trans_le (min_le_left _ _)
  have htr := htMin.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htc := (lt_div_iff₀ (by linarith : 0 < u + 1)).mp
    (htMin.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  let B := ball a (t ^ 3)
  have hsub : B ⊆ U := (ball_subset_ball (by nlinarith [sq_nonneg t] : t ^ 3 ≤ r)).trans hBall
  have hvol : (volume : Measure E) B = ENNReal.ofReal ((t ^ 3) ^ 3 * (Real.pi * 4 / 3)) := by
    simp only [B, EuclideanSpace.volume_ball_fin_three]
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hB_lo : ENNReal.ofReal (c / t) ≤ en B := by
    calc ENNReal.ofReal (c / t)
        = ∫⁻ _ in B, ∫⁻ _ in B, ENNReal.ofReal (1 / (2 * t ^ 19)) := by
          rw [lintegral_const, lintegral_const, Measure.restrict_apply_univ, hvol,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp [c]; field_simp
      _ ≤ en B := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball, (volume.restrict B).ae_ne a] with x hx hxa
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_ball, (volume.restrict B).ae_ne a,
            (volume.restrict B).ae_ne x] with y hy hya hyx
          refine ENNReal.ofReal_le_ofReal ?_
          have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm)
          have hbd : ‖x - y‖ ≤ 2 * t ^ 3 := by
            rw [← dist_eq_norm]; have h := dist_triangle x a y; rw [dist_comm a y] at h
            linarith [mem_ball.mp hx, mem_ball.mp hy]
          calc 1 / (2 * t ^ 19) = (t ^ 8)⁻¹ * (t ^ 8)⁻¹ / (2 * t ^ 3) := by field_simp
            _ ≤ (t ^ 8)⁻¹ * (t ^ 8)⁻¹ / ‖x - y‖ := div_le_div_of_nonneg_left (by positivity) hxy hbd
            _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul (dens_lo a x ht hx hxa)
                (dens_lo a y ht hy hya) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)) hxy.le
  have hle : ENNReal.ofReal (c / t) ≤ en U := hB_lo.trans
    ((lintegral_mono fun _ => lintegral_mono_set hsub).trans (lintegral_mono_set hsub))
  have hreal := ENNReal.toReal_mono hFin hle
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  linarith [(div_le_iff₀ ht).mp hreal]
