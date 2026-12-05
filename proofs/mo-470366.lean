import OMAStatements.S_mo_470366

open InnerProductSpace Set Metric MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_470366.main := by
  let inner := ball (0 : ℂ) 1
  let region := ball (0 : ℂ) 10
  let outer := ball (0 : ℂ) 11
  let h (z : ℂ) := -(2 : ℝ) * Real.log ‖z‖
  let γ := circleMap (0 : ℂ) 10
  have hnz {z : ℂ} (hz : z ∈ innerᶜ) : z ≠ 0 := fun e => hz (e ▸ mem_ball_self one_pos)
  have hexp (n : ℕ) (r : ℝ) (hr : 0 < r) : Real.exp (-(n : ℝ) * Real.log r) = (r ^ n)⁻¹ := by
    rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr]
  have hsc (r : ℝ) (hr : 0 < r) : IsSimplyConnected (ball (0 : ℂ) r) := by
    let : ContractibleSpace (ball (0 : ℂ) r) := (convex_ball _ _).contractibleSpace ⟨0, mem_ball_self hr⟩
    exact SimplyConnectedSpace.ofContractible _
  have hbsub {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) : ball (0 : ℂ) r ⊂ ball 0 s :=
    ⟨ball_subset_ball hrs.le, fun hc =>
      absurd (hc (by simp [Complex.norm_real, abs_of_nonneg hr, hrs] : ((r : ℝ) : ℂ) ∈ _))
        (by simp [Complex.norm_real, abs_of_nonneg hr])⟩
  have hcl : closure inner = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  refine ⟨inner, region, outer, h, γ, isOpen_ball, isOpen_ball, isOpen_ball,
    hsc 1 one_pos, hsc 11 (by norm_num), hcl ▸ isCompact_closedBall _ _,
    hcl ▸ closedBall_subset_ball (by norm_num), hbsub (by norm_num) (by norm_num),
    hbsub (by norm_num) (by norm_num), ?_, contDiff_circleMap _ _,
    by simpa [γ] using ((periodic_circleMap 0 10) 0).symm, ?_, ?_, ?_⟩
  · intro z hz
    have hl : HarmonicAt (fun w : ℂ => Real.log ‖w‖) z :=
      (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_log_norm
        (hnz (closure_minimal (fun _ hw => hw.2) isOpen_ball.isClosed_compl hz))
    exact (hl.const_smul : HarmonicAt ((-(2 : ℝ)) • fun w : ℂ => Real.log ‖w‖) z)
  · simpa [γ, uIoc_of_le Real.two_pi_pos.le] using injOn_circleMap_of_abs_sub_le (c := 0) (R := 10)
      (a := 0) (b := 2 * Real.pi) (by norm_num) (by rw [zero_sub, abs_neg, abs_of_pos Real.two_pi_pos])
  · change circleMap 0 10 '' Ioc 0 (2 * Real.pi) = frontier (ball 0 10 : Set ℂ)
    rw [image_circleMap_Ioc, abs_of_pos (by norm_num : (0 : ℝ) < 10), frontier_ball _ (by norm_num)]
  · have hlen : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (h (γ θ)) * ‖deriv γ θ‖) = 2 * Real.pi / 10 := by
      have hv (θ : ℝ) : Real.exp (h (γ θ)) * ‖deriv γ θ‖ = 1 / 10 := by
        have hγ : ‖γ θ‖ = 10 := by norm_num [γ, norm_circleMap_zero]
        rw [show deriv γ θ = γ θ * Complex.I from deriv_circleMap _ _ _, norm_mul, Complex.norm_I, mul_one]
        simpa [h, hγ] using congrArg (· * 10) (hexp 2 10 (by norm_num)) |>.trans (by norm_num)
      simp_rw [hv]; rw [intervalIntegral.integral_const]; simp [smul_eq_mul, div_eq_mul_inv]
    let K := closedBall (0 : ℂ) 10 ∩ innerᶜ
    let f (z : ℂ) := Real.exp (2 * h z)
    have hf : IntegrableOn f (region \ inner) := by
      have hc : ContinuousOn f K := Real.continuous_exp.comp_continuousOn
        (((continuous_norm.continuousOn.log fun _ hz => norm_ne_zero_iff.mpr (hnz hz.2)).const_mul _).const_mul _)
      exact (hc.integrableOn_compact ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl)).mono_set
        fun _ hz => ⟨ball_subset_closedBall hz.1, hz.2⟩
    let S := ball (2 : ℂ) 1
    have hS (z : ℂ) (hz : z ∈ S) : 1 < ‖z‖ ∧ ‖z‖ < 3 := by
      have hd : ‖z - 2‖ < 1 := by simpa [S, dist_eq_norm] using hz
      have h1 : ‖(2 : ℂ)‖ ≤ ‖z‖ + ‖z - 2‖ := by simpa [norm_sub_rev] using norm_sub_le z (z - 2)
      have h2 := norm_add_le (z - 2) (2 : ℂ)
      rw [sub_add_cancel] at h2; norm_num at h1 h2; exact ⟨by linarith, by linarith⟩
    have hsub : S ⊆ region \ inner := fun z hz =>
      ⟨by simpa [region] using (hS z hz).2.trans (by norm_num), by simpa [inner] using (hS z hz).1.le⟩
    have harea : Real.pi / 81 ≤ ∫ z in region \ inner, f z := by
      calc Real.pi / 81 = ∫ _ in S, (1 / 81 : ℝ) := by
            rw [setIntegral_const, measureReal_def, Complex.volume_ball]; simp [smul_eq_mul, div_eq_mul_inv]
        _ ≤ ∫ z in S, f z := by
            refine setIntegral_mono_on ((continuous_const.continuousOn.integrableOn_compact
              (isCompact_closedBall (2 : ℂ) 1)).mono_set ball_subset_closedBall)
              (hf.mono_set hsub) measurableSet_ball fun z hz => ?_
            have he := hexp 4 3 (by norm_num)
            norm_num at he
            rw [← he]; refine Real.exp_le_exp.mpr ?_
            dsimp [f, h]; linarith [Real.log_le_log (by linarith [(hS z hz).1]) (hS z hz).2.le]
        _ ≤ _ := setIntegral_mono_set hf (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
            (Filter.Eventually.of_forall hsub)
    rw [hlen]
    calc (2 * Real.pi / 10) ^ 2 < 4 * Real.pi * (Real.pi / 81) := by nlinarith [sq_pos_of_ne_zero Real.pi_ne_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left harea (by positivity)
