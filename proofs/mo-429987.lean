import OMAStatements.S_mo_429987

/-!
Disproof of `OMA.S_mo_429987.main` via `OMA.disproof`.

Assuming a nontrivial smooth kernel `k` on `[0, 1]` induces a normal Volterra operator `T` on
`L²([0, 1])`, we have `‖T† f‖ = ‖T f‖` and hence `⟪f, T g⟫² ≤ ‖T f‖² ‖g‖²` for all `f, g`.
Taking `g(s) = k(1 - s)` and `f = 1_{[1 - ε, 1]}` for small `ε > 0` yields `⟪f, T g⟫ ≥ (I / 2) ε`
where `I = ∫_0^1 k² > 0`, whereas `‖T f‖² ≤ M² ε³` (`M = sup_{[0,1]} |k|`), contradicting
`0 < ε < (I / 2)² / (M² ‖g‖² + 1)`.
-/

namespace OMA.P_mo_429987

open MeasureTheory

private noncomputable abbrev mu : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

private noncomputable abbrev L2Unit := Lp ℝ 2 mu

private lemma adjoint_norm_sq_eq (T : L2Unit →L[ℝ] L2Unit)
    (hT : ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T)
    (f : L2Unit) :
    ‖ContinuousLinearMap.adjoint T f‖ ^ 2 = ‖T f‖ ^ 2 := by
  calc ‖ContinuousLinearMap.adjoint T f‖ ^ 2
      = @inner ℝ L2Unit _ (ContinuousLinearMap.adjoint T f) (ContinuousLinearMap.adjoint T f) :=
        (real_inner_self_eq_norm_sq _).symm
    _ = @inner ℝ L2Unit _ f (T (ContinuousLinearMap.adjoint T f)) :=
        ContinuousLinearMap.adjoint_inner_left T (ContinuousLinearMap.adjoint T f) f
    _ = @inner ℝ L2Unit _ f ((T * ContinuousLinearMap.adjoint T) f) := rfl
    _ = @inner ℝ L2Unit _ f ((ContinuousLinearMap.adjoint T * T) f) := by rw [← hT]
    _ = @inner ℝ L2Unit _ f (ContinuousLinearMap.adjoint T (T f)) := rfl
    _ = @inner ℝ L2Unit _ (T f) (T f) :=
        ContinuousLinearMap.adjoint_inner_right T f (T f)
    _ = ‖T f‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem disproof_main : ¬ (type_of% @OMA.S_mo_429987.main) := by
  rintro ⟨k, hk_smooth, ⟨x0, hx0_mem, hx0_ne⟩, T, hT_eq, hT_norm⟩
  have hk_cont : ContinuousOn k (Set.Icc (0 : ℝ) 1) := (hk_smooth 0).continuousOn
  let I : ℝ := ∫ u in (0 : ℝ)..1, (k u) ^ 2
  have hI_pos : 0 < I :=
    intervalIntegral.integral_pos (by norm_num) (hk_cont.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x0, hx0_mem, sq_pos_of_ne_zero hx0_ne⟩
  obtain ⟨xM, hxM_mem, hxM_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, by norm_num, by norm_num⟩ hk_cont.abs
  let M : ℝ := |k xM|
  have hM_nn : 0 ≤ M := abs_nonneg _
  have hk_bd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |k u| ≤ M := fun u hu => hxM_max hu
  have hk_ucont : UniformContinuousOn k (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hk_cont
  have hη_pos : 0 < I / (4 * (M + 1)) := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.uniformContinuousOn_iff.mp hk_ucont) (I / (4 * (M + 1))) hη_pos
  let g0 : ℝ → ℝ := fun s => k (1 - s)
  have hg0_cont : ContinuousOn g0 (Set.Icc (0 : ℝ) 1) :=
    hk_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg0_mem : MemLp g0 2 mu := by
    refine MemLp.of_bound (hg0_cont.aestronglyMeasurable measurableSet_Icc) M ?_
    refine (ae_restrict_mem measurableSet_Icc).mono fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact hk_bd (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  let g : L2Unit := hg0_mem.toLp g0
  let ε : ℝ := min (min (1 / 2) (δ / 2))
    (min (I / (4 * (M ^ 2 + 1))) ((I / 2) ^ 2 / (2 * (M ^ 2 * ‖g‖ ^ 2 + 1))))
  have hε_pos : 0 < ε := by positivity
  have hε_half : ε ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε_δ : ε < δ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
  have hε_M2 : ε ≤ I / (4 * (M ^ 2 + 1)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_contra : ε ≤ (I / 2) ^ 2 / (2 * (M ^ 2 * ‖g‖ ^ 2 + 1)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hε_sub : Set.Icc (1 - ε) 1 ⊆ Set.Icc (0 : ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1], hx.2⟩
  let f0 : ℝ → ℝ := (Set.Icc (1 - ε) 1).indicator (fun _ => (1 : ℝ))
  have hf0_mem : MemLp f0 2 mu := by
    refine MemLp.of_bound
      ((aestronglyMeasurable_const).indicator measurableSet_Icc) 1 (ae_of_all _ fun s => ?_)
    rw [Real.norm_eq_abs]
    by_cases hs : s ∈ Set.Icc (1 - ε) 1
    · simp [f0, hs]
    · simp [f0, hs]
  let f : L2Unit := hf0_mem.toLp f0
  let φ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, k (x - s) * k (1 - s)
  have hφ_ae : (T g : ℝ → ℝ) =ᵐ[mu] φ := by
    have hTg : (T g : ℝ → ℝ) =ᵐ[mu] fun x => ∫ s in (0 : ℝ)..x, k (x - s) * (g : ℝ → ℝ) s :=
      hT_eq g
    have hg_ae : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) 1 → (g : ℝ → ℝ) s = k (1 - s) :=
      ae_imp_of_ae_restrict hg0_mem.coeFn_toLp
    refine hTg.trans ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hg_ae] with s hs_eq hs_uIoc
    rw [Set.uIoc_of_le hx.1] at hs_uIoc
    rw [hs_eq ⟨le_of_lt hs_uIoc.1, le_trans hs_uIoc.2 hx.2⟩]
  have hφ_lb : ∀ x ∈ Set.Icc (1 - ε) 1, I / 2 ≤ φ x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := hε_sub hx
    have hsq_cont : ContinuousOn (fun s => (k (1 - s)) ^ 2) (Set.Icc (0 : ℝ) 1) :=
      hg0_cont.pow 2
    have h0x_int : IntervalIntegrable (fun s => (k (1 - s)) ^ 2) volume 0 x :=
      hsq_cont.mono (Set.uIcc_subset_Icc (by simp) hx01) |>.intervalIntegrable
    have hx1_int : IntervalIntegrable (fun s => (k (1 - s)) ^ 2) volume x 1 :=
      hsq_cont.mono (Set.uIcc_subset_Icc hx01 (by simp)) |>.intervalIntegrable
    have h01_sq : ∫ s in (0 : ℝ)..1, (k (1 - s)) ^ 2 = I := by
      have hcomp := intervalIntegral.integral_comp_sub_left (fun u => (k u) ^ 2) 1 (a := (0 : ℝ)) (b := 1)
      simpa [I] using hcomp
    have hsplit : (∫ s in (0 : ℝ)..x, (k (1 - s)) ^ 2) + (∫ s in x..1, (k (1 - s)) ^ 2) = I := by
      rw [← h01_sq]
      exact intervalIntegral.integral_add_adjacent_intervals h0x_int hx1_int
    have hφ_int : IntervalIntegrable (fun s => k (x - s) * k (1 - s)) volume 0 x := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hx01.1]
      exact (hk_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs => by
        change 0 ≤ x - s ∧ x - s ≤ 1
        exact ⟨by linarith [hs.2], by linarith [hs.1, hx01.2]⟩).mul
        (hg0_cont.mono fun s hs => ⟨hs.1, le_trans hs.2 hx01.2⟩)
    have hdiff_eq : φ x = (∫ s in (0 : ℝ)..x, (k (1 - s)) ^ 2) -
        (∫ s in (0 : ℝ)..x, (k (1 - s) - k (x - s)) * k (1 - s)) := by
      have hfn : (fun s => (k (1 - s) - k (x - s)) * k (1 - s)) =
          fun s => (k (1 - s)) ^ 2 - k (x - s) * k (1 - s) := funext fun s => by ring
      rw [hfn, ← intervalIntegral.integral_sub h0x_int (h0x_int.sub hφ_int)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      ring
    have htail_bd : ∫ s in x..1, (k (1 - s)) ^ 2 ≤ I / 4 := by
      have hbd1 : ∀ s ∈ Set.uIoc x 1, ‖(k (1 - s)) ^ 2‖ ≤ M ^ 2 := fun s hs => by
        rw [Set.uIoc_of_le hx01.2] at hs
        have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, hx01.1]⟩
        rw [Real.norm_eq_abs, abs_sq]
        exact sq_le_sq' (abs_le.mp (hk_bd (1 - s) h1s)).1 (abs_le.mp (hk_bd (1 - s) h1s)).2
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd1
      have hnorm1 : ∫ s in x..1, (k (1 - s)) ^ 2 ≤ M ^ 2 * |1 - x| :=
        le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hnorm)
      rw [abs_of_nonneg (by linarith [hx01.2])] at hnorm1
      have h1x : M ^ 2 * (1 - x) ≤ M ^ 2 * ε :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) (sq_nonneg M)
      have hMε : M ^ 2 * ε ≤ I / 4 := by
        calc M ^ 2 * ε
            ≤ M ^ 2 * (I / (4 * (M ^ 2 + 1))) := mul_le_mul_of_nonneg_left hε_M2 (sq_nonneg M)
          _ ≤ (M ^ 2 + 1) * (I / (4 * (M ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = I / 4 := by field_simp
      linarith
    have hmain_bd : ∫ s in (0 : ℝ)..x, (k (1 - s) - k (x - s)) * k (1 - s) ≤ I / 4 := by
      have hbd2 : ∀ s ∈ Set.uIoc 0 x, ‖(k (1 - s) - k (x - s)) * k (1 - s)‖ ≤
          (I / (4 * (M + 1))) * M := fun s hs => by
        rw [Set.uIoc_of_le hx01.1] at hs
        have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2, hx01.2], by linarith [hs.1]⟩
        have hxs : x - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, hx01.2]⟩
        have hdist : dist (1 - s) (x - s) < δ := by
          rw [Real.dist_eq, show (1 - s) - (x - s) = 1 - x by ring, abs_of_nonneg (by linarith [hx01.2])]
          linarith [hx.1]
        have hk_diff : |k (1 - s) - k (x - s)| ≤ I / (4 * (M + 1)) := by
          simpa [Real.dist_eq] using le_of_lt (hδ (1 - s) h1s (x - s) hxs hdist)
        have hks : |k (1 - s)| ≤ M := hk_bd (1 - s) h1s
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul hk_diff hks (abs_nonneg _) (by positivity)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd2
      have hnorm1 : ∫ s in (0 : ℝ)..x, (k (1 - s) - k (x - s)) * k (1 - s) ≤
          ((I / (4 * (M + 1))) * M) * |x - 0| :=
        le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hnorm)
      rw [sub_zero, abs_of_nonneg hx01.1] at hnorm1
      have hx_le : ((I / (4 * (M + 1))) * M) * x ≤ ((I / (4 * (M + 1))) * M) * 1 :=
        mul_le_mul_of_nonneg_left hx01.2 (by positivity)
      have hfrac : (I / (4 * (M + 1))) * M * 1 ≤ I / 4 := by
        calc (I / (4 * (M + 1))) * M * 1
            ≤ (I / (4 * (M + 1))) * (M + 1) := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = I / 4 := by field_simp
      linarith
    have h0x_eq : ∫ s in (0 : ℝ)..x, (k (1 - s)) ^ 2 = I - ∫ s in x..1, (k (1 - s)) ^ 2 :=
      eq_sub_of_add_eq hsplit
    rw [hdiff_eq, h0x_eq]
    linarith [htail_bd, hmain_bd]
  have hinner_lb : ε * (I / 2) ≤ @inner ℝ L2Unit _ f (T g) := by
    rw [L2.inner_def]
    have hae_mul : (fun x => @inner ℝ ℝ _ ((f : ℝ → ℝ) x) ((T g : ℝ → ℝ) x)) =ᵐ[mu]
        (Set.Icc (1 - ε) 1).indicator φ := by
      filter_upwards [hf0_mem.coeFn_toLp, hφ_ae] with x hfx hTx
      rw [RCLike.inner_apply', mul_comm, starRingEnd_apply, star_trivial]
      dsimp [f]
      rw [hfx, hTx]
      by_cases hx : x ∈ Set.Icc (1 - ε) 1
      · dsimp [f0]; rw [Set.indicator_of_mem hx, mul_one, Set.indicator_of_mem hx]
      · dsimp [f0]; rw [Set.indicator_of_notMem hx, mul_zero, Set.indicator_of_notMem hx]
    rw [integral_congr_ae hae_mul]
    have hTg_int : Integrable (T g : ℝ → ℝ) mu := (Lp.memLp (T g)).integrable one_le_two
    have hφ_int : IntegrableOn φ (Set.Icc (1 - ε) 1) volume := by
      have hI01 : IntegrableOn φ (Set.Icc (0 : ℝ) 1) volume := hTg_int.congr hφ_ae
      exact hI01.mono_set hε_sub
    have hcon_int : IntegrableOn (fun _ : ℝ => I / 2) (Set.Icc (1 - ε) 1) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hind_eq : ∫ x, (Set.Icc (1 - ε) 1).indicator φ x ∂mu =
        ∫ x in Set.Icc (1 - ε) 1, φ x := by
      dsimp [mu]
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hε_sub]
    rw [hind_eq]
    have hmono := setIntegral_mono_on hcon_int hφ_int measurableSet_Icc hφ_lb
    have hval : ∫ _ in Set.Icc (1 - ε) 1, (I / 2) = ε * (I / 2) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
      ring
    linarith
  have hTf_ub : ‖T f‖ ^ 2 ≤ M ^ 2 * ε ^ 3 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hTf_ae : (T f : ℝ → ℝ) =ᵐ[mu] fun x => ∫ s in (0 : ℝ)..x, k (x - s) * f0 s := by
      have h1 := hT_eq f
      have hf_ae : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) 1 → (f : ℝ → ℝ) s = f0 s :=
        ae_imp_of_ae_restrict hf0_mem.coeFn_toLp
      refine h1.trans ((ae_restrict_mem measurableSet_Icc).mono fun x hx => ?_)
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hf_ae] with s hs_eq hs_uIoc
      rw [Set.uIoc_of_le hx.1] at hs_uIoc
      rw [hs_eq ⟨le_of_lt hs_uIoc.1, le_trans hs_uIoc.2 hx.2⟩]
    have hae_sq : ∀ᵐ x ∂mu,
        @inner ℝ ℝ _ ((T f : ℝ → ℝ) x) ((T f : ℝ → ℝ) x) ≤
        (Set.Icc (1 - ε) 1).indicator (fun _ => (M * ε) ^ 2) x := by
      filter_upwards [hTf_ae, ae_restrict_mem measurableSet_Icc] with x hx hx01
      have hre : @inner ℝ ℝ _ ((T f : ℝ → ℝ) x) ((T f : ℝ → ℝ) x) =
          ((T f : ℝ → ℝ) x) ^ 2 := by
        simp [sq]
      rw [hre, hx]
      by_cases hx_hi : 1 - ε ≤ x
      · have hx_mem : x ∈ Set.Icc (1 - ε) 1 := ⟨hx_hi, hx01.2⟩
        rw [Set.indicator_of_mem hx_mem]
        have hzero_part : ∫ s in (0 : ℝ)..(1 - ε), k (x - s) * f0 s = 0 := by
          have hae0 : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 (1 - ε) → k (x - s) * f0 s = 0 := by
            have hne : ∀ᵐ s ∂volume, s ≠ 1 - ε := by
              rw [ae_iff]; simp [measure_singleton]
            filter_upwards [hne] with s hs_ne hs_uIoc
            rw [Set.uIoc_of_le (by linarith)] at hs_uIoc
            have hnot : s ∉ Set.Icc (1 - ε) 1 := fun h => hs_ne (le_antisymm hs_uIoc.2 h.1)
            simp [f0, hnot]
          rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero]
        have hint1 : IntervalIntegrable (fun s => k (x - s) * f0 s) volume 0 (1 - ε) := by
          refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
          have hne : ∀ᵐ s ∂volume, s ≠ 1 - ε := by rw [ae_iff]; simp [measure_singleton]
          filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc]
            with s hs_ne hs_uIoc
          rw [Set.uIoc_of_le (by linarith)] at hs_uIoc
          have hnot : s ∉ Set.Icc (1 - ε) 1 := fun h => hs_ne (le_antisymm hs_uIoc.2 h.1)
          simp [f0, hnot]
        have hint2 : IntervalIntegrable (fun s => k (x - s) * f0 s) volume (1 - ε) x := by
          have hc : ContinuousOn (fun s => k (x - s)) (Set.uIcc (1 - ε) x) := by
            rw [Set.uIcc_of_le hx_hi]
            exact hk_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs =>
              ⟨by linarith [hs.2], by linarith [hs.1, hx01.2]⟩
          refine hc.intervalIntegrable.congr fun s hs => ?_
          rw [Set.uIoc_of_le hx_hi] at hs
          have hmem : s ∈ Set.Icc (1 - ε) 1 := ⟨le_of_lt hs.1, le_trans hs.2 hx01.2⟩
          simp [f0, hmem]
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
        rw [hzero_part, zero_add] at hsplit
        have hbd_sub : ∀ s ∈ Set.uIoc (1 - ε) x, ‖k (x - s) * f0 s‖ ≤ M := fun s hs => by
          rw [Set.uIoc_of_le hx_hi] at hs
          have hmem : s ∈ Set.Icc (1 - ε) 1 := ⟨le_of_lt hs.1, le_trans hs.2 hx01.2⟩
          have hxs : x - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1, hx01.2]⟩
          rw [Real.norm_eq_abs]
          simpa [f0, hmem] using hk_bd (x - s) hxs
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_sub
        rw [hsplit, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx_hi)] at hnorm
        have hle_Mε : |∫ s in (0 : ℝ)..x, k (x - s) * f0 s| ≤ M * ε :=
          le_trans hnorm (mul_le_mul_of_nonneg_left (by linarith [hx01.2]) hM_nn)
        rw [← sq_abs (∫ s in (0 : ℝ)..x, k (x - s) * f0 s)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle_Mε 2
      · have hx_lt : x < 1 - ε := lt_of_not_ge hx_hi
        have hnot : x ∉ Set.Icc (1 - ε) 1 := fun h => absurd h.1 (not_le_of_gt hx_lt)
        rw [Set.indicator_of_notMem hnot]
        have hae0 : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 x → k (x - s) * f0 s = 0 := by
          refine ae_of_all _ fun s hs => ?_
          rw [Set.uIoc_of_le hx01.1] at hs
          have hnot_s : s ∉ Set.Icc (1 - ε) 1 := fun h => by linarith [hs.2, hx_lt, h.1]
          simp [f0, hnot_s]
        rw [intervalIntegral.integral_congr_ae hae0, intervalIntegral.integral_zero]
        norm_num
    have hTf_sq_int : Integrable (fun x => @inner ℝ ℝ _ ((T f : ℝ → ℝ) x) ((T f : ℝ → ℝ) x)) mu := by
      have hre : (fun x => @inner ℝ ℝ _ ((T f : ℝ → ℝ) x) ((T f : ℝ → ℝ) x)) =
          fun x => ((T f : ℝ → ℝ) x) ^ 2 := by
        funext x; simp [sq]
      rw [hre]
      exact (Lp.memLp (T f)).integrable_sq
    have hind_int : Integrable ((Set.Icc (1 - ε) 1).indicator (fun _ => (M * ε) ^ 2)) mu := by
      refine Integrable.indicator ?_ measurableSet_Icc
      exact integrable_const _
    have hmono := integral_mono_ae hTf_sq_int hind_int hae_sq
    have hind_val : ∫ x, (Set.Icc (1 - ε) 1).indicator (fun _ => (M * ε) ^ 2) x ∂mu =
        M ^ 2 * ε ^ 3 := by
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, measureReal_def]
      dsimp [mu]
      rw [Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hε_sub, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      ring
    linarith
  have hcs : (@inner ℝ L2Unit _ f (T g)) ^ 2 ≤ ‖T f‖ ^ 2 * ‖g‖ ^ 2 := by
    rw [← ContinuousLinearMap.adjoint_inner_left T g f]
    have h1 : @inner ℝ L2Unit _ (ContinuousLinearMap.adjoint T f) g ≤
        ‖ContinuousLinearMap.adjoint T f‖ * ‖g‖ := real_inner_le_norm _ _
    have h2 : |@inner ℝ L2Unit _ (ContinuousLinearMap.adjoint T f) g| ≤
        ‖ContinuousLinearMap.adjoint T f‖ * ‖g‖ := by
      rw [abs_le]
      refine ⟨?_, h1⟩
      have hneg := real_inner_le_norm (-(ContinuousLinearMap.adjoint T f)) g
      rw [inner_neg_left, norm_neg] at hneg
      linarith
    have hsq : (@inner ℝ L2Unit _ (ContinuousLinearMap.adjoint T f) g) ^ 2 ≤
        (‖ContinuousLinearMap.adjoint T f‖ * ‖g‖) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc (@inner ℝ L2Unit _ (ContinuousLinearMap.adjoint T f) g) ^ 2
        ≤ (‖ContinuousLinearMap.adjoint T f‖ * ‖g‖) ^ 2 := hsq
      _ = ‖ContinuousLinearMap.adjoint T f‖ ^ 2 * ‖g‖ ^ 2 := by ring
      _ = ‖T f‖ ^ 2 * ‖g‖ ^ 2 := by rw [adjoint_norm_sq_eq T hT_norm f]
  have hmain_ineq : (ε * (I / 2)) ^ 2 ≤ (M ^ 2 * ε ^ 3) * ‖g‖ ^ 2 := by
    have hsq_lb : (ε * (I / 2)) ^ 2 ≤ (@inner ℝ L2Unit _ f (T g)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinner_lb 2
    have hmul_ub : ‖T f‖ ^ 2 * ‖g‖ ^ 2 ≤ (M ^ 2 * ε ^ 3) * ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hTf_ub (sq_nonneg _)
    exact le_trans hsq_lb (le_trans hcs hmul_ub)
  have hstrict : ε * (M ^ 2 * ‖g‖ ^ 2) < (I / 2) ^ 2 := by
    have hden : 0 < 2 * (M ^ 2 * ‖g‖ ^ 2 + 1) := by positivity
    have h1 : ε * (2 * (M ^ 2 * ‖g‖ ^ 2 + 1)) ≤ (I / 2) ^ 2 :=
      (le_div_iff₀ hden).mp hε_contra
    have hlt : M ^ 2 * ‖g‖ ^ 2 < 2 * (M ^ 2 * ‖g‖ ^ 2 + 1) := by
      have hnn : 0 ≤ M ^ 2 * ‖g‖ ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt hε_pos) h1
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
  have hstrict2 : (M ^ 2 * ε ^ 3) * ‖g‖ ^ 2 < (ε * (I / 2)) ^ 2 := by
    calc (M ^ 2 * ε ^ 3) * ‖g‖ ^ 2
        = ε ^ 2 * (ε * (M ^ 2 * ‖g‖ ^ 2)) := by ring
      _ < ε ^ 2 * (I / 2) ^ 2 := mul_lt_mul_of_pos_left hstrict hε2_pos
      _ = (ε * (I / 2)) ^ 2 := by ring
  exact absurd hmain_ineq (not_le_of_gt hstrict2)

end OMA.P_mo_429987

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429987.main) := OMA.P_mo_429987.disproof_main
