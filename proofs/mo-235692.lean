import OMAStatements.S_mo_235692

open MeasureTheory Filter Metric Set Topology Complex Real MeromorphicOn
open scoped FourierTransform ComplexConjugate

namespace MO235692Aux

/-! ### Part 0: Measurability and Linear-Equiv helpers -/

private lemma measurable_indicator_of_continuousOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) :
    Measurable ((Icc a b).indicator f) := by
  intro s hs
  have hpre : (Icc a b).indicator f ⁻¹' s =
      (Icc a b ∩ f ⁻¹' s) ∪ ((Icc a b)ᶜ ∩ ((fun _ : ℝ ↦ (0 : ℝ)) ⁻¹' s)) := by
    ext x
    by_cases hx : x ∈ Icc a b
    · simp [hx]
    · simp [hx]
  rw [hpre]
  apply MeasurableSet.union
  · have hcomp : Measurable (fun x : Icc a b ↦ f x) :=
      (continuousOn_iff_continuous_domRestrict.mp hf).measurable
    have hsub : MeasurableSet ((fun x : Icc a b ↦ f x) ⁻¹' s) := hcomp hs
    have himg : MeasurableSet (((↑) : Icc a b → ℝ) '' ((fun x : Icc a b ↦ f x) ⁻¹' s)) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hsub
    convert himg using 1
    ext x
    simp only [mem_inter_iff, mem_Icc, mem_preimage, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  · exact measurableSet_Icc.compl.inter (measurable_const hs)

private def shearSubEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - p.1)
  invFun p := (p.1, p.2 + p.1)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst)

private lemma measurePreserving_shearSub :
    MeasurePreserving shearSubEquiv (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (shearSubEquiv : ℝ × ℝ → ℝ × ℝ) := shearSubEquiv.measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  congr 1; ext u
  have hsec : MeasurableSet (Prod.mk u ⁻¹' s) := measurable_prodMk_left hs
  have hpre : Prod.mk u ⁻¹' (shearSubEquiv ⁻¹' s) =
      (fun t : ℝ ↦ t - u) ⁻¹' (Prod.mk u ⁻¹' s) := rfl
  rw [hpre]
  exact (MeasureTheory.measurePreserving_sub_right volume u).measure_preimage hsec.nullMeasurableSet

private def linEEquiv : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun p := (p.1, 2 * p.1 - p.2)
  invFun p := (p.1, 2 * p.1 - p.2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring
  measurable_toFun := measurable_fst.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd)
  measurable_invFun := measurable_fst.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd)

private lemma linEEquiv_apply (p : ℝ × ℝ) : linEEquiv p = (p.1, 2 * p.1 - p.2) := rfl

private lemma measurePreserving_linE :
    MeasurePreserving linEEquiv (volume.prod volume) (volume.prod volume) := by
  have hm : Measurable (linEEquiv : ℝ × ℝ → ℝ × ℝ) := linEEquiv.measurable
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs), Measure.prod_apply hs]
  congr 1; ext y
  have hsec : MeasurableSet (Prod.mk y ⁻¹' s) := measurable_prodMk_left hs
  have hpre : Prod.mk y ⁻¹' (linEEquiv ⁻¹' s) =
      (fun t : ℝ ↦ 2 * y - t) ⁻¹' (Prod.mk y ⁻¹' s) := rfl
  rw [hpre]
  exact (Measure.measurePreserving_sub_left volume (2 * y)).measure_preimage hsec.nullMeasurableSet

private lemma circleIntegrable_indicator {f : ℂ → ℝ} {S : Set ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hS : MeasurableSet S) :
    CircleIntegrable (S.indicator f) c R := by
  have hpre : MeasurableSet (circleMap c R ⁻¹' S) := (continuous_circleMap c R).measurable hS
  have heq : (fun θ ↦ S.indicator f (circleMap c R θ)) =
      (circleMap c R ⁻¹' S).indicator (fun θ ↦ f (circleMap c R θ)) := by
    ext θ; by_cases h : circleMap c R θ ∈ S <;> simp [h]
  refine ⟨?_, ?_⟩ <;> rw [heq]
  · exact hf.1.indicator hpre
  · exact hf.2.indicator hpre

private lemma finite_zeros_on_sphere {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c w : ℂ} {R : ℝ}
    (hw : w ∈ ball c R) (hFw : F w ≠ 0) :
    {z ∈ sphere c R | F z = 0}.Finite := by
  have hF_an : AnalyticOnNhd ℂ F (closedBall c R) := fun z _ ↦ hF.analyticAt z
  have hF_mer : MeromorphicOn F (closedBall c R) := hF_an.meromorphicOn
  have hconn : IsPreconnected (closedBall c R) := (convex_closedBall c R).isPreconnected
  have hdisc : (divisor F (closedBall c R)).support.Finite :=
    (divisor F (closedBall c R)).finiteSupport (isCompact_closedBall c R)
  apply hdisc.subset
  intro z ⟨hz, hFz⟩
  have hCB : z ∈ closedBall c R := sphere_subset_closedBall hz
  have hne_top : meromorphicOrderAt F z ≠ ⊤ :=
    (hF_mer.exists_meromorphicOrderAt_ne_top_iff_forall
      ⟨⟨w, ball_subset_closedBall hw⟩, hconn⟩).mp
      ⟨⟨w, ball_subset_closedBall hw⟩, by
        rw [(hF.analyticAt w).meromorphicOrderAt_eq, (hF.analyticAt w).analyticOrderAt_eq_zero.mpr hFw]
        simp⟩ ⟨z, hCB⟩
  have hord_ne : analyticOrderAt F z ≠ ⊤ := by
    intro htop; rw [(hF.analyticAt z).meromorphicOrderAt_eq, htop] at hne_top; simp at hne_top
  have hdiv : divisor F (closedBall c R) z ≠ 0 := by
    rw [hF_an.divisor_apply hCB]
    intro h0
    cases hord : analyticOrderAt F z with
    | top => exact hord_ne hord
    | coe n =>
      rw [hord] at h0
      simp at h0
      subst h0
      exact (hF.analyticAt z).analyticOrderAt_eq_zero.mp hord hFz
  exact Function.mem_support.mpr hdiv

private noncomputable def sgn (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

private lemma measurable_sgn : Measurable sgn := by
  unfold sgn
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_sgn_le_one (x : ℝ) : |sgn x| ≤ 1 := by
  unfold sgn
  split_ifs <;> norm_num

/-! ### Part 1: Phragmen Bounded-Moments Lemma -/

private lemma one_sub_exp_neg_eq_tsum (u : ℝ) :
    1 - Real.exp (-u) = ∑' k : ℕ, (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hsum : HasSum (fun n : ℕ ↦ (-u) ^ n / (n.factorial : ℝ)) (Real.exp (-u)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (-u)
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (-u) ^ n / (n.factorial : ℝ)) 1).mpr hsum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  have hneg : HasSum (fun k : ℕ ↦ -((-u) ^ (k + 1) / ((k + 1).factorial : ℝ))) (1 - Real.exp (-u)) := by
    simpa [neg_sub] using hshift.neg
  have heq : (fun k : ℕ ↦ -((-u) ^ (k + 1) / ((k + 1).factorial : ℝ))) =
      (fun k : ℕ ↦ (-1 : ℝ) ^ k * u ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    ext k
    rw [neg_eq_neg_one_mul u, mul_pow, pow_succ', mul_assoc]
    ring
  rw [heq] at hneg
  exact hneg.tsum_eq.symm

private lemma tsum_pow_succ_div_factorial (r : ℝ) :
    ∑' k : ℕ, r ^ (k + 1) / ((k + 1).factorial : ℝ) = Real.exp r - 1 := by
  have hsum : HasSum (fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp r
  have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ r ^ n / (n.factorial : ℝ)) 1).mpr hsum
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hshift
  exact hshift.tsum_eq

private lemma eq_zero_of_exp_moments_bounded {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 T))
    (hbound : ∀ n : ℕ, 0 < n → |∫ t in (0 : ℝ)..T, Real.exp ((n : ℝ) * t) * h t| ≤ M) :
    ∀ t ∈ Icc 0 T, h t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  set B : ℝ := max C 0
  have hB : ∀ t ∈ Icc 0 T, |h t| ≤ B := fun t ht ↦ (hC t ht).trans (le_max_left _ _)
  have hint_zero : ∀ x ∈ Ioo 0 T, ∫ t in x..T, h t = 0 := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hxT : x < T := hx.2
    let ψ : ℕ → ℝ → ℝ := fun n t ↦ 1 - Real.exp (-Real.exp (((n + 1 : ℕ) : ℝ) * (t - x)))
    have hlim_rhs : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, ψ n t * h t)
        atTop (nhds (∫ t in x..T, h t)) := by
      have htarget : ∫ t in x..T, h t = ∫ t in (0 : ℝ)..T, (Ioi x).indicator h t := by
        rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hxT.le]
        rw [MeasureTheory.integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        congr 2
        ext t
        simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hx0.trans h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [htarget]
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
      · exact Eventually.of_forall fun n ↦ by
          have hcont : ContinuousOn (fun t ↦ ψ n t * h t) (Icc 0 T) :=
            (Continuous.continuousOn (by fun_prop)).mul hh
          exact (hcont.mono (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
            measurableSet_uIoc
      · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun t ht ↦ by
          rw [uIoc_of_le hT.le] at ht
          have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_mul]
          have hψ0 : 0 ≤ ψ n t := by
            simp only [ψ, sub_nonneg]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.exp_nonneg _))
          have hψ1 : ψ n t ≤ 1 := by
            simp only [ψ, sub_le_self_iff]
            exact Real.exp_nonneg _
          calc |ψ n t| * |h t| = ψ n t * |h t| := by rw [abs_of_nonneg hψ0]
            _ ≤ 1 * B := mul_le_mul hψ1 (hB t ht') (abs_nonneg _) zero_le_one
            _ = B := one_mul B
      · exact intervalIntegrable_const
      · have hae : ∀ᵐ t ∂volume, t ≠ x := by
          rw [ae_iff]
          simp [measure_singleton]
        filter_upwards [hae] with t ht _
        rcases lt_or_gt_of_ne ht with hlt | hgt
        · rw [Set.indicator_of_notMem (show t ∉ Ioi x from not_lt.mpr hlt.le)]
          have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (t - x)) atTop atBot := by
            have hneg : t - x < 0 := sub_neg.mpr hlt
            have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
            simpa [mul_comm] using hnat.atTop_mul_const_of_neg hneg
          have h2 : Tendsto (fun n : ℕ ↦ Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp h1
          have h3 : Tendsto (fun n : ℕ ↦ ψ n t) atTop (nhds 0) := by
            have h2' : Tendsto (fun n : ℕ ↦ -Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop (nhds 0) := by
              simpa using h2.neg
            have := (Real.continuous_exp.tendsto 0).comp h2'
            simpa [ψ] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
          simpa using h3.mul_const (h t)
        · rw [Set.indicator_of_mem (show t ∈ Ioi x from hgt)]
          have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (t - x)) atTop atTop := by
            have hpos : 0 < t - x := sub_pos.mpr hgt
            have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
              tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
            simpa [mul_comm] using hnat.atTop_mul_const hpos
          have h2 : Tendsto (fun n : ℕ ↦ -Real.exp (((n + 1 : ℕ) : ℝ) * (t - x))) atTop atBot :=
            tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
          have h3 : Tendsto (fun n : ℕ ↦ ψ n t) atTop (nhds 1) := by
            have := Real.tendsto_exp_atBot.comp h2
            simpa [ψ] using tendsto_const_nhds.sub this
          simpa using h3.mul_const (h t)
    have hbound_n : ∀ n : ℕ, |∫ t in (0 : ℝ)..T, ψ n t * h t| ≤
        M * (Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1) := by
      intro n
      let m : ℕ := n + 1
      let F : ℕ → ℝ → ℝ := fun k t ↦
        (-1 : ℝ) ^ k * Real.exp (((k + 1) * m : ℕ) * (t - x)) / ((k + 1).factorial : ℝ) * h t
      have hpt : ∀ t, ψ n t * h t = ∑' k : ℕ, F k t := by
        intro t
        have h1 := one_sub_exp_neg_eq_tsum (Real.exp ((m : ℝ) * (t - x)))
        simp only [ψ, m]
        rw [h1, ← tsum_mul_right]
        congr 1; ext k
        simp only [F, Nat.cast_mul, ← Real.exp_nat_mul]
        ring
      have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioc 0 T) volume := by
        intro k
        have hcont : ContinuousOn (F k) (Icc 0 T) :=
          (Continuous.continuousOn (by fun_prop)).mul hh
        exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      let bnd : ℕ → ℝ := fun k ↦
        (Real.exp ((m : ℝ) * T)) ^ (k + 1) / ((k + 1).factorial : ℝ) * (B * T)
      have hbnd_sum : Summable bnd := by
        have hs : Summable (fun k : ℕ ↦ (Real.exp ((m : ℝ) * T)) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
          exact (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial _)
        exact hs.mul_right (B * T)
      have hF_norm : ∀ k : ℕ, ∫ t in Ioc 0 T, ‖F k t‖ ≤ bnd k := by
        intro k
        have hle : ∀ t ∈ Ioc 0 T, ‖F k t‖ ≤
            (Real.exp ((m : ℝ) * T)) ^ (k + 1) / ((k + 1).factorial : ℝ) * B := by
          intro t ht
          have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
          simp only [F, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, Real.abs_exp, Nat.abs_cast]
          have hexp_le : Real.exp (((k + 1) * m : ℕ) * (t - x)) ≤ (Real.exp ((m : ℝ) * T)) ^ (k + 1) := by
            rw [← Real.exp_nat_mul]
            apply Real.exp_le_exp.mpr
            push_cast
            have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
            have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
            have htx : t - x ≤ T := by linarith [ht'.2, hx0]
            have hmtx : (m : ℝ) * (t - x) ≤ (m : ℝ) * T := mul_le_mul_of_nonneg_left htx hm0
            nlinarith
          have hfac : (0 : ℝ) ≤ ((k + 1).factorial : ℝ) := by positivity
          exact mul_le_mul (div_le_div_of_nonneg_right hexp_le hfac) (hB t ht') (abs_nonneg _)
            (div_nonneg (by positivity) hfac)
        calc ∫ t in Ioc 0 T, ‖F k t‖
            ≤ ∫ _ in Ioc 0 T, ((Real.exp ((m : ℝ) * T)) ^ (k + 1) / ((k + 1).factorial : ℝ) * B) := by
              apply MeasureTheory.setIntegral_mono_on (hF_int k).norm
                (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                measurableSet_Ioc hle
          _ = bnd k := by
              rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
                ENNReal.toReal_ofReal hT.le, smul_eq_mul]
              simp only [bnd]; ring
      have hswap : ∫ t in (0 : ℝ)..T, ψ n t * h t = ∑' k : ℕ, ∫ t in (0 : ℝ)..T, F k t := by
        simp_rw [intervalIntegral.integral_of_le hT.le, hpt]
        exact (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int
          (hbnd_sum.of_nonneg_of_le (fun k ↦ MeasureTheory.integral_nonneg (fun _ ↦ norm_nonneg _))
            hF_norm)).symm
      rw [hswap]
      have hterm : ∀ k : ℕ, ‖∫ t in (0 : ℝ)..T, F k t‖ ≤
          M * ((Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        intro k
        have heq_int : ∫ t in (0 : ℝ)..T, F k t =
            ((-1 : ℝ) ^ k * Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) / ((k + 1).factorial : ℝ)) *
              ∫ t in (0 : ℝ)..T, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * h t := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1; ext t
          simp only [F]
          have hexp : Real.exp ((((k + 1) * m : ℕ) : ℝ) * (t - x)) =
              Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) * Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
        rw [heq_int, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, Real.abs_exp, Nat.abs_cast]
        have hkm_pos : 0 < (k + 1) * m := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos n)
        have hmb := hbound ((k + 1) * m) hkm_pos
        have hexp_eq : Real.exp (-(((k + 1) * m : ℕ) : ℝ) * x) =
            (Real.exp (-(m : ℝ) * x)) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1; push_cast; ring
        rw [hexp_eq]
        calc (Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ) *
              |∫ t in (0 : ℝ)..T, Real.exp ((((k + 1) * m : ℕ) : ℝ) * t) * h t|
            ≤ (Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ) * M := by
              gcongr
          _ = M * ((Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by ring
      have hs_rhs : Summable (fun k : ℕ ↦
          M * ((Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial _)).mul_left M
      have hs_lhs : Summable (fun k : ℕ ↦ ‖∫ t in (0 : ℝ)..T, F k t‖) :=
        hs_rhs.of_nonneg_of_le (fun k ↦ norm_nonneg _) hterm
      calc |∑' k : ℕ, ∫ t in (0 : ℝ)..T, F k t|
          = ‖∑' k : ℕ, ∫ t in (0 : ℝ)..T, F k t‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' k : ℕ, ‖∫ t in (0 : ℝ)..T, F k t‖ := norm_tsum_le_tsum_norm hs_lhs
        _ ≤ ∑' k : ℕ, M * ((Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
            hs_lhs.tsum_le_tsum hterm hs_rhs
        _ = M * ∑' k : ℕ, (Real.exp (-(m : ℝ) * x)) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
            tsum_mul_left
        _ = M * (Real.exp (Real.exp (-(m : ℝ) * x)) - 1) := by
            rw [tsum_pow_succ_div_factorial]
    have hlim_zero : Tendsto (fun n : ℕ ↦ ∫ t in (0 : ℝ)..T, ψ n t * h t) atTop (nhds 0) := by
      have hupper : Tendsto (fun n : ℕ ↦
          M * (Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1)) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ) * x) atTop atBot := by
          have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
          have hneg : Tendsto (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp hnat
          exact hneg.atBot_mul_const hx0
        have h2 : Tendsto (fun n : ℕ ↦ Real.exp (-((n + 1 : ℕ) : ℝ) * x)) atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp h1
        have h3 : Tendsto (fun n : ℕ ↦ Real.exp (Real.exp (-((n + 1 : ℕ) : ℝ) * x)) - 1)
            atTop (nhds (Real.exp 0 - 1)) :=
          ((Real.continuous_exp.tendsto 0).comp h2).sub tendsto_const_nhds
        simpa using h3.const_mul M
      exact squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbound_n n) hupper
    exact tendsto_nhds_unique hlim_rhs hlim_zero
  have hzero_open : ∀ x ∈ Ioo 0 T, h x = 0 := by
    intro x hx
    have hmeas : StronglyMeasurableAtFilter h (𝓝 x) volume :=
      ⟨Ioo 0 T, Ioo_mem_nhds hx.1 hx.2,
        (hh.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have hderiv : HasDerivAt (fun y ↦ ∫ t in y..T, h t) (-h x) x := by
      apply intervalIntegral.integral_hasDerivAt_left
      · exact hh.intervalIntegrable_of_Icc hT.le |>.mono_set
          (by rw [uIcc_of_le hx.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc hx.1.le le_rfl)
      · exact hmeas
      · exact hh.continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hzero_nhds : (fun y ↦ ∫ t in y..T, h t) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hint_zero y hy
    have hderiv0 : HasDerivAt (fun y ↦ ∫ t in y..T, h t) 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hzero_nhds
    linarith [hderiv.unique hderiv0]
  intro t ht
  by_contra hnt
  have hnhds := hh t ht (isOpen_ne.mem_nhds hnt)
  rw [Filter.mem_map, mem_nhdsWithin] at hnhds
  obtain ⟨U, hUopen, htU, hUsub⟩ := hnhds
  have hcl : t ∈ closure (Ioo 0 T) := by rw [closure_Ioo hT.ne]; exact ht
  obtain ⟨s, hsU, hsIoo⟩ := mem_closure_iff.mp hcl U hUopen htU
  exact hUsub ⟨hsU, Ioo_subset_Icc_self hsIoo⟩ (hzero_open s hsIoo)

/-! ### Part 2: Poisson-Jensen Inequality for Entire Functions -/

private lemma blaschke_norm_sq_sub (R : ℝ) (a b : ℂ) :
    ‖(R : ℂ) ^ 2 - conj a * b‖ ^ 2 - R ^ 2 * ‖b - a‖ ^ 2 =
      (R ^ 2 - ‖a‖ ^ 2) * (R ^ 2 - ‖b‖ ^ 2) := by
  have h1 : ‖(R : ℂ) ^ 2 - conj a * b‖ ^ 2 = normSq ((R : ℂ) ^ 2 - conj a * b) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖b - a‖ ^ 2 = normSq (b - a) := (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖a‖ ^ 2 = normSq a := (Complex.normSq_eq_norm_sq _).symm
  have h4 : ‖b‖ ^ 2 = normSq b := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, h4]
  simp only [Complex.normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    sq, ofReal_re, ofReal_im]
  ring

private lemma circleAverage_poissonKernel_log_sub_ge {c w u : ℂ} {R : ℝ}
    (hw : w ∈ ball c R) (hu : u ∈ closedBall c R) (hneq : w ≠ u) :
    Real.log ‖w - u‖ ≤
      Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R := by
  have hR : 0 < R := pos_of_mem_ball hw
  rcases eq_or_lt_of_le (mem_closedBall.mp hu) with hsp | hba
  · have hu_sp : u ∈ sphere c R := mem_sphere.mpr hsp
    have hkey := circleAverage_re_herglotzRieszKernel_mul_log hu_sp hw
    have heq : (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) =
        (Complex.re ∘ herglotzRieszKernel c w) * (fun z ↦ Real.log ‖z - u‖) := by
      ext z
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    rw [heq, hkey]
  · have hu_b : ‖u - c‖ < R := by simpa [dist_eq_norm] using hba
    have hw_b : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
    let B : ℂ → ℂ := fun z ↦ ((R : ℂ) ^ 2 - conj (u - c) * (z - c)) / (R : ℂ)
    have hB_ne : ∀ z ∈ closedBall c R, B z ≠ 0 := by
      intro z hz
      have hz_b : ‖z - c‖ ≤ R := mem_closedBall_iff_norm.mp hz
      have hlt : ‖conj (u - c) * (z - c)‖ < ‖(R : ℂ) ^ 2‖ := by
        rw [norm_mul, RCLike.norm_conj, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
        nlinarith [norm_nonneg (u - c), norm_nonneg (z - c)]
      have hnum : (R : ℂ) ^ 2 - conj (u - c) * (z - c) ≠ 0 := by
        intro h0
        have heq := sub_eq_zero.mp h0
        rw [heq] at hlt
        exact lt_irrefl _ hlt
      exact div_ne_zero hnum (Complex.ofReal_ne_zero.mpr hR.ne')
    have hB_an : AnalyticOnNhd ℂ B (closedBall c R) := by
      intro z _
      apply AnalyticAt.div
      · fun_prop
      · exact analyticAt_const
      · exact Complex.ofReal_ne_zero.mpr hR.ne'
    have hB_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖B z‖) (closedBall c R) :=
      fun z hz ↦ (hB_an z hz).harmonicAt_log_norm (hB_ne z hz)
    have hB_sp : ∀ z ∈ sphere c R, ‖B z‖ = ‖z - u‖ := by
      intro z hz
      have hz_r : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
      have hsq : ‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ ^ 2 = R ^ 2 * ‖z - u‖ ^ 2 := by
        have hb := blaschke_norm_sq_sub R (u - c) (z - c)
        rw [hz_r, sub_self, mul_zero, sub_eq_zero] at hb
        simpa [sub_sub_sub_cancel_right] using hb
      have hnorm : ‖B z‖ = ‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ / R := by
        simp [B, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rw [hnorm, div_eq_iff hR.ne']
      have hfac : (‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ - ‖z - u‖ * R) *
          (‖(R : ℂ) ^ 2 - conj (u - c) * (z - c)‖ + ‖z - u‖ * R) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · nlinarith [norm_nonneg ((R : ℂ) ^ 2 - conj (u - c) * (z - c)), norm_nonneg (z - u)]
    have hcongr : Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R =
        Real.circleAverage (poissonKernel c w • fun z ↦ Real.log ‖B z‖) c R := by
      apply Real.circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hR] at hz
      simp [hB_sp z hz]
    rw [hcongr, hB_harm.circleAverage_poissonKernel_smul hw]
    have hBw_ge : ‖w - u‖ ≤ ‖B w‖ := by
      have hb := blaschke_norm_sq_sub R (u - c) (w - c)
      have hpos : 0 < (R ^ 2 - ‖u - c‖ ^ 2) * (R ^ 2 - ‖w - c‖ ^ 2) := by
        apply mul_pos <;> nlinarith [norm_nonneg (u - c), norm_nonneg (w - c)]
      have hsq : R ^ 2 * ‖w - u‖ ^ 2 ≤ ‖(R : ℂ) ^ 2 - conj (u - c) * (w - c)‖ ^ 2 := by
        have hsub : w - c - (u - c) = w - u := by ring
        rw [hsub] at hb
        linarith
      have hnorm : ‖B w‖ = ‖(R : ℂ) ^ 2 - conj (u - c) * (w - c)‖ / R := by
        simp [B, Complex.norm_real, Real.norm_of_nonneg hR.le]
      rw [hnorm, le_div_iff₀ hR]
      nlinarith [norm_nonneg ((R : ℂ) ^ 2 - conj (u - c) * (w - c)), norm_nonneg (w - u)]
    exact Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hneq)) hBw_ge

private lemma continuousOn_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c |R|) := by
  have hR : 0 < R := pos_of_mem_ball hw
  rw [abs_of_pos hR]
  intro z hz
  have hne : (z - c) - (w - c) ≠ 0 := by
    intro h0
    have heq : z = w := by linear_combination h0
    have h1 := mem_sphere_iff_norm.mp hz
    have h2 := mem_ball_iff_norm.mp hw
    rw [heq] at h1
    linarith
  apply ContinuousAt.continuousWithinAt
  unfold poissonKernel
  fun_prop (disch := exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))

private lemma circleIntegrable_poissonKernel_log_norm {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R := by
  have hlog : CircleIntegrable (fun z ↦ Real.log ‖F z‖) c R :=
    MeromorphicOn.circleIntegrable_log_norm (f := F) (fun z _ ↦ (hF.analyticAt z).meromorphicAt)
  exact (hlog.mul_continuousOn (continuousOn_poissonKernel hw)).congr (fun θ _ ↦ mul_comm _ _)

private lemma log_norm_le_circleAverage_poissonKernel_log_norm {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) (hFw : F w ≠ 0) :
    Real.log ‖F w‖ ≤
      Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R := by
  have hR : 0 < R := pos_of_mem_ball hw
  let CB := closedBall c |R|
  have hCB : CB = closedBall c R := by simp [CB, abs_of_pos hR]
  have hF_an : AnalyticOnNhd ℂ F CB := fun z _ ↦ hF.analyticAt z
  have hF_mer : MeromorphicOn F CB := hF_an.meromorphicOn
  have hw_CB : w ∈ CB := hCB ▸ ball_subset_closedBall hw
  have hF_ne_top : ∀ u : CB, meromorphicOrderAt F u ≠ ⊤ := by
    intro ⟨u, hu⟩
    have hconn : IsPreconnected CB := (convex_closedBall c |R|).isPreconnected
    exact (hF_mer.exists_meromorphicOrderAt_ne_top_iff_forall ⟨⟨w, hw_CB⟩, hconn⟩).mp
      ⟨⟨w, hw_CB⟩, by
        rw [(hF_an w hw_CB).meromorphicOrderAt_eq, (hF_an w hw_CB).analyticOrderAt_eq_zero.mpr hFw]
        simp⟩ ⟨u, hu⟩
  have hfin : (divisor F CB).support.Finite := (divisor F CB).finiteSupport (isCompact_closedBall c |R|)
  obtain ⟨g, h₁g, h₂g, h₃g⟩ := hF_mer.extract_zeros_poles hF_ne_top hfin
  have h₄g := MeromorphicOn.extract_zeros_poles_log h₂g h₃g
  have hpk_cont := continuousOn_poissonKernel hw
  have hpk_int_log : ∀ u : ℂ,
      CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R := by
    intro u
    exact circleIntegrable_poissonKernel_log_norm (differentiable_id.sub (differentiable_const u)) hw
  have havg_eq :
      Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) c R =
        (∑ u ∈ hfin.toFinset, (divisor F CB u : ℝ) *
          Real.circleAverage (fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) c R) +
        Real.log ‖g w‖ := by
    have hcongr : (fun z ↦ poissonKernel c w z * Real.log ‖F z‖) =ᶠ[codiscreteWithin (sphere c |R|)]
        ((∑ u ∈ hfin.toFinset, fun z ↦
            (divisor F CB u : ℝ) * (poissonKernel c w z * Real.log ‖z - u‖)) +
          fun z ↦ poissonKernel c w z * Real.log ‖g z‖) := by
      filter_upwards [codiscreteWithin_mono sphere_subset_closedBall h₄g] with z hz
      simp only [Pi.add_apply] at hz ⊢
      rw [hz, mul_add]
      congr 1
      rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun u hu ↦ by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Function.mem_support.mpr (fun h0 ↦ hu (by funext _; simp [h0])))]
      simp only [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    rw [Real.circleAverage_congr_codiscreteWithin hcongr hR.ne']
    have hsum_int : CircleIntegrable
        (∑ u ∈ hfin.toFinset, fun z ↦ (divisor F CB u : ℝ) * (poissonKernel c w z * Real.log ‖z - u‖))
        c R :=
      CircleIntegrable.sum hfin.toFinset (fun u _ ↦ (hpk_int_log u).const_mul _)
    have hg_int : CircleIntegrable (fun z ↦ poissonKernel c w z * Real.log ‖g z‖) c R := by
      have hg_cont : ContinuousOn (fun z ↦ Real.log ‖g z‖) (sphere c R) := by
        intro z hz
        have hz' : z ∈ sphere c |R| := by rwa [abs_of_pos hR]
        have hzg : g z ≠ 0 := h₂g ⟨z, sphere_subset_closedBall hz'⟩
        have hza : ContinuousAt g z := (h₁g z (sphere_subset_closedBall hz')).continuousAt
        exact (hza.norm.log (norm_ne_zero_iff.mpr hzg)).continuousWithinAt
      have hpk_cont' : ContinuousOn (poissonKernel c w) (sphere c R) := by
        rwa [abs_of_pos hR] at hpk_cont
      exact (hpk_cont'.mul hg_cont).circleIntegrable hR.le
    rw [Real.circleAverage_add hsum_int hg_int,
      Real.circleAverage_sum (f := fun u z ↦ (divisor F CB u : ℝ) * (poissonKernel c w z * Real.log ‖z - u‖))
        (fun u _ ↦ (hpk_int_log u).const_mul _)]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (divisor F CB u : ℝ))
        (f := fun z ↦ poissonKernel c w z * Real.log ‖z - u‖) (c := c) (R := R)
    · have hg_harm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖g z‖) (closedBall c R) :=
        fun z hz ↦ (h₁g z (hCB ▸ hz)).harmonicAt_log_norm (h₂g ⟨z, hCB ▸ hz⟩)
      rw [← hg_harm.circleAverage_poissonKernel_smul hw]
      congr 1
  have hlog_Fw : Real.log ‖F w‖ =
      (∑ u ∈ hfin.toFinset, (divisor F CB u : ℝ) * Real.log ‖w - u‖) + Real.log ‖g w‖ := by
    have ht0 : w ∈ CB := hw_CB
    have ht1 : AccPt w (𝓟 CB) := by
      apply accPt_iff_frequently_nhdsNE.mpr
      apply compl_notMem
      apply mem_nhdsWithin.mpr
      refine ⟨ball c |R|, isOpen_ball, by rwa [abs_of_pos hR], fun z ⟨hz, _⟩ ↦ ball_subset_closedBall hz⟩
    have htrail := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt_extract_zeros_poles
      hfin ht0 ht1 (hF_mer w ht0) (h₁g w ht0) (h₂g ⟨w, ht0⟩) h₃g
    rw [(hF_an w ht0).meromorphicTrailingCoeffAt_of_ne_zero hFw] at htrail
    have hsum_eq : ∑ᶠ u, (divisor F CB u : ℝ) * Real.log ‖w - u‖ =
        ∑ u ∈ hfin.toFinset, (divisor F CB u : ℝ) * Real.log ‖w - u‖ := by
      rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (fun u hu ↦ by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact Function.mem_support.mpr (fun h0 ↦ hu (by simp [h0])))]
    linarith
  rw [havg_eq, hlog_Fw]
  refine add_le_add (Finset.sum_le_sum fun u hu ↦ ?_) le_rfl
  have hu_supp : u ∈ (divisor F CB).support := hfin.mem_toFinset.mp hu
  have hu_CB : u ∈ closedBall c R := hCB ▸ (divisor F CB).supportWithinDomain hu_supp
  have hD_nonneg : (0 : ℝ) ≤ (divisor F CB u : ℝ) := by
    exact_mod_cast hF_an.divisor_nonneg u
  have hwu : w ≠ u := by
    intro h0
    subst h0
    have hdw : divisor F CB w = 0 := by
      rw [hF_an.divisor_apply hw_CB, (hF_an w hw_CB).analyticOrderAt_eq_zero.mpr hFw]
      simp
    exact hu_supp hdw
  exact mul_le_mul_of_nonneg_left (circleAverage_poissonKernel_log_sub_ge hw hu_CB hwu) hD_nonneg

/-! ### Part 3: Local Titchmarsh Convolution Theorem -/

private lemma differentiable_laplace_interval {T : ℝ} (hT : 0 < T) {A : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) :
    Differentiable ℂ (fun z : ℂ ↦ ∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)) := by
  intro z₀
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  let B : ℝ := max C 0
  have hB : ∀ u ∈ Icc 0 T, ‖A u‖ ≤ B := fun u hu ↦ (hC u hu).trans (le_max_left _ _)
  let F : ℂ → ℝ → ℂ := fun z u ↦ Complex.exp (-z * (u : ℂ)) * (A u : ℂ)
  let F' : ℂ → ℝ → ℂ := fun z u ↦ -(u : ℂ) * Complex.exp (-z * (u : ℂ)) * (A u : ℂ)
  have hderiv : HasDerivAt (fun z ↦ ∫ u in (0 : ℝ)..T, F z u) (∫ u in (0 : ℝ)..T, F' z₀ u) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (bound := fun _ ↦ T * Real.exp ((‖z₀‖ + 1) * T) * B) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun z ↦
        ((Continuous.continuousOn (by fun_prop)).mul
          (Complex.continuous_ofReal.comp_continuousOn hA)).mono
          (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self) |>.aestronglyMeasurable
          measurableSet_uIoc
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn hA)).intervalIntegrable_of_Icc hT.le
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        (Complex.continuous_ofReal.comp_continuousOn hA)).mono
        (by rw [uIoc_of_le hT.le]; exact Ioc_subset_Icc_self) |>.aestronglyMeasurable
        measurableSet_uIoc
    · exact Eventually.of_forall fun u hu z hz ↦ by
        rw [uIoc_of_le hT.le] at hu
        have hu' : u ∈ Icc 0 T := Ioc_subset_Icc_self hu
        have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hdist : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
          linarith [norm_sub_norm_le z z₀]
        simp only [F', norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hu'.1,
          Complex.norm_exp]
        have hre : (-z * (u : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
          have h1 : (-z * (u : ℂ)).re = -z.re * u := by simp
          rw [h1]
          have h2 : -z.re ≤ ‖z‖ := (neg_le_abs z.re).trans (Complex.abs_re_le_norm z)
          nlinarith [hu'.1, hu'.2, norm_nonneg z₀]
        have hstep1 : u * Real.exp (-z * (u : ℂ)).re ≤ T * Real.exp ((‖z₀‖ + 1) * T) :=
          mul_le_mul hu'.2 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) hT.le
        exact mul_le_mul hstep1 (hB u hu') (norm_nonneg _) (by positivity)
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun u _ z _ ↦ by
        have h1 : HasDerivAt (fun w : ℂ ↦ -w * (u : ℂ)) (-(u : ℂ)) z := by
          simpa using (hasDerivAt_id z).neg.mul_const (u : ℂ)
        have h2 := (h1.cexp).mul_const (A u : ℂ)
        have heq : Complex.exp (-z * (u : ℂ)) * -(u : ℂ) * (A u : ℂ) = F' z u := by
          dsimp only [F']; ring
        rwa [heq] at h2
  exact hderiv.differentiableAt

private lemma exists_nat_exp_lt_laplace {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) (hεT : ε ≤ T)
    {A : ℝ → ℝ} (hA : ContinuousOn A (Icc 0 T))
    (hMA : 0 < ∫ u in (0 : ℝ)..T, |A u|)
    (hA_nz : ∃ u ∈ Ioo 0 ε, A u ≠ 0) :
    ∃ n : ℕ, 0 < n ∧
      Real.exp (-ε * (n : ℝ)) <
        ‖(((∫ u in (0 : ℝ)..T, |A u|) : ℝ) : ℂ)⁻¹ *
          ∫ u in (0 : ℝ)..T, Complex.exp (-(n : ℂ) * (u : ℂ)) * (A u : ℂ)‖ := by
  by_contra hno
  push Not at hno
  let M_A : ℝ := ∫ u in (0 : ℝ)..T, |A u|
  let h : ℝ → ℝ := fun w ↦ A (ε - w)
  have hh_cont : ContinuousOn h (Icc 0 ε) := by
    refine hA.comp (continuous_const.sub continuous_id).continuousOn fun w hw ↦ ?_
    exact ⟨by linarith [hw.2], by linarith [hw.1, hεT]⟩
  have hbound : ∀ n : ℕ, 0 < n → |∫ w in (0 : ℝ)..ε, Real.exp ((n : ℝ) * w) * h w| ≤ 2 * M_A := by
    intro n hn
    have hn_le := hno n hn
    have hlap_real :
        ∫ u in (0 : ℝ)..T, Complex.exp (-(n : ℂ) * (u : ℂ)) * (A u : ℂ) =
          Complex.ofReal (∫ u in (0 : ℝ)..T, Real.exp (-(n : ℝ) * u) * A u) := by
      have heq_fn : (fun u : ℝ ↦ Complex.exp (-(n : ℂ) * (u : ℂ)) * (A u : ℂ)) =
          (fun u : ℝ ↦ Complex.ofReal (Real.exp (-(n : ℝ) * u) * A u)) := by
        ext u; push_cast; rfl
      rw [heq_fn]
      exact intervalIntegral.integral_ofReal
    rw [hlap_real, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hMA.le, Real.norm_eq_abs, inv_mul_le_iff₀ hMA] at hn_le
    have hscaled : |∫ u in (0 : ℝ)..T, Real.exp ((n : ℝ) * (ε - u)) * A u| ≤ M_A := by
      have heq : ∫ u in (0 : ℝ)..T, Real.exp ((n : ℝ) * (ε - u)) * A u =
          Real.exp (ε * (n : ℝ)) * ∫ u in (0 : ℝ)..T, Real.exp (-(n : ℝ) * u) * A u := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1; ext u
        rw [← mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [heq, abs_mul, Real.abs_exp]
      calc Real.exp (ε * (n : ℝ)) * |∫ u in (0 : ℝ)..T, Real.exp (-(n : ℝ) * u) * A u|
          ≤ Real.exp (ε * (n : ℝ)) * (M_A * Real.exp (-ε * (n : ℝ))) := by gcongr
        _ = M_A * (Real.exp (ε * (n : ℝ)) * Real.exp (-ε * (n : ℝ))) := by ring
        _ = M_A := by rw [← Real.exp_add]; simp
    have hint_all : IntervalIntegrable (fun u ↦ Real.exp ((n : ℝ) * (ε - u)) * A u) volume 0 T :=
      ((Continuous.continuousOn (by fun_prop)).mul hA).intervalIntegrable_of_Icc hT.le
    have hsplit : ∫ u in (0 : ℝ)..T, Real.exp ((n : ℝ) * (ε - u)) * A u =
        (∫ u in (0 : ℝ)..ε, Real.exp ((n : ℝ) * (ε - u)) * A u) +
        (∫ u in ε..T, Real.exp ((n : ℝ) * (ε - u)) * A u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (by rw [uIcc_of_le hε.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hεT))
        (hint_all.mono_set (by rw [uIcc_of_le hεT, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hε.le))).symm
    have htail : |∫ u in ε..T, Real.exp ((n : ℝ) * (ε - u)) * A u| ≤ M_A := by
      calc |∫ u in ε..T, Real.exp ((n : ℝ) * (ε - u)) * A u|
          ≤ ∫ u in ε..T, |Real.exp ((n : ℝ) * (ε - u)) * A u| :=
            intervalIntegral.abs_integral_le_integral_abs hεT
        _ ≤ ∫ u in ε..T, |A u| := by
            apply intervalIntegral.integral_mono_on hεT
            · exact ((Continuous.continuousOn (by fun_prop)).mul hA).abs.intervalIntegrable_of_Icc hT.le
                |>.mono_set (by rw [uIcc_of_le hεT, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hε.le)
            · exact hA.abs.intervalIntegrable_of_Icc hT.le
                |>.mono_set (by rw [uIcc_of_le hεT, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hε.le)
            · intro u hu
              rw [abs_mul, Real.abs_exp]
              have hexp1 : Real.exp ((n : ℝ) * (ε - u)) ≤ 1 :=
                Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
                  (sub_nonpos.mpr hu.1))
              nlinarith [abs_nonneg (A u)]
        _ ≤ ∫ u in (0 : ℝ)..T, |A u| := by
            have h0ε : 0 ≤ ∫ u in (0 : ℝ)..ε, |A u| :=
              intervalIntegral.integral_nonneg hε.le (fun _ _ ↦ abs_nonneg _)
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              ((hA.abs.intervalIntegrable_of_Icc (μ := volume) hT.le).mono_set
                (by rw [uIcc_of_le hε.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hεT))
              ((hA.abs.intervalIntegrable_of_Icc (μ := volume) hT.le).mono_set
                (by rw [uIcc_of_le hεT, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hε.le))
            linarith
    have hsub : ∫ w in (0 : ℝ)..ε, Real.exp ((n : ℝ) * w) * h w =
        ∫ u in (0 : ℝ)..ε, Real.exp ((n : ℝ) * (ε - u)) * A u := by
      simpa [h] using (intervalIntegral.integral_comp_sub_left
        (fun w ↦ Real.exp ((n : ℝ) * w) * A (ε - w)) ε (a := (0 : ℝ)) (b := ε)).symm
    rw [hsub]
    have htri : |∫ u in (0 : ℝ)..ε, Real.exp ((n : ℝ) * (ε - u)) * A u| ≤
        |∫ u in (0 : ℝ)..T, Real.exp ((n : ℝ) * (ε - u)) * A u| +
        |∫ u in ε..T, Real.exp ((n : ℝ) * (ε - u)) * A u| := by
      have heq : ∫ u in (0 : ℝ)..ε, Real.exp ((n : ℝ) * (ε - u)) * A u =
          (∫ u in (0 : ℝ)..T, Real.exp ((n : ℝ) * (ε - u)) * A u) -
          (∫ u in ε..T, Real.exp ((n : ℝ) * (ε - u)) * A u) := by linarith
      rw [heq]
      exact abs_sub _ _
    linarith
  have hzero := eq_zero_of_exp_moments_bounded hε (by linarith) hh_cont hbound
  obtain ⟨u, hu, hAu⟩ := hA_nz
  have hmem : ε - u ∈ Icc 0 ε := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hz := hzero (ε - u) hmem
  simp only [h, sub_sub_cancel] at hz
  exact hAu hz

private lemma poisson_kernel_comparison {M R x : ℝ} (hM10 : 10 ≤ M) (hR : R = 10 * M ^ 2)
    (hx1 : 1 ≤ x) (hxM : x ≤ M / 10) {z : ℂ} (hz : z ∈ sphere (R : ℂ) R) (hzM : M ≤ ‖z‖) :
    (x / 4) * poissonKernel (R : ℂ) (1 : ℂ) z ≤ poissonKernel (R : ℂ) (x : ℂ) z := by
  unfold poissonKernel
  have hR_pos : 0 < R := by rw [hR]; positivity
  have hzr : ‖z - (R : ℂ)‖ = R := mem_sphere_iff_norm.mp hz
  rw [hzr]
  have hnum_x : R ^ 2 - ‖(x : ℂ) - (R : ℂ)‖ ^ 2 = 2 * R * x - x ^ 2 := by
    have h1 : (x : ℂ) - (R : ℂ) = ((x - R : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hnum_1 : R ^ 2 - ‖(1 : ℂ) - (R : ℂ)‖ ^ 2 = 2 * R - 1 := by
    have h1 : (1 : ℂ) - (R : ℂ) = ((1 - R : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
  have hsub_x : (z - (R : ℂ)) - ((x : ℂ) - (R : ℂ)) = z - (x : ℂ) := by ring
  have hsub_1 : (z - (R : ℂ)) - ((1 : ℂ) - (R : ℂ)) = z - (1 : ℂ) := by ring
  rw [hnum_x, hnum_1, hsub_x, hsub_1]
  have hzx_le : ‖z - (x : ℂ)‖ ≤ (11 / 10 : ℝ) * ‖z‖ := by
    calc ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le z (x : ℂ)
      _ = ‖z‖ + x := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ ‖z‖ + M / 10 := by linarith
      _ ≤ (11 / 10 : ℝ) * ‖z‖ := by linarith
  have hz1_ge : (9 / 10 : ℝ) * ‖z‖ ≤ ‖z - (1 : ℂ)‖ := by
    have htri := norm_sub_norm_le z (1 : ℂ)
    rw [norm_one] at htri
    linarith
  have hz1_pos : 0 < ‖z - (1 : ℂ)‖ := by linarith
  have hzx_pos : 0 < ‖z - (x : ℂ)‖ := by
    have htri := norm_sub_norm_le z (x : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at htri
    linarith
  have hratio_den : ‖z - (x : ℂ)‖ ^ 2 ≤ 2 * ‖z - (1 : ℂ)‖ ^ 2 := by
    have h1 : ‖z - (x : ℂ)‖ ^ 2 ≤ ((11 / 10 : ℝ) * ‖z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hzx_le 2
    have h2 : ((9 / 10 : ℝ) * ‖z‖) ^ 2 ≤ ‖z - (1 : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz1_ge 2
    nlinarith [sq_nonneg ‖z‖]
  have hxle : x ≤ R := by rw [hR]; nlinarith
  have hratio_num : R * x ≤ 2 * R * x - x ^ 2 := by
    have hxx : x * x ≤ R * x := mul_le_mul_of_nonneg_right hxle (by linarith)
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ (pow_pos hz1_pos 2) (pow_pos hzx_pos 2)]
  calc x / 4 * (2 * R - 1) * ‖z - (x : ℂ)‖ ^ 2
      ≤ x / 4 * (2 * R) * (2 * ‖z - (1 : ℂ)‖ ^ 2) := by
        have h1 : x / 4 * (2 * R - 1) ≤ x / 4 * (2 * R) := by nlinarith
        exact mul_le_mul h1 hratio_den (sq_nonneg _) (by positivity)
    _ = (R * x) * ‖z - (1 : ℂ)‖ ^ 2 := by ring
    _ ≤ (2 * R * x - x ^ 2) * ‖z - (1 : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hratio_num (sq_nonneg _)

private lemma laplace_prod_bound {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hconv : ∀ t ∈ Icc 0 T, ∫ u in (0 : ℝ)..t, A u * B (t - u) = 0)
    (hMA : 0 < ∫ u in (0 : ℝ)..T, |A u|) (hMB : 0 < ∫ v in (0 : ℝ)..T, |B v|)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(((∫ u in (0 : ℝ)..T, |A u|) : ℝ) : ℂ)⁻¹ *
        (∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)) *
      ((((∫ v in (0 : ℝ)..T, |B v|) : ℝ) : ℂ)⁻¹ *
        (∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ)))‖ ≤
      Real.exp (-T * z.re) := by
  let M_A : ℝ := ∫ u in (0 : ℝ)..T, |A u|
  let M_B : ℝ := ∫ v in (0 : ℝ)..T, |B v|
  let A₀ : ℝ → ℝ := (Icc 0 T).indicator A
  let B₀ : ℝ → ℝ := (Icc 0 T).indicator B
  have hA₀_m : Measurable A₀ := measurable_indicator_of_continuousOn hA
  have hB₀_m : Measurable B₀ := measurable_indicator_of_continuousOn hB
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let bA : ℝ := max CA 0
  let bB : ℝ := max CB 0
  have hA₀_b : ∀ u, |A₀ u| ≤ bA := fun u ↦ by
    by_cases hu : u ∈ Icc 0 T
    · simp [A₀, Set.indicator_of_mem hu]; exact (hCA u hu).trans (le_max_left _ _)
    · simp [A₀, Set.indicator_of_notMem hu, bA]
  have hB₀_b : ∀ v, |B₀ v| ≤ bB := fun v ↦ by
    by_cases hv : v ∈ Icc 0 T
    · simp [B₀, Set.indicator_of_mem hv]; exact (hCB v hv).trans (le_max_left _ _)
    · simp [B₀, Set.indicator_of_notMem hv, bB]
  have hF_full : ∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ) =
      ∫ u : ℝ, Complex.exp (-z * (u : ℂ)) * (A₀ u : ℂ) := by
    rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext u
    by_cases hu : u ∈ Icc 0 T <;> simp [A₀, hu]
  have hG_full : ∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ) =
      ∫ v : ℝ, Complex.exp (-z * (v : ℂ)) * (B₀ v : ℂ) := by
    rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1; ext v
    by_cases hv : v ∈ Icc 0 T <;> simp [B₀, hv]
  let Φ : ℝ × ℝ → ℂ := fun p ↦
    Complex.exp (-z * ((p.1 + p.2 : ℝ) : ℂ)) * ((A₀ p.1 * B₀ p.2 : ℝ) : ℂ)
  let S_low : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ T}
  have hS_low_m : MeasurableSet S_low := measurableSet_le (measurable_fst.add measurable_snd) measurable_const
  have hΦ_m : Measurable Φ := by
    unfold Φ
    have h1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp (-z * ((p.1 + p.2 : ℝ) : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_fst.add measurable_snd)))
    have h2 : Measurable (fun p : ℝ × ℝ ↦ ((A₀ p.1 * B₀ p.2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp ((hA₀_m.comp measurable_fst).mul (hB₀_m.comp measurable_snd))
    exact h1.mul h2
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hsupp : ∀ p : ℝ × ℝ, p ∉ (Icc 0 T) ×ˢ (Icc 0 T) → Φ p = 0 := by
      intro p hp
      simp only [mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · simp [Φ, A₀, h1]
      · simp [Φ, B₀, h2]
    have hbound : ∀ p : ℝ × ℝ, ‖Φ p‖ ≤
        ((Icc 0 T) ×ˢ (Icc 0 T)).indicator (fun _ ↦ bA * bB) p := by
      intro p
      by_cases hp : p ∈ (Icc 0 T) ×ˢ (Icc 0 T)
      · rw [Set.indicator_of_mem hp]
        simp only [Φ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
        have hre : (-z * ((p.1 + p.2 : ℝ) : ℂ)).re ≤ 0 := by
          simp; nlinarith [hp.1.1, hp.2.1]
        calc Real.exp (-z * ((p.1 + p.2 : ℝ) : ℂ)).re * (|A₀ p.1| * |B₀ p.2|)
            ≤ 1 * (bA * bB) := by
              apply mul_le_mul (Real.exp_le_one_iff.mpr hre)
                (mul_le_mul (hA₀_b p.1) (hB₀_b p.2) (abs_nonneg _) (le_max_right _ _))
                (by positivity) zero_le_one
          _ = bA * bB := one_mul _
      · rw [Set.indicator_of_notMem hp, hsupp p hp, norm_zero]
    have hbox_int : Integrable (((Icc 0 T) ×ˢ (Icc 0 T)).indicator (fun _ ↦ bA * bB))
        (volume.prod volume) := by
      refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
      exact integrableOn_const (hs := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    exact hbox_int.mono' hΦ_m.aestronglyMeasurable (Eventually.of_forall hbound)
  have hlow_zero : ∫ p : ℝ × ℝ, S_low.indicator Φ p ∂(volume.prod volume) = 0 := by
    have hint_low : Integrable (S_low.indicator Φ) (volume.prod volume) := hΦ_int.indicator hS_low_m
    rw [MeasureTheory.integral_prod _ hint_low]
    have hshift : ∀ u : ℝ, ∫ v : ℝ, S_low.indicator Φ (u, v) =
        ∫ t : ℝ, (if t ≤ T then Complex.exp (-z * (t : ℂ)) * ((A₀ u * B₀ (t - u) : ℝ) : ℂ) else 0) := by
      intro u
      have := MeasureTheory.integral_add_left_eq_self (μ := volume)
        (fun t : ℝ ↦ if t ≤ T then Complex.exp (-z * (t : ℂ)) * ((A₀ u * B₀ (t - u) : ℝ) : ℂ) else 0) u
      rw [← this]
      congr 1; ext v
      by_cases hle : u + v ≤ T
      · have hmem : (u, v) ∈ S_low := hle
        simp [Set.indicator_of_mem hmem, Φ, hle]
      · have hmem : (u, v) ∉ S_low := hle
        simp [Set.indicator_of_notMem hmem, hle]
    simp_rw [hshift]
    let Ψ : ℝ × ℝ → ℂ := fun p ↦
      if p.2 ≤ T then Complex.exp (-z * (p.2 : ℂ)) * ((A₀ p.1 * B₀ (p.2 - p.1) : ℝ) : ℂ) else 0
    have hΨ_int : Integrable Ψ (volume.prod volume) := by
      have hcomp : Ψ = (S_low.indicator Φ) ∘ shearSubEquiv := by
        ext ⟨u, t⟩
        by_cases hle : t ≤ T
        · have hmem : (u, t - u) ∈ S_low := by show u + (t - u) ≤ T; linarith
          simp [Ψ, shearSubEquiv, Set.indicator_of_mem hmem, Φ, hle]
        · have hmem : (u, t - u) ∉ S_low := by show ¬ (u + (t - u) ≤ T); linarith
          simp [Ψ, shearSubEquiv, Set.indicator_of_notMem hmem, hle]
      rw [hcomp]
      exact (measurePreserving_shearSub.integrable_comp_emb shearSubEquiv.measurableEmbedding).mpr hint_low
    change ∫ u : ℝ, ∫ t : ℝ, Ψ (u, t) = 0
    rw [MeasureTheory.integral_integral_swap hΨ_int]
    apply MeasureTheory.integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro t
    dsimp only [Pi.zero_apply]
    by_cases ht : t ≤ T
    · simp only [Ψ, ht, ↓reduceIte]
      rw [MeasureTheory.integral_const_mul]
      suffices ∫ u : ℝ, ((A₀ u * B₀ (t - u) : ℝ) : ℂ) = 0 by rw [this, mul_zero]
      rw [integral_complex_ofReal]
      suffices ∫ u : ℝ, A₀ u * B₀ (t - u) = 0 by simp [this]
      by_cases ht0 : 0 ≤ t
      · have hsupp_t : ∫ u : ℝ, A₀ u * B₀ (t - u) = ∫ u in (0 : ℝ)..t, A u * B (t - u) := by
          rw [intervalIntegral.integral_of_le ht0, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; ext u
          by_cases hu : u ∈ Icc 0 t
          · have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ht⟩
            have htuT : t - u ∈ Icc 0 T := ⟨by linarith [hu.2], by linarith [hu.1]⟩
            simp [Set.indicator_of_mem hu, A₀, B₀, huT, htuT]
          · rw [Set.indicator_of_notMem hu]
            simp only [mem_Icc, not_and_or, not_le] at hu
            rcases hu with h1 | h2
            · have : u ∉ Icc 0 T := fun h ↦ not_lt.mpr h.1 h1
              simp [A₀, this]
            · have : t - u ∉ Icc 0 T := fun h ↦ by linarith [h.1]
              simp [B₀, this]
        rw [hsupp_t]
        exact hconv t ⟨ht0, ht⟩
      · apply MeasureTheory.integral_eq_zero_of_ae
        apply Eventually.of_forall
        intro u
        by_cases hu : 0 ≤ u
        · have : t - u ∉ Icc 0 T := fun h ↦ by linarith [h.1]
          simp [B₀, this]
        · have : u ∉ Icc 0 T := fun h ↦ hu h.1
          simp [A₀, this]
    · simp [Ψ, ht]
  have hprod_dbl :
      (∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)) *
        (∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ)) =
      ∫ p : ℝ × ℝ, S_lowᶜ.indicator Φ p ∂(volume.prod volume) := by
    have h1 : (∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)) *
        (∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ)) =
        ∫ p : ℝ × ℝ, Φ p ∂(volume.prod volume) := by
      rw [hF_full, hG_full, MeasureTheory.integral_prod _ hΦ_int]
      rw [← MeasureTheory.integral_mul_const]
      congr 1; ext u
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext v
      simp only [Φ]
      push_cast
      rw [mul_add, Complex.exp_add]
      ring
    have h2 : ∫ p : ℝ × ℝ, Φ p ∂(volume.prod volume) =
        (∫ p : ℝ × ℝ, S_low.indicator Φ p ∂(volume.prod volume)) +
        (∫ p : ℝ × ℝ, S_lowᶜ.indicator Φ p ∂(volume.prod volume)) := by
      rw [← MeasureTheory.integral_add (hΦ_int.indicator hS_low_m) (hΦ_int.indicator hS_low_m.compl)]
      congr 1; ext p
      by_cases hp : p ∈ S_low <;> simp [hp]
    rw [h1, h2, hlow_zero, zero_add]
  have hnorm_hi : ‖∫ p : ℝ × ℝ, S_lowᶜ.indicator Φ p ∂(volume.prod volume)‖ ≤
      Real.exp (-T * z.re) * (M_A * M_B) := by
    have hMA_full : M_A = ∫ u : ℝ, |A₀ u| := by
      simp only [M_A]
      rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext u
      by_cases hu : u ∈ Icc 0 T <;> simp [A₀, hu]
    have hMB_full : M_B = ∫ v : ℝ, |B₀ v| := by
      simp only [M_B]
      rw [intervalIntegral.integral_of_le hT.le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext v
      by_cases hv : v ∈ Icc 0 T <;> simp [B₀, hv]
    have hA₀_int : Integrable (fun u : ℝ ↦ |A₀ u|) volume := by
      have : IntegrableOn (fun u : ℝ ↦ |A u|) (Icc 0 T) volume := hA.abs.integrableOn_Icc
      rw [← integrable_indicator_iff measurableSet_Icc] at this
      have heq : (Icc 0 T).indicator (fun u : ℝ ↦ |A u|) = fun u : ℝ ↦ |A₀ u| := by
        ext u; by_cases hu : u ∈ Icc 0 T <;> simp [A₀, hu]
      rwa [← heq]
    have hB₀_int : Integrable (fun v : ℝ ↦ |B₀ v|) volume := by
      have : IntegrableOn (fun v : ℝ ↦ |B v|) (Icc 0 T) volume := hB.abs.integrableOn_Icc
      rw [← integrable_indicator_iff measurableSet_Icc] at this
      have heq : (Icc 0 T).indicator (fun v : ℝ ↦ |B v|) = fun v : ℝ ↦ |B₀ v| := by
        ext v; by_cases hv : v ∈ Icc 0 T <;> simp [B₀, hv]
      rwa [← heq]
    have hprod_abs_int : Integrable (fun p : ℝ × ℝ ↦ |A₀ p.1| * |B₀ p.2|) (volume.prod volume) :=
      hA₀_int.mul_prod hB₀_int
    calc ‖∫ p : ℝ × ℝ, S_lowᶜ.indicator Φ p ∂(volume.prod volume)‖
        ≤ ∫ p : ℝ × ℝ, ‖S_lowᶜ.indicator Φ p‖ ∂(volume.prod volume) :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ p : ℝ × ℝ, Real.exp (-T * z.re) * (|A₀ p.1| * |B₀ p.2|) ∂(volume.prod volume) := by
          apply MeasureTheory.integral_mono (hΦ_int.indicator hS_low_m.compl).norm
            (hprod_abs_int.const_mul _)
          intro p
          dsimp only
          by_cases hp : p ∈ S_lowᶜ
          · rw [Set.indicator_of_mem hp]
            have hgt : T < p.1 + p.2 := not_le.mp hp
            simp only [Φ, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
            have hre : (-z * ((p.1 + p.2 : ℝ) : ℂ)).re ≤ -T * z.re := by
              simp; nlinarith
            gcongr
          · rw [Set.indicator_of_notMem hp, norm_zero]
            positivity
      _ = Real.exp (-T * z.re) * (M_A * M_B) := by
          rw [MeasureTheory.integral_const_mul,
            MeasureTheory.integral_prod_mul (f := fun u ↦ |A₀ u|) (g := fun v ↦ |B₀ v|),
            hMA_full, hMB_full]
  have hFG_eq : (((∫ u in (0 : ℝ)..T, |A u|) : ℝ) : ℂ)⁻¹ *
        (∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)) *
      ((((∫ v in (0 : ℝ)..T, |B v|) : ℝ) : ℂ)⁻¹ *
        (∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ))) =
      ((M_A * M_B : ℝ) : ℂ)⁻¹ *
      ∫ p : ℝ × ℝ, S_lowᶜ.indicator Φ p ∂(volume.prod volume) := by
    simp only [M_A, M_B]
    rw [← hprod_dbl]
    push_cast
    ring
  rw [hFG_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hMA hMB).le]
  rw [inv_mul_le_iff₀ (mul_pos hMA hMB)]
  linarith

private lemma local_titchmarsh {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T))
    (hconv : ∀ t ∈ Icc 0 T, ∫ u in (0 : ℝ)..t, A u * B (t - u) = 0)
    (hA_nz : ∀ δ > 0, ∃ u ∈ Ioo 0 δ, A u ≠ 0)
    (hB_nz : ∀ δ > 0, ∃ v ∈ Ioo 0 δ, B v ≠ 0) : False := by
  have hMA : 0 < ∫ u in (0 : ℝ)..T, |A u| := by
    obtain ⟨u₀, hu₀, hAu₀⟩ := hA_nz T hT
    exact intervalIntegral.integral_pos hT hA.abs (fun u _ ↦ abs_nonneg (A u))
      ⟨u₀, Ioo_subset_Icc_self hu₀, abs_pos.mpr hAu₀⟩
  have hMB : 0 < ∫ v in (0 : ℝ)..T, |B v| := by
    obtain ⟨v₀, hv₀, hBv₀⟩ := hB_nz T hT
    exact intervalIntegral.integral_pos hT hB.abs (fun v _ ↦ abs_nonneg (B v))
      ⟨v₀, Ioo_subset_Icc_self hv₀, abs_pos.mpr hBv₀⟩
  let M_A : ℝ := ∫ u in (0 : ℝ)..T, |A u|
  let M_B : ℝ := ∫ v in (0 : ℝ)..T, |B v|
  let F : ℂ → ℂ := fun z ↦ (M_A : ℂ)⁻¹ * ∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)
  let G : ℂ → ℂ := fun z ↦ (M_B : ℂ)⁻¹ * ∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ)
  have hF_diff : Differentiable ℂ F := (differentiable_laplace_interval hT hA).const_mul _
  have hG_diff : Differentiable ℂ G := (differentiable_laplace_interval hT hB).const_mul _
  -- Uniform bounds |F z| ≤ 1, |G z| ≤ 1 for Re(z) ≥ 0
  have hF_le_one : ∀ z : ℂ, 0 ≤ z.re → ‖F z‖ ≤ 1 := by
    intro z hz
    simp only [F, M_A, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMA.le]
    rw [inv_mul_le_one₀ hMA]
    calc ‖∫ u in (0 : ℝ)..T, Complex.exp (-z * (u : ℂ)) * (A u : ℂ)‖
        ≤ ∫ u in (0 : ℝ)..T, ‖Complex.exp (-z * (u : ℂ)) * (A u : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT.le
      _ ≤ ∫ u in (0 : ℝ)..T, |A u| := by
          apply intervalIntegral.integral_mono_on hT.le
          · exact ((Continuous.continuousOn (by fun_prop)).mul
              (Complex.continuous_ofReal.comp_continuousOn hA)).norm.intervalIntegrable_of_Icc hT.le
          · exact hA.abs.intervalIntegrable_of_Icc hT.le
          · intro u hu
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
            have hre : (-z * (u : ℂ)).re ≤ 0 := by simp; nlinarith [hu.1]
            nlinarith [Real.exp_le_one_iff.mpr hre, abs_nonneg (A u)]
  have hG_le_one : ∀ z : ℂ, 0 ≤ z.re → ‖G z‖ ≤ 1 := by
    intro z hz
    simp only [G, M_B, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMB.le]
    rw [inv_mul_le_one₀ hMB]
    calc ‖∫ v in (0 : ℝ)..T, Complex.exp (-z * (v : ℂ)) * (B v : ℂ)‖
        ≤ ∫ v in (0 : ℝ)..T, ‖Complex.exp (-z * (v : ℂ)) * (B v : ℂ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT.le
      _ ≤ ∫ v in (0 : ℝ)..T, |B v| := by
          apply intervalIntegral.integral_mono_on hT.le
          · exact ((Continuous.continuousOn (by fun_prop)).mul
              (Complex.continuous_ofReal.comp_continuousOn hB)).norm.intervalIntegrable_of_Icc hT.le
          · exact hB.abs.intervalIntegrable_of_Icc hT.le
          · intro v hv
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
            have hre : (-z * (v : ℂ)).re ≤ 0 := by simp; nlinarith [hv.1]
            nlinarith [Real.exp_le_one_iff.mpr hre, abs_nonneg (B v)]
  -- Exponential decay ‖F z * G z‖ ≤ exp (-T * z.re) for Re(z) ≥ 0
  have hFG_le : ∀ z : ℂ, 0 ≤ z.re → ‖F z * G z‖ ≤ Real.exp (-T * z.re) :=
    fun z hz ↦ laplace_prod_bound hT hA hB hconv hMA hMB hz
  -- Step 4: Use Phragmen to get real x₁, x₂ ≥ 1 with |F x₁| > exp(-ε x₁), |G x₂| > exp(-ε x₂)
  set ε : ℝ := T / 20
  have hε : 0 < ε := by positivity
  have hεT : ε ≤ T := by simp only [ε]; linarith
  obtain ⟨n₁, hn₁, hFn₁⟩ := exists_nat_exp_lt_laplace hT hε hεT hA hMA (hA_nz ε hε)
  obtain ⟨n₂, hn₂, hGn₂⟩ := exists_nat_exp_lt_laplace hT hε hεT hB hMB (hB_nz ε hε)
  set x₁ : ℝ := (n₁ : ℝ)
  set x₂ : ℝ := (n₂ : ℝ)
  have hx₁ : 1 ≤ x₁ := by simp only [x₁]; exact_mod_cast (Nat.succ_le_of_lt hn₁)
  have hx₂ : 1 ≤ x₂ := by simp only [x₂]; exact_mod_cast (Nat.succ_le_of_lt hn₂)
  have hFx₁_pos : 0 < ‖F (x₁ : ℂ)‖ := (Real.exp_pos _).trans hFn₁
  have hGx₂_pos : 0 < ‖G (x₂ : ℂ)‖ := (Real.exp_pos _).trans hGn₂
  have hFx₁_ne : F (x₁ : ℂ) ≠ 0 := norm_pos_iff.mp hFx₁_pos
  have hGx₂_ne : G (x₂ : ℂ) ≠ 0 := norm_pos_iff.mp hGx₂_pos
  have hlogF : -ε * x₁ < Real.log ‖F (x₁ : ℂ)‖ := by
    rw [← Real.log_exp (-ε * x₁)]
    exact Real.log_lt_log (Real.exp_pos _) hFn₁
  have hlogG : -ε * x₂ < Real.log ‖G (x₂ : ℂ)‖ := by
    rw [← Real.log_exp (-ε * x₂)]
    exact Real.log_lt_log (Real.exp_pos _) hGn₂
  -- Step 5: Poisson-Jensen on disk D(R, R) with M = 10 * max x₁ x₂, R = 10 * M^2
  set M : ℝ := 10 * max x₁ x₂
  set R : ℝ := 10 * M ^ 2
  have hM10 : 10 ≤ M := by
    have : 1 ≤ max x₁ x₂ := hx₁.trans (le_max_left _ _)
    linarith
  have hR_pos : 0 < R := by positivity
  have hx₁_ball : (x₁ : ℂ) ∈ ball (R : ℂ) R := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : x₁ ≤ M / 10 := by
      have : x₁ ≤ max x₁ x₂ := le_max_left _ _
      linarith
    have hRbig : x₁ < R := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith
  have hx₂_ball : (x₂ : ℂ) ∈ ball (R : ℂ) R := by
    rw [mem_ball_iff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hle : x₂ ≤ M / 10 := by
      have : x₂ ≤ max x₁ x₂ := le_max_right _ _
      linarith
    have hRbig : x₂ < R := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith
  have h1_ball : (1 : ℂ) ∈ ball (R : ℂ) R := by
    rw [mem_ball_iff_norm]
    have h1 : (1 : ℂ) - (R : ℂ) = ((1 - R : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]
    nlinarith
  -- Geometry on sphere (R : ℂ) R: ‖z‖^2 = 2 * R * z.re and 0 ≤ z.re
  have hsp_geom : ∀ z ∈ sphere (R : ℂ) R, ‖z‖ ^ 2 = 2 * R * z.re ∧ 0 ≤ z.re := by
    intro z hz
    have hdist : ‖z - (R : ℂ)‖ = R := mem_sphere_iff_norm.mp hz
    have hsq : normSq (z - (R : ℂ)) = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, hdist]
    have hns : normSq (z - (R : ℂ)) = normSq z - 2 * R * z.re + R ^ 2 := by
      simp only [Complex.normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im]
      ring
    have hnorm : ‖z‖ ^ 2 = 2 * R * z.re := by
      rw [← Complex.normSq_eq_norm_sq]
      linarith
    refine ⟨hnorm, ?_⟩
    nlinarith [sq_nonneg ‖z‖]
  -- Poisson kernel formula on sphere (R : ℂ) R
  have hpk_pos : ∀ {x : ℝ} (hx : (x : ℂ) ∈ ball (R : ℂ) R) {z : ℂ} (hz : z ∈ sphere (R : ℂ) R),
      0 < poissonKernel (R : ℂ) (x : ℂ) z := by
    intro x hx z hz
    unfold poissonKernel
    have hzr : ‖z - (R : ℂ)‖ = R := mem_sphere_iff_norm.mp hz
    have hxr : ‖(x : ℂ) - (R : ℂ)‖ < R := mem_ball_iff_norm.mp hx
    have hne : (z - (R : ℂ)) - ((x : ℂ) - (R : ℂ)) ≠ 0 := by
      intro h0
      have heq : z = (x : ℂ) := by linear_combination h0
      rw [heq] at hzr
      linarith
    apply div_pos
    · rw [hzr]; nlinarith [norm_nonneg ((x : ℂ) - (R : ℂ))]
    · exact pow_pos (norm_pos_iff.mpr hne) 2
  -- Kernel comparison on {z ∈ sphere R R | M ≤ ‖z‖}
  have hpk_cmp : ∀ {x : ℝ}, 1 ≤ x → x ≤ M / 10 →
      ∀ z ∈ sphere (R : ℂ) R, M ≤ ‖z‖ →
        (x / 4) * poissonKernel (R : ℂ) (1 : ℂ) z ≤ poissonKernel (R : ℂ) (x : ℂ) z :=
    fun hx1 hxM z hz hzM ↦ poisson_kernel_comparison hM10 rfl hx1 hxM hz hzM
  -- Indicator set S_M = {z : ℂ | M ≤ ‖z‖}
  let S_M : Set ℂ := {z : ℂ | M ≤ ‖z‖}
  have hSM_m : MeasurableSet S_M := measurableSet_le measurable_const continuous_norm.measurable
  -- Apply Poisson-Jensen to F at x₁ and G at x₂, then restrict to S_M
  have hPJ_F := log_norm_le_circleAverage_poissonKernel_log_norm hF_diff hx₁_ball hFx₁_ne
  have hPJ_G := log_norm_le_circleAverage_poissonKernel_log_norm hG_diff hx₂_ball hGx₂_ne
  have hint_F1 : CircleIntegrable (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖)) (R : ℂ) R :=
    circleIntegrable_indicator (circleIntegrable_poissonKernel_log_norm hF_diff h1_ball) hSM_m
  have hint_G1 : CircleIntegrable (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖)) (R : ℂ) R :=
    circleIntegrable_indicator (circleIntegrable_poissonKernel_log_norm hG_diff h1_ball) hSM_m
  have hF_SM : -4 * ε <
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖)) (R : ℂ) R := by
    have hle : Real.circleAverage (fun z ↦ poissonKernel (R : ℂ) (x₁ : ℂ) z * Real.log ‖F z‖) (R : ℂ) R ≤
        (x₁ / 4) * Real.circleAverage
          (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖)) (R : ℂ) R := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      have hint_smul : CircleIntegrable
          (fun z ↦ (x₁ / 4) • S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖) z)
          (R : ℂ) R := hint_F1.smul (x₁ / 4)
      apply Real.circleAverage_mono (circleIntegrable_poissonKernel_log_norm hF_diff hx₁_ball) hint_smul
      intro z hz
      rw [abs_of_pos hR_pos] at hz
      have hlog_le0 : Real.log ‖F z‖ ≤ 0 := by
        by_cases h0 : F z = 0
        · simp [h0]
        · exact Real.log_nonpos (norm_nonneg _) (hF_le_one z (hsp_geom z hz).2)
      by_cases hM_mem : z ∈ S_M
      · simp only [smul_eq_mul, Set.indicator_of_mem hM_mem]
        have hcmp := hpk_cmp hx₁ (by have : x₁ ≤ max x₁ x₂ := le_max_left _ _; linarith) z hz hM_mem
        have hmul := mul_le_mul_of_nonpos_right hcmp hlog_le0
        linarith
      · simp only [smul_eq_mul, Set.indicator_of_notMem hM_mem, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hpk_pos hx₁_ball hz).le hlog_le0
    have h1 : -ε * x₁ < (x₁ / 4) * Real.circleAverage
        (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖)) (R : ℂ) R :=
      lt_of_lt_of_le hlogF (hPJ_F.trans hle)
    nlinarith
  have hG_SM : -4 * ε <
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖)) (R : ℂ) R := by
    have hle : Real.circleAverage (fun z ↦ poissonKernel (R : ℂ) (x₂ : ℂ) z * Real.log ‖G z‖) (R : ℂ) R ≤
        (x₂ / 4) * Real.circleAverage
          (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖)) (R : ℂ) R := by
      rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
      have hint_smul : CircleIntegrable
          (fun z ↦ (x₂ / 4) • S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖) z)
          (R : ℂ) R := hint_G1.smul (x₂ / 4)
      apply Real.circleAverage_mono (circleIntegrable_poissonKernel_log_norm hG_diff hx₂_ball) hint_smul
      intro z hz
      rw [abs_of_pos hR_pos] at hz
      have hlog_le0 : Real.log ‖G z‖ ≤ 0 := by
        by_cases h0 : G z = 0
        · simp [h0]
        · exact Real.log_nonpos (norm_nonneg _) (hG_le_one z (hsp_geom z hz).2)
      by_cases hM_mem : z ∈ S_M
      · simp only [smul_eq_mul, Set.indicator_of_mem hM_mem]
        have hcmp := hpk_cmp hx₂ (by have : x₂ ≤ max x₁ x₂ := le_max_right _ _; linarith) z hz hM_mem
        have hmul := mul_le_mul_of_nonpos_right hcmp hlog_le0
        linarith
      · simp only [smul_eq_mul, Set.indicator_of_notMem hM_mem, mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (hpk_pos hx₂_ball hz).le hlog_le0
    have h1 : -ε * x₂ < (x₂ / 4) * Real.circleAverage
        (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖)) (R : ℂ) R :=
      lt_of_lt_of_le hlogG (hPJ_G.trans hle)
    nlinarith
  -- Add the two lower bounds and compare with -T * Re(z)
  have hpk1_cont : ContinuousOn (poissonKernel (R : ℂ) (1 : ℂ)) (sphere (R : ℂ) R) := by
    have h := continuousOn_poissonKernel h1_ball
    rwa [abs_of_pos hR_pos] at h
  have hre_int : CircleIntegrable (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re) (R : ℂ) R :=
    (hpk1_cont.mul Complex.continuous_re.continuousOn).circleIntegrable hR_pos.le
  have hre_SM_int : CircleIntegrable (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R :=
    circleIntegrable_indicator hre_int hSM_m
  have hsum_le :
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖F z‖)) (R : ℂ) R +
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * Real.log ‖G z‖)) (R : ℂ) R ≤
      -T * Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R := by
    rw [← Real.circleAverage_add hint_F1 hint_G1, ← smul_eq_mul, ← Real.circleAverage_fun_smul]
    have hzeros_F : {z ∈ sphere (R : ℂ) R | F z = 0}.Finite :=
      finite_zeros_on_sphere hF_diff hx₁_ball hFx₁_ne
    have hzeros_G : {z ∈ sphere (R : ℂ) R | G z = 0}.Finite :=
      finite_zeros_on_sphere hG_diff hx₂_ball hGx₂_ne
    unfold Real.circleAverage
    rw [smul_eq_mul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply intervalIntegral.integral_mono_ae_restrict (by positivity)
      (hint_F1.add hint_G1) (hre_SM_int.smul (-T))
    have hnull : volume (circleMap (R : ℂ) R ⁻¹' ({z ∈ sphere (R : ℂ) R | F z = 0} ∪
        {z ∈ sphere (R : ℂ) R | G z = 0})) = 0 :=
      ((hzeros_F.union hzeros_G).countable.preimage_circleMap (R : ℂ) hR_pos.ne').measure_zero _
    have hae : ∀ᵐ θ ∂(volume.restrict (Icc 0 (2 * Real.pi))),
        F (circleMap (R : ℂ) R θ) ≠ 0 ∧ G (circleMap (R : ℂ) R θ) ≠ 0 :=
      ae_restrict_of_ae (by
        rw [ae_iff]
        apply measure_mono_null _ hnull
        intro θ hθ
        have hsp : circleMap (R : ℂ) R θ ∈ sphere (R : ℂ) R := circleMap_mem_sphere (R : ℂ) hR_pos.le θ
        change ¬(F (circleMap (R : ℂ) R θ) ≠ 0 ∧ G (circleMap (R : ℂ) R θ) ≠ 0) at hθ
        rcases not_and_or.mp hθ with h1 | h2
        · exact Or.inl ⟨hsp, not_not.mp h1⟩
        · exact Or.inr ⟨hsp, not_not.mp h2⟩)
    filter_upwards [hae] with θ ⟨hFθ, hGθ⟩
    set z := circleMap (R : ℂ) R θ
    have hz : z ∈ sphere (R : ℂ) R := circleMap_mem_sphere (R : ℂ) hR_pos.le θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hM_mem : z ∈ S_M
    · have hM_mem' : circleMap (R : ℂ) R θ ∈ S_M := hM_mem
      simp only [Set.indicator_of_mem hM_mem, Set.indicator_of_mem hM_mem']
      have hlog_prod : Real.log ‖F z‖ + Real.log ‖G z‖ ≤ -T * z.re := by
        rw [← Real.log_mul (norm_ne_zero_iff.mpr hFθ) (norm_ne_zero_iff.mpr hGθ), ← norm_mul]
        calc Real.log ‖F z * G z‖
            ≤ Real.log (Real.exp (-T * z.re)) :=
              Real.log_le_log (norm_pos_iff.mpr (mul_ne_zero hFθ hGθ)) (hFG_le z (hsp_geom z hz).2)
          _ = -T * z.re := Real.log_exp _
      have hpk_nn : 0 ≤ poissonKernel (R : ℂ) (1 : ℂ) z := (hpk_pos h1_ball hz).le
      have hmul := mul_le_mul_of_nonneg_left hlog_prod hpk_nn
      rw [mul_add] at hmul
      linarith
    · have hM_mem' : circleMap (R : ℂ) R θ ∉ S_M := hM_mem
      simp only [Set.indicator_of_notMem hM_mem, Set.indicator_of_notMem hM_mem',
        mul_zero, add_zero, le_refl]
  -- Compute lower bound on circleAverage (S_M.indicator (poissonKernel R 1 * re)) ≥ 19/20
  have hre_total : Real.circleAverage (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re) (R : ℂ) R = 1 := by
    have hharm : InnerProductSpace.HarmonicOnNhd Complex.re (closedBall (R : ℂ) R) :=
      fun z _ ↦ (analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_re
    have h := hharm.circleAverage_poissonKernel_smul h1_ball
    rw [Complex.one_re] at h
    rw [← h]
    congr 1
  have h1_total : Real.circleAverage (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z) (R : ℂ) R = 1 := by
    have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ (1 : ℝ)) (closedBall (R : ℂ) R) := by
      intro z _
      simpa using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ)) (x := z)).harmonicAt_re
    have h := hharm.circleAverage_poissonKernel_smul h1_ball
    rw [← h]
    congr 1; ext z; simp [Pi.smul_apply, smul_eq_mul]
  have hre_compl :
      Real.circleAverage (S_Mᶜ.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R ≤
        M ^ 2 / (2 * R) := by
    have hpk1_int : CircleIntegrable (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z) (R : ℂ) R :=
      hpk1_cont.circleIntegrable hR_pos.le
    calc Real.circleAverage (S_Mᶜ.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R
        ≤ Real.circleAverage (fun z ↦ (M ^ 2 / (2 * R)) * poissonKernel (R : ℂ) (1 : ℂ) z) (R : ℂ) R := by
          apply Real.circleAverage_mono (circleIntegrable_indicator hre_int hSM_m.compl)
            (show CircleIntegrable (fun z ↦ (M ^ 2 / (2 * R)) * poissonKernel (R : ℂ) (1 : ℂ) z) (R : ℂ) R
              from hpk1_int.const_mul _)
          intro z hz
          rw [abs_of_pos hR_pos] at hz
          have hpk_nn : 0 ≤ poissonKernel (R : ℂ) (1 : ℂ) z := (hpk_pos h1_ball hz).le
          by_cases hM_mem : z ∈ S_Mᶜ
          · rw [Set.indicator_of_mem hM_mem]
            have hlt : ‖z‖ < M := not_le.mp hM_mem
            have hre_le : z.re ≤ M ^ 2 / (2 * R) := by
              rw [le_div_iff₀ (by positivity)]
              have hsq : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hlt.le 2
              have hgeom := (hsp_geom z hz).1
              linarith
            have hmul := mul_le_mul_of_nonneg_left hre_le hpk_nn
            linarith
          · rw [Set.indicator_of_notMem hM_mem]
            positivity
      _ = M ^ 2 / (2 * R) := by
          have h := Real.circleAverage_fun_smul (a := M ^ 2 / (2 * R))
            (f := fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z) (c := (R : ℂ)) (R := R)
          simp only [smul_eq_mul, h1_total, mul_one] at h
          exact h
  have hre_split :
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R +
      Real.circleAverage (S_Mᶜ.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R = 1 := by
    rw [← Real.circleAverage_add hre_SM_int (circleIntegrable_indicator hre_int hSM_m.compl), ← hre_total]
    apply Real.circleAverage_congr_sphere
    intro z _
    simp only [Pi.add_apply]
    by_cases hM_mem : z ∈ S_M <;> simp [hM_mem]
  have hM2R : M ^ 2 / (2 * R) = 1 / 20 := by
    have hM0 : M ≠ 0 := by linarith
    simp only [R]
    field_simp
    ring
  have hre_SM_ge : (19 / 20 : ℝ) ≤
      Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R := by
    linarith
  have hneg : -T * Real.circleAverage (S_M.indicator (fun z ↦ poissonKernel (R : ℂ) (1 : ℂ) z * z.re)) (R : ℂ) R ≤
      -T * (19 / 20) := mul_le_mul_of_nonpos_left hre_SM_ge (by linarith)
  simp only [ε] at hF_SM hG_SM
  linarith

/-! ### Part 4: Support-Endpoint Extraction and Fourier Inversion Reduction -/

private lemma support_endpoints {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hnz : ∃ y ∈ Icc (-Real.pi) Real.pi, f y ≠ 0) :
    -Real.pi ≤ sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ∧
    sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ≤ Real.pi ∧
    sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} < sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ∧
    (∀ y ∈ Icc (-Real.pi) Real.pi,
      y < sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ∨
      sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} < y → f y = 0) ∧
    (∀ δ > 0, ∃ y ∈ Ioo (sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} - δ)
        (sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0}), y ∈ Icc (-Real.pi) Real.pi ∧ f y ≠ 0) ∧
    (∀ δ > 0, ∃ y ∈ Ioo (sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0})
        (sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} + δ), y ∈ Icc (-Real.pi) Real.pi ∧ f y ≠ 0) := by
  set S := {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0}
  set a := sInf S
  set b := sSup S
  have hS_ne : S.Nonempty := hnz
  have hS_bddB : BddBelow S := ⟨-Real.pi, fun _ hy ↦ hy.1.1⟩
  have hS_bddA : BddAbove S := ⟨Real.pi, fun _ hy ↦ hy.1.2⟩
  have ha_ge : -Real.pi ≤ a := le_csInf hS_ne (fun _ hy ↦ hy.1.1)
  have hb_le : b ≤ Real.pi := csSup_le hS_ne (fun _ hy ↦ hy.1.2)
  have hout : ∀ y ∈ Icc (-Real.pi) Real.pi, y < a ∨ b < y → f y = 0 := by
    intro y hy hord
    by_contra hfy
    have hyS : y ∈ S := ⟨hy, hfy⟩
    rcases hord with hlt | hgt
    · exact not_lt.mpr (csInf_le hS_bddB hyS) hlt
    · exact not_lt.mpr (le_csSup hS_bddA hyS) hgt
  have hab : a < b := by
    obtain ⟨y₀, hy₀, hfy₀⟩ := hnz
    have hnhds := hf y₀ hy₀ (isOpen_ne.mem_nhds hfy₀)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ, hsub⟩ := hnhds
    have hpi : 0 < Real.pi := Real.pi_pos
    by_cases hright : y₀ < Real.pi
    · set y₁ := min (y₀ + δ / 2) Real.pi
      have hy₁_gt : y₀ < y₁ := lt_min (by linarith) hright
      have hy₁_mem : y₁ ∈ Icc (-Real.pi) Real.pi := ⟨by linarith [hy₀.1], min_le_right _ _⟩
      have hy₁_ball : y₁ ∈ ball y₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy₁_gt)]
        linarith [min_le_left (y₀ + δ / 2) Real.pi]
      have hfy₁ : f y₁ ≠ 0 := hsub ⟨hy₁_ball, hy₁_mem⟩
      exact lt_of_le_of_lt (csInf_le hS_bddB ⟨hy₀, hfy₀⟩) (lt_of_lt_of_le hy₁_gt (le_csSup hS_bddA ⟨hy₁_mem, hfy₁⟩))
    · have hy₀_eq : y₀ = Real.pi := le_antisymm hy₀.2 (not_lt.mp hright)
      set y₁ := max (y₀ - δ / 2) (-Real.pi)
      have hy₁_lt : y₁ < y₀ := max_lt (by linarith) (by linarith)
      have hy₁_mem : y₁ ∈ Icc (-Real.pi) Real.pi := ⟨le_max_right _ _, by linarith [hy₀.2]⟩
      have hy₁_ball : y₁ ∈ ball y₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy₁_lt)]
        linarith [le_max_left (y₀ - δ / 2) (-Real.pi)]
      have hfy₁ : f y₁ ≠ 0 := hsub ⟨hy₁_ball, hy₁_mem⟩
      exact lt_of_le_of_lt (csInf_le hS_bddB ⟨hy₁_mem, hfy₁⟩) (lt_of_lt_of_le hy₁_lt (le_csSup hS_bddA ⟨hy₀, hfy₀⟩))
  have hnear_b : ∀ δ > 0, ∃ y ∈ Ioo (b - δ) b, y ∈ Icc (-Real.pi) Real.pi ∧ f y ≠ 0 := by
    intro δ hδ
    obtain ⟨y₁, hy₁S, hy₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (by linarith : b - δ < b)
    have hy₁_le : y₁ ≤ b := le_csSup hS_bddA hy₁S
    rcases lt_or_eq_of_le hy₁_le with hlt | heq
    · exact ⟨y₁, ⟨hy₁_gt, hlt⟩, hy₁S.1, hy₁S.2⟩
    · have hnhds := hf y₁ hy₁S.1 (isOpen_ne.mem_nhds hy₁S.2)
      rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨r, hr, hsub⟩ := hnhds
      set y₂ := y₁ - min (min (r / 2) (δ / 2)) ((y₁ - a) / 2)
      have hstep_pos : 0 < min (min (r / 2) (δ / 2)) ((y₁ - a) / 2) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have hy₂_mem : y₂ ∈ Icc (-Real.pi) Real.pi :=
        ⟨by linarith [min_le_right (min (r / 2) (δ / 2)) ((y₁ - a) / 2)], by linarith [hy₁S.1.2]⟩
      have hy₂_ball : y₂ ∈ ball y₁ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        have : min (min (r / 2) (δ / 2)) ((y₁ - a) / 2) ≤ r / 2 :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hfy₂ : f y₂ ≠ 0 := hsub ⟨hy₂_ball, hy₂_mem⟩
      refine ⟨y₂, ⟨?_, by linarith⟩, hy₂_mem, hfy₂⟩
      have : min (min (r / 2) (δ / 2)) ((y₁ - a) / 2) ≤ δ / 2 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
  have hnear_a : ∀ δ > 0, ∃ y ∈ Ioo a (a + δ), y ∈ Icc (-Real.pi) Real.pi ∧ f y ≠ 0 := by
    intro δ hδ
    obtain ⟨y₁, hy₁S, hy₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : a < a + δ)
    have hy₁_ge : a ≤ y₁ := csInf_le hS_bddB hy₁S
    rcases lt_or_eq_of_le hy₁_ge with hlt | heq
    · exact ⟨y₁, ⟨hlt, hy₁_lt⟩, hy₁S.1, hy₁S.2⟩
    · have hnhds := hf y₁ hy₁S.1 (isOpen_ne.mem_nhds hy₁S.2)
      rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hnhds
      obtain ⟨r, hr, hsub⟩ := hnhds
      set y₂ := y₁ + min (min (r / 2) (δ / 2)) ((b - y₁) / 2)
      have hstep_pos : 0 < min (min (r / 2) (δ / 2)) ((b - y₁) / 2) :=
        lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      have hy₂_mem : y₂ ∈ Icc (-Real.pi) Real.pi :=
        ⟨by linarith [hy₁S.1.1], by linarith [min_le_right (min (r / 2) (δ / 2)) ((b - y₁) / 2)]⟩
      have hy₂_ball : y₂ ∈ ball y₁ r := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : min (min (r / 2) (δ / 2)) ((b - y₁) / 2) ≤ r / 2 :=
          (min_le_left _ _).trans (min_le_left _ _)
        linarith
      have hfy₂ : f y₂ ≠ 0 := hsub ⟨hy₂_ball, hy₂_mem⟩
      refine ⟨y₂, ⟨by linarith, ?_⟩, hy₂_mem, hfy₂⟩
      have : min (min (r / 2) (δ / 2)) ((b - y₁) / 2) ≤ δ / 2 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
  exact ⟨ha_ge, hb_le, hab, hout, hnear_b, hnear_a⟩

private lemma cexp_sin_abs_identity (k y z : ℝ) :
    2 * I * Complex.exp ((k * y : ℝ) * I) * (Real.sin (k * |y - z|) : ℂ) =
      (sgn (y - z) : ℂ) * (Complex.exp ((k * (2 * y - z) : ℝ) * I) - Complex.exp ((k * z : ℝ) * I)) := by
  have hsin : ∀ θ : ℝ, 2 * I * (Real.sin θ : ℂ) =
      Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I) := by
    intro θ
    rw [Complex.ofReal_sin, Complex.sin]
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    field_simp [h2I]
    have he1 : -(I * (θ : ℂ)) = -(θ : ℂ) * I := by ring
    have he2 : I * (θ : ℂ) = (θ : ℂ) * I := by ring
    rw [he1, he2]
    simp only [Complex.I_sq]
    ring
  have h1 : 2 * I * Complex.exp ((k * y : ℝ) * I) * (Real.sin (k * |y - z|) : ℂ) =
      Complex.exp ((k * y : ℝ) * I) * (2 * I * (Real.sin (k * |y - z|) : ℂ)) := by ring
  rw [h1, hsin (k * |y - z|), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
  rcases lt_trichotomy (y - z) 0 with hlt | heq | hgt
  · have habs : |y - z| = -(y - z) := abs_of_neg hlt
    have hsgn : sgn (y - z) = -1 := by simp [sgn, not_lt.mpr hlt.le, hlt]
    rw [habs, hsgn]
    push_cast
    have he1 : (k * y : ℂ) * I + (k * -(y - z) : ℂ) * I = (k * z : ℂ) * I := by ring
    have he2 : (k * y : ℂ) * I + -(k * -(y - z) : ℂ) * I = (k * (2 * y - z) : ℂ) * I := by ring
    rw [he1, he2]; ring
  · have habs : |y - z| = 0 := by rw [heq, abs_zero]
    have hsgn : sgn (y - z) = 0 := by simp [sgn, heq]
    rw [habs, hsgn]; simp
  · have habs : |y - z| = y - z := abs_of_pos hgt
    have hsgn : sgn (y - z) = 1 := by simp [sgn, hgt]
    rw [habs, hsgn]
    push_cast
    have he1 : (k * y : ℂ) * I + (k * (y - z) : ℂ) * I = (k * (2 * y - z) : ℂ) * I := by ring
    have he2 : (k * y : ℂ) * I + -(k * (y - z) : ℂ) * I = (k * z : ℂ) * I := by ring
    rw [he1, he2]; ring

private lemma continuousOn_conv {T : ℝ} (hT : 0 < T) {A B : ℝ → ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hB : ContinuousOn B (Icc 0 T)) :
    ContinuousOn (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, A u * B (s - u)) (Ioo 0 T) := by
  -- Use uniform continuity of B on [0, T]
  obtain ⟨CA, hCA⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  obtain ⟨CB, hCB⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  let bA : ℝ := max CA 1
  let bB : ℝ := max CB 1
  have hbA : ∀ u ∈ Icc 0 T, |A u| ≤ bA := fun u hu ↦ (hCA u hu).trans (le_max_left _ _)
  have hbB : ∀ v ∈ Icc 0 T, |B v| ≤ bB := fun v hv ↦ (hCB v hv).trans (le_max_left _ _)
  have hBuc : UniformContinuousOn B (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hB
  intro s₀ hs₀
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε2 : 0 < ε / (2 * (bA * T)) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hBuc
  obtain ⟨δ₁, hδ₁, hBδ⟩ := hBuc (ε / (2 * (bA * T))) hε2
  set δ := min (min δ₁ (ε / (2 * (bA * bB)))) (min s₀ (T - s₀))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ (by positivity)) (lt_min hs₀.1 (sub_pos.mpr hs₀.2))
  refine ⟨δ, hδ, fun s hs ↦ ?_⟩
  have hs_dist : |s - s₀| < δ := by simpa [Real.dist_eq] using hs
  have hs_mem : s ∈ Ioo 0 T := by
    have h1 : δ ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : δ ≤ T - s₀ := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_lt] at hs_dist
    exact ⟨by linarith, by linarith⟩
  have hint_s : IntervalIntegrable (fun u ↦ A u * B (s - u)) volume 0 s :=
    ((hA.mono (Icc_subset_Icc_right hs_mem.2.le)).mul
      (hB.comp (continuous_const.sub continuous_id).continuousOn (fun u hu ↦ by
        simp only [Pi.sub_apply, id_eq]
        exact ⟨by linarith [hu.2], by linarith [hu.1, hs_mem.2]⟩))).intervalIntegrable_of_Icc hs_mem.1.le
  have hint_s₀ : IntervalIntegrable (fun u ↦ A u * B (s₀ - u)) volume 0 s₀ :=
    ((hA.mono (Icc_subset_Icc_right hs₀.2.le)).mul
      (hB.comp (continuous_const.sub continuous_id).continuousOn (fun u hu ↦ by
        simp only [Pi.sub_apply, id_eq]
        exact ⟨by linarith [hu.2], by linarith [hu.1, hs₀.2]⟩))).intervalIntegrable_of_Icc hs₀.1.le
  have hint_s_on_s₀ : IntervalIntegrable (fun u ↦ A u * B (s - u)) volume 0 (min s s₀) :=
    hint_s.mono_set (by
      rw [uIcc_of_le (le_min hs_mem.1.le hs₀.1.le), uIcc_of_le hs_mem.1.le]
      exact Icc_subset_Icc_right (min_le_left _ _))
  have hint_s₀_on_min : IntervalIntegrable (fun u ↦ A u * B (s₀ - u)) volume 0 (min s s₀) :=
    hint_s₀.mono_set (by
      rw [uIcc_of_le (le_min hs_mem.1.le hs₀.1.le), uIcc_of_le hs₀.1.le]
      exact Icc_subset_Icc_right (min_le_right _ _))
  have hdiff_split :
      (∫ u in (0 : ℝ)..s, A u * B (s - u)) - (∫ u in (0 : ℝ)..s₀, A u * B (s₀ - u)) =
        (∫ u in (0 : ℝ)..(min s s₀), A u * (B (s - u) - B (s₀ - u))) +
        ((∫ u in (min s s₀)..s, A u * B (s - u)) - (∫ u in (min s s₀)..s₀, A u * B (s₀ - u))) := by
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hint_s_on_s₀
      (hint_s.mono_set (by
        rw [uIcc_of_le (min_le_left s s₀), uIcc_of_le hs_mem.1.le]
        exact Icc_subset_Icc_left (le_min hs_mem.1.le hs₀.1.le)))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals hint_s₀_on_min
      (hint_s₀.mono_set (by
        rw [uIcc_of_le (min_le_right s s₀), uIcc_of_le hs₀.1.le]
        exact Icc_subset_Icc_left (le_min hs_mem.1.le hs₀.1.le)))).symm
    have hsub := intervalIntegral.integral_sub hint_s_on_s₀ hint_s₀_on_min
    have hrew : (fun u ↦ A u * (B (s - u) - B (s₀ - u))) =
        (fun u ↦ A u * B (s - u) - A u * B (s₀ - u)) := by ext u; ring
    rw [hrew, hsub]
    linarith
  rw [Real.dist_eq, hdiff_split]
  have hpart1 : |∫ u in (0 : ℝ)..(min s s₀), A u * (B (s - u) - B (s₀ - u))| ≤ ε / 2 := by
    have hmin_nn : 0 ≤ min s s₀ := le_min hs_mem.1.le hs₀.1.le
    calc |∫ u in (0 : ℝ)..(min s s₀), A u * (B (s - u) - B (s₀ - u))|
        ≤ ∫ u in (0 : ℝ)..(min s s₀), |A u * (B (s - u) - B (s₀ - u))| :=
          intervalIntegral.abs_integral_le_integral_abs hmin_nn
      _ ≤ ∫ _ in (0 : ℝ)..(min s s₀), bA * (ε / (2 * (bA * T))) := by
          apply intervalIntegral.integral_mono_on hmin_nn
            ((hint_s_on_s₀.sub hint_s₀_on_min).norm.congr (fun u _ ↦ by
              simp only [Real.norm_eq_abs, Pi.sub_apply]
              rw [← mul_sub, abs_mul]))
            intervalIntegrable_const
          intro u hu
          rw [abs_mul]
          have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans ((min_le_right s s₀).trans hs₀.2.le)⟩
          have hsu : s - u ∈ Icc 0 T :=
            ⟨by linarith [hu.2, min_le_left s s₀], by linarith [hu.1, hs_mem.2]⟩
          have hs₀u : s₀ - u ∈ Icc 0 T :=
            ⟨by linarith [hu.2, min_le_right s s₀], by linarith [hu.1, hs₀.2]⟩
          have hBdiff : |B (s - u) - B (s₀ - u)| < ε / (2 * (bA * T)) := by
            have hd : dist (s - u) (s₀ - u) < δ₁ := by
              rw [Real.dist_eq]
              have : (s - u) - (s₀ - u) = s - s₀ := by ring
              rw [this]
              exact hs_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
            simpa [Real.dist_eq] using hBδ (s - u) hsu (s₀ - u) hs₀u hd
          exact mul_le_mul (hbA u huT) hBdiff.le (abs_nonneg _) (by positivity)
      _ = (min s s₀) * (bA * (ε / (2 * (bA * T)))) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ T * (bA * (ε / (2 * (bA * T)))) := by
          gcongr; exact (min_le_right s s₀).trans hs₀.2.le
      _ = ε / 2 := by
          have hbA_ne : bA ≠ 0 := by positivity
          have hT_ne : T ≠ 0 := hT.ne'
          field_simp
  have hpart2 : |(∫ u in (min s s₀)..s, A u * B (s - u)) -
      (∫ u in (min s s₀)..s₀, A u * B (s₀ - u))| < ε / 2 := by
    rcases le_total s s₀ with hle | hle
    · rw [min_eq_left hle, intervalIntegral.integral_same, zero_sub, abs_neg]
      calc |∫ u in s..s₀, A u * B (s₀ - u)|
          ≤ ∫ u in s..s₀, |A u * B (s₀ - u)| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in s..s₀, bA * bB := by
            apply intervalIntegral.integral_mono_on hle
              ((hint_s₀.mono_set (by
                rw [uIcc_of_le hle, uIcc_of_le hs₀.1.le]
                exact Icc_subset_Icc_left hs_mem.1.le)).norm)
              intervalIntegrable_const
            intro u hu
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hbA u ⟨hs_mem.1.le.trans hu.1, hu.2.trans hs₀.2.le⟩)
              (hbB (s₀ - u) ⟨by linarith [hu.2], by linarith [hu.1, hs_mem.1, hs₀.2]⟩)
              (abs_nonneg _) (by positivity)
        _ = (s₀ - s) * (bA * bB) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ < δ * (bA * bB) := by
            have : s₀ - s < δ := by rw [abs_lt] at hs_dist; linarith
            gcongr
        _ ≤ (ε / (2 * (bA * bB))) * (bA * bB) := by
            gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
        _ = ε / 2 := by
            have hbA0 : bA ≠ 0 := by positivity
            have hbB0 : bB ≠ 0 := by positivity
            field_simp
    · rw [min_eq_right hle, intervalIntegral.integral_same, sub_zero]
      calc |∫ u in s₀..s, A u * B (s - u)|
          ≤ ∫ u in s₀..s, |A u * B (s - u)| := intervalIntegral.abs_integral_le_integral_abs hle
        _ ≤ ∫ _ in s₀..s, bA * bB := by
            apply intervalIntegral.integral_mono_on hle
              ((hint_s.mono_set (by
                rw [uIcc_of_le hle, uIcc_of_le hs_mem.1.le]
                exact Icc_subset_Icc_left hs₀.1.le)).norm)
              intervalIntegrable_const
            intro u hu
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hbA u ⟨hs₀.1.le.trans hu.1, hu.2.trans hs_mem.2.le⟩)
              (hbB (s - u) ⟨by linarith [hu.2], by linarith [hu.1, hs₀.1, hs_mem.2]⟩)
              (abs_nonneg _) (by positivity)
        _ = (s - s₀) * (bA * bB) := by rw [intervalIntegral.integral_const, smul_eq_mul]
        _ < δ * (bA * bB) := by
            have : s - s₀ < δ := by rw [abs_lt] at hs_dist; linarith
            gcongr
        _ ≤ (ε / (2 * (bA * bB))) * (bA * bB) := by
            gcongr; exact (min_le_left _ _).trans (min_le_right _ _)
        _ = ε / 2 := by
            have hbA0 : bA ≠ 0 := by positivity
            have hbB0 : bB ≠ 0 := by positivity
            field_simp
  exact (abs_add_le _ _).trans_lt (by linarith)

private lemma main_case_contradiction {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hg : ContinuousOn g (Icc (-Real.pi) Real.pi))
    (hcos : ∀ k : ℝ,
      ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
        Real.cos (k * y) * Real.sin (k * |y - z|) * f y * g z = 0)
    (hsin : ∀ k : ℝ,
      ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
        Real.sin (k * y) * Real.sin (k * |y - z|) * f y * g z = 0)
    (hf_nz : ∃ y ∈ Icc (-Real.pi) Real.pi, f y ≠ 0)
    (hg_nz : ∃ z ∈ Icc (-Real.pi) Real.pi, g z ≠ 0)
    (hcase : sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ≤
        sInf {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0} ∨
      (sInf {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0} <
        sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} ∧
       sSup {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0} <
        2 * sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0} -
          sInf {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0})) : False := by
  obtain ⟨ha_f_ge, hb_f_le, hab_f, hf_out, hf_near_b, _⟩ := support_endpoints hf hf_nz
  obtain ⟨ha_g_ge, hb_g_le, hab_g, hg_out, _, hg_near_a⟩ := support_endpoints hg hg_nz
  set a_f := sInf {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0}
  set b_f := sSup {y ∈ Icc (-Real.pi) Real.pi | f y ≠ 0}
  set a_g := sInf {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0}
  set b_g := sSup {z ∈ Icc (-Real.pi) Real.pi | g z ≠ 0}
  let f₀ : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator f
  let g₀ : ℝ → ℝ := (Icc (-Real.pi) Real.pi).indicator g
  have hf₀_m : Measurable f₀ := measurable_indicator_of_continuousOn hf
  have hg₀_m : Measurable g₀ := measurable_indicator_of_continuousOn hg
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let bf : ℝ := max Cf 0
  let bg : ℝ := max Cg 0
  have hf₀_b : ∀ y, |f₀ y| ≤ bf := fun y ↦ by
    by_cases hy : y ∈ Icc (-Real.pi) Real.pi
    · simp [f₀, hy]; exact (hCf y hy).trans (le_max_left _ _)
    · simp [f₀, hy, bf]
  have hg₀_b : ∀ z, |g₀ z| ≤ bg := fun z ↦ by
    by_cases hz : z ∈ Icc (-Real.pi) Real.pi
    · simp [g₀, hz]; exact (hCg z hz).trans (le_max_left _ _)
    · simp [g₀, hz, bg]
  have hf₀_out : ∀ y, y < a_f ∨ b_f < y → f₀ y = 0 := fun y hy ↦ by
    by_cases hmem : y ∈ Icc (-Real.pi) Real.pi
    · simp [f₀, hmem, hf_out y hmem hy]
    · simp [f₀, hmem]
  have hg₀_out : ∀ z, z < a_g ∨ b_g < z → g₀ z = 0 := fun z hz ↦ by
    by_cases hmem : z ∈ Icc (-Real.pi) Real.pi
    · simp [g₀, hmem, hg_out z hmem hz]
    · simp [g₀, hmem]
  -- Define K, R, H
  let K : ℝ → ℝ := fun t ↦ ∫ y : ℝ, sgn (t - y) * f₀ y * g₀ (2 * y - t)
  let R : ℝ → ℝ := fun t ↦ g₀ t * ∫ y : ℝ, sgn (y - t) * f₀ y
  let H : ℝ → ℂ := fun t ↦ ((K t - R t : ℝ) : ℂ)
  -- Integrability of 2D kernels on ℝ × ℝ
  let Φ₁ : ℝ × ℝ → ℝ := fun p ↦ sgn (p.1 - p.2) * f₀ p.1 * g₀ p.2
  have hΦ₁_m : Measurable Φ₁ :=
    ((measurable_sgn.comp (measurable_fst.sub measurable_snd)).mul (hf₀_m.comp measurable_fst)).mul
      (hg₀_m.comp measurable_snd)
  have hΦ₁_int : Integrable Φ₁ (volume.prod volume) := by
    have hbox : Integrable (((Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)).indicator
        (fun _ : ℝ × ℝ ↦ bf * bg)) (volume.prod volume) := by
      refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
      exact integrableOn_const (hs := by
        rw [Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    refine hbox.mono' hΦ₁_m.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
    · rw [Set.indicator_of_mem hp]
      simp only [Φ₁, Real.norm_eq_abs, abs_mul]
      calc |sgn (p.1 - p.2)| * |f₀ p.1| * |g₀ p.2|
          ≤ 1 * bf * bg := by
            have h1 := mul_le_mul (abs_sgn_le_one (p.1 - p.2)) (hf₀_b p.1) (abs_nonneg _) zero_le_one
            exact mul_le_mul h1 (hg₀_b p.2) (abs_nonneg _) (by positivity)
        _ = bf * bg := by ring
    · rw [Set.indicator_of_notMem hp]
      simp only [mem_prod, not_and_or] at hp
      rcases hp with h1 | h2
      · simp [Φ₁, f₀, h1]
      · simp [Φ₁, g₀, h2]
  -- Integrability of K and R and H
  have hK_int : Integrable K volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ sgn (p.2 - p.1) * f₀ p.1 * g₀ (2 * p.1 - p.2))
        (volume.prod volume) := by
      have heq : (fun p : ℝ × ℝ ↦ sgn (p.2 - p.1) * f₀ p.1 * g₀ (2 * p.1 - p.2)) = Φ₁ ∘ linEEquiv := by
        ext ⟨y, t⟩
        simp only [Function.comp_apply, Φ₁, linEEquiv_apply]
        have h1 : y - (2 * y - t) = t - y := by ring
        rw [h1]
      rw [heq]
      exact (measurePreserving_linE.integrable_comp_emb linEEquiv.measurableEmbedding).mpr hΦ₁_int
    exact hcomp.integral_prod_right
  have hR_int : Integrable R volume := by
    have hprod := hΦ₁_int.integral_prod_right
    convert hprod using 1
    ext t
    simp only [R, Φ₁]
    rw [mul_comm, ← MeasureTheory.integral_mul_const]
  have hH_int : Integrable H volume := (hK_int.sub hR_int).ofReal
  -- Show 𝓕 H w = 0 for all w : ℝ
  have hFH_zero : ∀ w : ℝ, 𝓕 H w = 0 := by
    intro w
    set k : ℝ := -2 * Real.pi * w
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hexp_eq : ∀ t : ℝ, Complex.exp ((↑(-2 * Real.pi * t * w) : ℂ) * I) • H t =
        Complex.exp ((k * t : ℝ) * I) * (K t : ℂ) - Complex.exp ((k * t : ℝ) * I) * (R t : ℂ) := by
      intro t
      simp only [H, smul_eq_mul, k]
      push_cast
      have harg : (-2 * (Real.pi : ℂ) * (t : ℂ) * (w : ℂ) * I) =
          (-2 * (Real.pi : ℂ) * (w : ℂ) * (t : ℂ) * I) := by ring
      rw [harg]; ring
    simp_rw [hexp_eq]
    have hK_cint : Integrable (fun t : ℝ ↦ Complex.exp ((k * t : ℝ) * I) * (K t : ℂ)) volume := by
      refine hK_int.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
            measurable_const)).aestronglyMeasurable.mul hK_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hR_cint : Integrable (fun t : ℝ ↦ Complex.exp ((k * t : ℝ) * I) * (R t : ℂ)) volume := by
      refine hR_int.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id)).mul
            measurable_const)).aestronglyMeasurable.mul hR_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    rw [MeasureTheory.integral_sub hK_cint hR_cint]
    -- Rewrite first term via Fubini + linE, second term via Fubini
    have hterm1 : ∫ t : ℝ, Complex.exp ((k * t : ℝ) * I) * (K t : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp ((k * (2 * p.1 - p.2) : ℝ) * I) * (Φ₁ p : ℂ) ∂(volume.prod volume) := by
      let Ψ₁ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((k * p.2 : ℝ) * I) * ((sgn (p.2 - p.1) * f₀ p.1 * g₀ (2 * p.1 - p.2) : ℝ) : ℂ)
      have hΨ₁_int : Integrable Ψ₁ (volume.prod volume) := by
        have hcomp : Integrable (fun p : ℝ × ℝ ↦ sgn (p.2 - p.1) * f₀ p.1 * g₀ (2 * p.1 - p.2))
            (volume.prod volume) := by
          have heq : (fun p : ℝ × ℝ ↦ sgn (p.2 - p.1) * f₀ p.1 * g₀ (2 * p.1 - p.2)) = Φ₁ ∘ linEEquiv := by
            ext ⟨y, t⟩
            simp only [Function.comp_apply, Φ₁, linEEquiv_apply]
            have h1 : y - (2 * y - t) = t - y := by ring
            rw [h1]
          rw [heq]; exact (measurePreserving_linE.integrable_comp_emb linEEquiv.measurableEmbedding).mpr hΦ₁_int
        refine hcomp.norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · exact (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd)).mul
              measurable_const)).aestronglyMeasurable.mul hcomp.ofReal.aestronglyMeasurable
        · simp only [Ψ₁, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
          exact le_rfl
      have h1 : ∫ t : ℝ, Complex.exp ((k * t : ℝ) * I) * (K t : ℂ) =
          ∫ p : ℝ × ℝ, Ψ₁ p ∂(volume.prod volume) := by
        rw [MeasureTheory.integral_prod_symm _ hΨ₁_int]
        congr 1; ext t
        simp only [K, Ψ₁]
        rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
      rw [h1]
      have hcomp_lin : ∫ p : ℝ × ℝ, Ψ₁ (linEEquiv p) ∂(volume.prod volume) =
          ∫ p : ℝ × ℝ, Ψ₁ p ∂(volume.prod volume) :=
        measurePreserving_linE.integral_comp linEEquiv.measurableEmbedding Ψ₁
      rw [← hcomp_lin]
      congr 1; ext ⟨y, z⟩
      simp only [Ψ₁, Φ₁, linEEquiv_apply]
      have h1 : 2 * y - z - y = y - z := by ring
      have h2 : 2 * y - (2 * y - z) = z := by ring
      rw [h1, h2]
    have hterm2 : ∫ t : ℝ, Complex.exp ((k * t : ℝ) * I) * (R t : ℂ) =
        ∫ p : ℝ × ℝ, Complex.exp ((k * p.2 : ℝ) * I) * (Φ₁ p : ℂ) ∂(volume.prod volume) := by
      let Ψ₂ : ℝ × ℝ → ℂ := fun p ↦ Complex.exp ((k * p.2 : ℝ) * I) * (Φ₁ p : ℂ)
      have hΨ₂_int : Integrable Ψ₂ (volume.prod volume) := by
        refine hΦ₁_int.norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
        · exact (Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd)).mul
              measurable_const)).aestronglyMeasurable.mul hΦ₁_int.ofReal.aestronglyMeasurable
        · simp only [Ψ₂, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
          exact le_rfl
      rw [MeasureTheory.integral_prod_symm _ hΨ₂_int]
      congr 1; ext t
      simp only [R, Ψ₂, Φ₁, Complex.ofReal_mul]
      rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_const_mul]
      congr 1; ext y; push_cast; ring
    rw [hterm1, hterm2]
    have hI₁ : Integrable (fun p : ℝ × ℝ ↦ Complex.exp ((k * (2 * p.1 - p.2) : ℝ) * I) * (Φ₁ p : ℂ))
        (volume.prod volume) := by
      refine hΦ₁_int.norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul ((measurable_const.mul measurable_fst).sub measurable_snd))).mul
            measurable_const)).aestronglyMeasurable.mul hΦ₁_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    have hI₂ : Integrable (fun p : ℝ × ℝ ↦ Complex.exp ((k * p.2 : ℝ) * I) * (Φ₁ p : ℂ))
        (volume.prod volume) := by
      refine hΦ₁_int.norm.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_snd)).mul
            measurable_const)).aestronglyMeasurable.mul hΦ₁_int.ofReal.aestronglyMeasurable
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    rw [← MeasureTheory.integral_sub hI₁ hI₂]
    have hident : (fun p : ℝ × ℝ ↦
        Complex.exp ((k * (2 * p.1 - p.2) : ℝ) * I) * (Φ₁ p : ℂ) -
        Complex.exp ((k * p.2 : ℝ) * I) * (Φ₁ p : ℂ)) =
        (fun p : ℝ × ℝ ↦
          2 * I * (Complex.exp ((k * p.1 : ℝ) * I) * (Real.sin (k * |p.1 - p.2|) : ℂ) *
            (f₀ p.1 : ℂ) * (g₀ p.2 : ℂ))) := by
      ext ⟨y, z⟩
      have hid := cexp_sin_abs_identity k y z
      simp only [Φ₁, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat] at hid ⊢
      linear_combination -hid * (f₀ y : ℂ) * (g₀ z : ℂ)
    rw [hident, MeasureTheory.integral_const_mul]
    suffices ∫ p : ℝ × ℝ,
        Complex.exp ((k * p.1 : ℝ) * I) * (Real.sin (k * |p.1 - p.2|) : ℂ) *
          (f₀ p.1 : ℂ) * (g₀ p.2 : ℂ) ∂(volume.prod volume) = 0 by
      rw [this, mul_zero]
    have hJ_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp ((k * p.1 : ℝ) * I) * (Real.sin (k * |p.1 - p.2|) : ℂ) *
          (f₀ p.1 : ℂ) * (g₀ p.2 : ℂ)) (volume.prod volume) := by
      have hbox : Integrable (((Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)).indicator
          (fun _ : ℝ × ℝ ↦ bf * bg)) (volume.prod volume) := by
        refine (integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).mpr ?_
        exact integrableOn_const (hs := by
          rw [Measure.prod_prod, Real.volume_Icc]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      refine hbox.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
      · have hm1 : Measurable (fun p : ℝ × ℝ ↦ Complex.exp ((k * p.1 : ℝ) * I)) :=
          Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_fst)).mul
              measurable_const)
        have hm2 : Measurable (fun p : ℝ × ℝ ↦ (Real.sin (k * |p.1 - p.2|) : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (Real.continuous_sin.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))))
        exact (((hm1.mul hm2).mul (Complex.continuous_ofReal.measurable.comp (hf₀_m.comp measurable_fst))).mul
          (Complex.continuous_ofReal.measurable.comp (hg₀_m.comp measurable_snd))).aestronglyMeasurable
      · by_cases hp : p ∈ (Icc (-Real.pi) Real.pi) ×ˢ (Icc (-Real.pi) Real.pi)
        · rw [Set.indicator_of_mem hp]
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have hsin1 : |Real.sin (k * |p.1 - p.2|)| ≤ 1 := Real.abs_sin_le_one _
          calc |Real.sin (k * |p.1 - p.2|)| * |f₀ p.1| * |g₀ p.2|
              ≤ 1 * bf * bg := by
                have h1 := mul_le_mul hsin1 (hf₀_b p.1) (abs_nonneg _) zero_le_one
                exact mul_le_mul h1 (hg₀_b p.2) (abs_nonneg _) (by positivity)
            _ = bf * bg := by ring
        · rw [Set.indicator_of_notMem hp]
          simp only [mem_prod, not_and_or] at hp
          rcases hp with h1 | h2
          · simp [f₀, h1]
          · simp [g₀, h2]
    rw [MeasureTheory.integral_prod _ hJ_int]
    have hiter : ∫ y : ℝ, ∫ z : ℝ,
        Complex.exp ((k * y : ℝ) * I) * (Real.sin (k * |y - z|) : ℂ) *
          (f₀ y : ℂ) * (g₀ z : ℂ) =
        ((∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
          Real.cos (k * y) * Real.sin (k * |y - z|) * f y * g z : ℝ) : ℂ) +
        I * ((∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
          Real.sin (k * y) * Real.sin (k * |y - z|) * f y * g z : ℝ) : ℂ) := by
      have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
      have hJc_int : Integrable (fun y : ℝ ↦ ∫ z : ℝ,
          Real.cos (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z) volume := by
        have hre := (Complex.reCLM.integrable_comp hJ_int).integral_prod_left
        convert hre using 1
        ext y; congr 1; ext z
        simp only [Complex.reCLM_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hJs_int : Integrable (fun y : ℝ ↦ ∫ z : ℝ,
          Real.sin (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z) volume := by
        have him := (Complex.imCLM.integrable_comp hJ_int).integral_prod_left
        convert him using 1
        ext y; congr 1; ext z
        simp only [Complex.imCLM_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      have hinner_eq : ∀ y : ℝ,
          (∫ z : ℝ, Complex.exp ((k * y : ℝ) * I) * (Real.sin (k * |y - z|) : ℂ) *
            (f₀ y : ℂ) * (g₀ z : ℂ)) =
          ((∫ z : ℝ, Real.cos (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ) +
          I * ((∫ z : ℝ, Real.sin (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ) := by
        intro y
        have hzc_int : Integrable (fun z : ℝ ↦
            Real.cos (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z) volume := by
          have hbox : Integrable ((Icc (-Real.pi) Real.pi).indicator (fun _ : ℝ ↦ bf * bg)) volume := by
            refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
            exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          refine hbox.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
          · exact (((measurable_const.mul (Real.continuous_sin.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp
                (measurable_const.sub measurable_id))))).mul measurable_const).mul hg₀_m).aestronglyMeasurable
          · by_cases hz : z ∈ Icc (-Real.pi) Real.pi
            · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have h1 := mul_le_mul (Real.abs_cos_le_one (k * y)) (Real.abs_sin_le_one (k * |y - z|))
                (abs_nonneg _) zero_le_one
              have h2 := mul_le_mul h1 (hf₀_b y) (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul h2 (hg₀_b z) (abs_nonneg _) (by positivity)
              linarith
            · rw [Set.indicator_of_notMem hz]; simp [g₀, hz]
        have hzs_int : Integrable (fun z : ℝ ↦
            Real.sin (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z) volume := by
          have hbox : Integrable ((Icc (-Real.pi) Real.pi).indicator (fun _ : ℝ ↦ bf * bg)) volume := by
            refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
            exact integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
          refine hbox.mono' ?_ (Eventually.of_forall fun z ↦ ?_)
          · exact (((measurable_const.mul (Real.continuous_sin.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp
                (measurable_const.sub measurable_id))))).mul measurable_const).mul hg₀_m).aestronglyMeasurable
          · by_cases hz : z ∈ Icc (-Real.pi) Real.pi
            · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
              have h1 := mul_le_mul (Real.abs_sin_le_one (k * y)) (Real.abs_sin_le_one (k * |y - z|))
                (abs_nonneg _) zero_le_one
              have h2 := mul_le_mul h1 (hf₀_b y) (abs_nonneg _) (by positivity)
              have h3 := mul_le_mul h2 (hg₀_b z) (abs_nonneg _) (by positivity)
              linarith
            · rw [Set.indicator_of_notMem hz]; simp [g₀, hz]
        rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← MeasureTheory.integral_const_mul]
        rw [← MeasureTheory.integral_add]
        · congr 1; ext z
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.ofReal_mul]
          ring
        · exact hzc_int.ofReal
        · exact hzs_int.ofReal.const_mul I
      simp_rw [hinner_eq]
      have hadd : (∫ y : ℝ,
          ((∫ z : ℝ, Real.cos (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ) +
          I * ((∫ z : ℝ, Real.sin (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ)) =
          (∫ y : ℝ, ((∫ z : ℝ, Real.cos (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ)) +
          I * (∫ y : ℝ, ((∫ z : ℝ, Real.sin (k * y) * Real.sin (k * |y - z|) * f₀ y * g₀ z : ℝ) : ℂ)) := by
        rw [MeasureTheory.integral_add, MeasureTheory.integral_const_mul]
        · exact hJc_int.ofReal
        · exact hJs_int.ofReal.const_mul I
      rw [hadd, integral_complex_ofReal, integral_complex_ofReal]
      congr 2
      · rw [intervalIntegral.integral_of_le hpi_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; ext y
        by_cases hy : y ∈ Icc (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hpi_le,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; ext z
          by_cases hz : z ∈ Icc (-Real.pi) Real.pi <;> simp [f₀, g₀, hy, hz]
        · rw [Set.indicator_of_notMem hy]
          simp [f₀, hy]
      · congr 1
        rw [intervalIntegral.integral_of_le hpi_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; ext y
        by_cases hy : y ∈ Icc (-Real.pi) Real.pi
        · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le hpi_le,
            ← MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← MeasureTheory.integral_indicator measurableSet_Icc]
          congr 1; ext z
          by_cases hz : z ∈ Icc (-Real.pi) Real.pi <;> simp [f₀, g₀, hy, hz]
        · rw [Set.indicator_of_notMem hy]
          simp [f₀, hy]
    rw [hiter, hcos k, hsin k]
    simp
  -- Now extract the vanishing convolution on (0, ε)
  have hFH_eq_zero : 𝓕 H = 0 := funext hFH_zero
  have hH_zero_at : ∀ t : ℝ, ContinuousAt H t → H t = 0 := by
    intro t ht
    have hinv := hH_int.fourierInv_fourier_eq (by rw [hFH_eq_zero]; exact integrable_zero _ _ _) ht
    rw [hFH_eq_zero] at hinv
    have h0 : 𝓕⁻ (0 : ℝ → ℂ) t = 0 := by
      rw [Real.fourierInv_eq]; simp
    rw [h0] at hinv
    exact hinv.symm
  -- Choose ε > 0 and sign σ ∈ {-1, 1} depending on hcase
  have hconcl : ∃ (ε σ : ℝ), 0 < ε ∧ σ ≠ 0 ∧ ε ≤ 2 * (b_f - a_f) ∧ ε ≤ b_g - a_g ∧
      (∀ t ∈ Ioo (2 * b_f - a_g - ε) (2 * b_f - a_g), R t = 0) ∧
      (∀ t ∈ Ioo (2 * b_f - a_g - ε) (2 * b_f - a_g), ∀ y : ℝ,
        f₀ y * g₀ (2 * y - t) ≠ 0 → sgn (t - y) = σ) := by
    rcases hcase with hle | ⟨hgt, hgt2⟩
    · refine ⟨min (2 * (b_f - a_f)) (b_g - a_g), -1, lt_min (by linarith) (by linarith),
        by norm_num, min_le_left _ _, min_le_right _ _, ?_, ?_⟩
      · intro t ht
        have hlt : t < a_g := lt_of_lt_of_le ht.2 (by linarith)
        simp [R, hg₀_out t (Or.inl hlt)]
      · intro t ht y hy
        have hfy : f₀ y ≠ 0 := left_ne_zero_of_mul hy
        have hgz : g₀ (2 * y - t) ≠ 0 := right_ne_zero_of_mul hy
        have hy_le : y ≤ b_f := by
          by_contra h; exact hfy (hf₀_out y (Or.inr (not_le.mp h)))
        have hz_ge : a_g ≤ 2 * y - t := by
          by_contra h; exact hgz (hg₀_out (2 * y - t) (Or.inl (not_le.mp h)))
        have hneg : t - y < 0 := by
          have hle0 : t - y ≤ 0 := by linarith
          rcases lt_or_eq_of_le hle0 with hlt | heq
          · exact hlt
          · linarith [ht.2]
        simp [sgn, not_lt.mpr hneg.le, hneg]
    · set ε := min (min (2 * (b_f - a_f)) (b_g - a_g)) (min (2 * b_f - a_g - b_g) ((b_f - a_g) / 2))
      have hε : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
      refine ⟨ε, 1, hε, one_ne_zero,
        (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
      · intro t ht
        have hε_b : ε ≤ 2 * b_f - a_g - b_g := (min_le_right _ _).trans (min_le_left _ _)
        have hgt_b : b_g < t := by linarith [ht.1]
        simp [R, hg₀_out t (Or.inr hgt_b)]
      · intro t ht y hy
        have hfy : f₀ y ≠ 0 := left_ne_zero_of_mul hy
        have hgz : g₀ (2 * y - t) ≠ 0 := right_ne_zero_of_mul hy
        have hy_le : y ≤ b_f := by
          by_contra h; exact hfy (hf₀_out y (Or.inr (not_le.mp h)))
        have hz_ge : a_g ≤ 2 * y - t := by
          by_contra h; exact hgz (hg₀_out (2 * y - t) (Or.inl (not_le.mp h)))
        have hε_gap : ε ≤ (b_f - a_g) / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hpos : 0 < t - y := by linarith [ht.1, ht.2]
        simp [sgn, hpos]
  obtain ⟨ε, σ, hε, hσ, hε_f, hε_g, hR_zero, hsgn_const⟩ := hconcl
  let A : ℝ → ℝ := fun u ↦ f (b_f - u / 2)
  let B : ℝ → ℝ := fun v ↦ g (a_g + v)
  have hA_cont : ContinuousOn A (Icc 0 ε) := by
    refine hf.comp (continuous_const.sub (continuous_id.div_const 2)).continuousOn fun u hu ↦ ?_
    exact ⟨by linarith [hu.2, hε_f, ha_f_ge], by linarith [hu.1, hb_f_le]⟩
  have hB_cont : ContinuousOn B (Icc 0 ε) := by
    refine hg.comp (continuous_const.add continuous_id).continuousOn fun v hv ↦ ?_
    exact ⟨by linarith [hv.1, ha_g_ge], by linarith [hv.2, hε_g, hb_g_le]⟩
  have hK_eq_conv : ∀ t ∈ Ioo (2 * b_f - a_g - ε) (2 * b_f - a_g),
      K t = (σ / 2) * ∫ u in (0 : ℝ)..(2 * b_f - a_g - t), A u * B ((2 * b_f - a_g - t) - u) := by
    intro t ht
    set s := 2 * b_f - a_g - t
    have hs : s ∈ Ioo 0 ε := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hK_rewrite : K t = ∫ y : ℝ, σ * (f₀ y * g₀ (2 * y - t)) := by
      simp only [K]
      congr 1; ext y
      by_cases hy : f₀ y * g₀ (2 * y - t) = 0
      · rw [mul_assoc, hy, mul_zero, mul_zero]
      · rw [mul_assoc, hsgn_const t ht y hy]
    rw [hK_rewrite, MeasureTheory.integral_const_mul]
    have hsupp_y : ∫ y : ℝ, f₀ y * g₀ (2 * y - t) =
        ∫ y in (b_f - s / 2)..b_f, f y * g (2 * y - t) := by
      rw [intervalIntegral.integral_of_le (by linarith [hs.1]),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Icc (b_f - s / 2) b_f
      · have hy_pi : y ∈ Icc (-Real.pi) Real.pi :=
          ⟨by linarith [hy.1, hs.2, hε_f, ha_f_ge], by linarith [hy.2, hb_f_le]⟩
        have hz_pi : 2 * y - t ∈ Icc (-Real.pi) Real.pi :=
          ⟨by linarith [hy.1, ha_g_ge], by linarith [hy.2, hs.2, hε_g, hb_g_le]⟩
        simp [Set.indicator_of_mem hy, f₀, g₀, hy_pi, hz_pi]
      · rw [Set.indicator_of_notMem hy]
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with h1 | h2
        · have : 2 * y - t < a_g := by linarith
          rw [hg₀_out (2 * y - t) (Or.inl this), mul_zero]
        · rw [hf₀_out y (Or.inr h2), zero_mul]
    rw [hsupp_y]
    -- Change of variables u = 2 * (b_f - y), i.e., y = b_f - u / 2
    have hsub : ∫ u in (0 : ℝ)..s, A u * B (s - u) =
        2 * ∫ y in (b_f - s / 2)..b_f, f y * g (2 * y - t) := by
      have h1 := intervalIntegral.integral_comp_mul_left (fun w ↦ f (b_f - w) * g (a_g + s - 2 * w))
        (a := (0 : ℝ)) (b := s) (c := (1 / 2 : ℝ)) (by norm_num)
      have h2 := intervalIntegral.integral_comp_sub_left (fun y ↦ f y * g (2 * y - t)) b_f
        (a := (0 : ℝ)) (b := s / 2)
      have hrew1 : ∀ u : ℝ, A u * B (s - u) = f (b_f - (1 / 2) * u) * g (a_g + s - 2 * ((1 / 2) * u)) := by
        intro u; simp only [A, B]; congr 2 <;> ring
      have hrew2 : ∀ w : ℝ, f (b_f - w) * g (a_g + s - 2 * w) = f (b_f - w) * g (2 * (b_f - w) - t) := by
        intro w; congr 2; simp only [s]; ring
      simp_rw [hrew1]
      rw [h1]
      simp only [mul_zero, one_div, inv_inv, inv_mul_eq_div, smul_eq_mul]
      simp_rw [hrew2]
      rw [h2, sub_zero]
    rw [hsub]; ring
  have hH_cont : ∀ t ∈ Ioo (2 * b_f - a_g - ε) (2 * b_f - a_g), ContinuousAt H t := by
    intro t ht
    let G_conv : ℝ → ℂ := fun τ ↦
      (((σ / 2) * ∫ u in (0 : ℝ)..(2 * b_f - a_g - τ), A u * B ((2 * b_f - a_g - τ) - u) : ℝ) : ℂ)
    have hG_eq : H =ᶠ[𝓝 t] G_conv := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with τ hτ
      simp only [H, G_conv, hR_zero τ hτ, sub_zero, hK_eq_conv τ hτ]
    have hG_cont : ContinuousAt G_conv t := by
      have hinner_cont : ContinuousAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, A u * B (s - u)) (2 * b_f - a_g - t) :=
        (continuousOn_conv hε hA_cont hB_cont).continuousAt
          (Ioo_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
      have hcomp : ContinuousAt (fun τ : ℝ ↦ ∫ u in (0 : ℝ)..(2 * b_f - a_g - τ), A u * B ((2 * b_f - a_g - τ) - u)) t :=
        hinner_cont.comp ((continuous_const.sub continuous_id).continuousAt (x := t))
      exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hcomp)
    exact hG_cont.congr hG_eq.symm
  -- Apply local_titchmarsh on [0, ε / 2]
  have hconv_zero : ∀ s ∈ Icc 0 (ε / 2), ∫ u in (0 : ℝ)..s, A u * B (s - u) = 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp
    · set t := 2 * b_f - a_g - s
      have ht : t ∈ Ioo (2 * b_f - a_g - ε) (2 * b_f - a_g) := ⟨by linarith [hs.2], by linarith⟩
      have hHt := hH_zero_at t (hH_cont t ht)
      simp only [H, Complex.ofReal_eq_zero, hR_zero t ht, sub_zero, hK_eq_conv t ht] at hHt
      have hs_eq : 2 * b_f - a_g - t = s := by ring
      rw [hs_eq] at hHt
      have hσ2 : σ / 2 ≠ 0 := div_ne_zero hσ two_ne_zero
      exact (mul_eq_zero.mp hHt).resolve_left hσ2
  have hA_nz : ∀ δ > 0, ∃ u ∈ Ioo 0 δ, A u ≠ 0 := by
    intro δ hδ
    obtain ⟨y, hy, _, hfy⟩ := hf_near_b (δ / 2) (by linarith)
    refine ⟨2 * (b_f - y), ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    simpa [A] using hfy
  have hB_nz : ∀ δ > 0, ∃ v ∈ Ioo 0 δ, B v ≠ 0 := by
    intro δ hδ
    obtain ⟨z, hz, _, hgz⟩ := hg_near_a δ hδ
    refine ⟨z - a_g, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    simpa [B] using hgz
  exact local_titchmarsh (by linarith : 0 < ε / 2)
    (hA_cont.mono (Icc_subset_Icc_right (by linarith)))
    (hB_cont.mono (Icc_subset_Icc_right (by linarith)))
    hconv_zero hA_nz hB_nz

end MO235692Aux

theorem OMA.solution : type_of% @OMA.S_mo_235692.main := by
  intro f g hf hg hcos hsin
  by_contra hnot
  push Not at hnot
  obtain ⟨hf_nz, hg_nz⟩ := hnot
  have hfc : ContinuousOn f (Set.Icc (-Real.pi) Real.pi) := hf.continuousOn
  have hgc : ContinuousOn g (Set.Icc (-Real.pi) Real.pi) := hg.continuousOn
  set a_f := sInf {y ∈ Set.Icc (-Real.pi) Real.pi | f y ≠ 0}
  set b_f := sSup {y ∈ Set.Icc (-Real.pi) Real.pi | f y ≠ 0}
  set a_g := sInf {z ∈ Set.Icc (-Real.pi) Real.pi | g z ≠ 0}
  set b_g := sSup {z ∈ Set.Icc (-Real.pi) Real.pi | g z ≠ 0}
  by_cases hcase : b_f ≤ a_g ∨ (a_g < b_f ∧ b_g < 2 * b_f - a_g)
  · exact MO235692Aux.main_case_contradiction hfc hgc hcos hsin hf_nz hg_nz hcase
  · -- Apply negation symmetry: f'(y) = f(-y), g'(z) = g(-z)
    let f' : ℝ → ℝ := fun y ↦ f (-y)
    let g' : ℝ → ℝ := fun z ↦ g (-z)
    have hf'c : ContinuousOn f' (Set.Icc (-Real.pi) Real.pi) :=
      hfc.comp continuous_neg.continuousOn fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hg'c : ContinuousOn g' (Set.Icc (-Real.pi) Real.pi) :=
      hgc.comp continuous_neg.continuousOn fun z hz ↦ ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hcos' : ∀ k : ℝ,
        ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
          Real.cos (k * y) * Real.sin (k * |y - z|) * f' y * g' z = 0 := by
      intro k
      have hsub1 : ∀ y : ℝ,
          ∫ z in (-Real.pi)..Real.pi, Real.cos (k * y) * Real.sin (k * |y - z|) * f' y * g' z =
          ∫ z in (-Real.pi)..Real.pi, Real.cos (k * y) * Real.sin (k * |y + z|) * f (-y) * g z := by
        intro y
        have h := intervalIntegral.integral_comp_neg
          (fun z ↦ Real.cos (k * y) * Real.sin (k * |y + z|) * f (-y) * g z)
          (a := -Real.pi) (b := Real.pi)
        simp only [neg_neg] at h
        rw [← h]
        exact intervalIntegral.integral_congr fun z _ ↦ by simp only [f', g', sub_eq_add_neg]
      simp_rw [hsub1]
      have h := intervalIntegral.integral_comp_neg
        (fun y ↦ ∫ z in (-Real.pi)..Real.pi, Real.cos (k * (-y)) * Real.sin (k * |-y + z|) * f y * g z)
        (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at h
      rw [h]
      have heq : (fun y : ℝ ↦ ∫ z in (-Real.pi)..Real.pi,
          Real.cos (k * (-y)) * Real.sin (k * |-y + z|) * f y * g z) =
          (fun y : ℝ ↦ ∫ z in (-Real.pi)..Real.pi,
          Real.cos (k * y) * Real.sin (k * |y - z|) * f y * g z) := by
        ext y; congr 1; ext z
        have h1 : Real.cos (k * (-y)) = Real.cos (k * y) := by rw [mul_neg, Real.cos_neg]
        have h2 : |-y + z| = |y - z| := by
          rw [← abs_neg (-y + z)]; congr 1; ring
        rw [h1, h2]
      rw [heq]
      exact hcos k
    have hsin' : ∀ k : ℝ,
        ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
          Real.sin (k * y) * Real.sin (k * |y - z|) * f' y * g' z = 0 := by
      intro k
      have hsub1 : ∀ y : ℝ,
          ∫ z in (-Real.pi)..Real.pi, Real.sin (k * y) * Real.sin (k * |y - z|) * f' y * g' z =
          ∫ z in (-Real.pi)..Real.pi, Real.sin (k * y) * Real.sin (k * |y + z|) * f (-y) * g z := by
        intro y
        have h := intervalIntegral.integral_comp_neg
          (fun z ↦ Real.sin (k * y) * Real.sin (k * |y + z|) * f (-y) * g z)
          (a := -Real.pi) (b := Real.pi)
        simp only [neg_neg] at h
        rw [← h]
        exact intervalIntegral.integral_congr fun z _ ↦ by simp only [f', g', sub_eq_add_neg]
      simp_rw [hsub1]
      have h := intervalIntegral.integral_comp_neg
        (fun y ↦ ∫ z in (-Real.pi)..Real.pi, Real.sin (k * (-y)) * Real.sin (k * |-y + z|) * f y * g z)
        (a := -Real.pi) (b := Real.pi)
      simp only [neg_neg] at h
      rw [h]
      have heq : (fun y : ℝ ↦ ∫ z in (-Real.pi)..Real.pi,
          Real.sin (k * (-y)) * Real.sin (k * |-y + z|) * f y * g z) =
          (fun y : ℝ ↦ -(∫ z in (-Real.pi)..Real.pi,
          Real.sin (k * y) * Real.sin (k * |y - z|) * f y * g z)) := by
        ext y
        rw [← intervalIntegral.integral_neg]
        congr 1; ext z
        have h1 : Real.sin (k * (-y)) = -Real.sin (k * y) := by rw [mul_neg, Real.sin_neg]
        have h2 : |-y + z| = |y - z| := by
          rw [← abs_neg (-y + z)]; congr 1; ring
        rw [h1, h2]; ring
      rw [heq, intervalIntegral.integral_neg, hsin k, neg_zero]
    have hf'_nz : ∃ y ∈ Set.Icc (-Real.pi) Real.pi, f' y ≠ 0 := by
      obtain ⟨y, hy, hfy⟩ := hf_nz
      exact ⟨-y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simpa [f'] using hfy⟩
    have hg'_nz : ∃ z ∈ Set.Icc (-Real.pi) Real.pi, g' z ≠ 0 := by
      obtain ⟨z, hz, hgz⟩ := hg_nz
      exact ⟨-z, ⟨by linarith [hz.2], by linarith [hz.1]⟩, by simpa [g'] using hgz⟩
    have hSf' : {y ∈ Set.Icc (-Real.pi) Real.pi | f' y ≠ 0} =
        -{y ∈ Set.Icc (-Real.pi) Real.pi | f y ≠ 0} := by
      ext y
      simp only [Set.mem_neg, Set.mem_setOf_eq, Set.mem_Icc, f']
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hSg' : {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} =
        -{z ∈ Set.Icc (-Real.pi) Real.pi | g z ≠ 0} := by
      ext z
      simp only [Set.mem_neg, Set.mem_setOf_eq, Set.mem_Icc, g']
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    have hbf' : sSup {y ∈ Set.Icc (-Real.pi) Real.pi | f' y ≠ 0} = -a_f := by
      rw [hSf', Real.sSup_neg]
    have hag' : sInf {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} = -b_g := by
      rw [hSg', Real.sInf_neg]
    have hbg' : sSup {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} = -a_g := by
      rw [hSg', Real.sSup_neg]
    obtain ⟨_, _, hab_f, _, _, _⟩ := MO235692Aux.support_endpoints hfc hf_nz
    push Not at hcase
    have hle_orig : 2 * b_f - a_g ≤ b_g := hcase.2 hcase.1
    have hcase' : sSup {y ∈ Set.Icc (-Real.pi) Real.pi | f' y ≠ 0} ≤
          sInf {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} ∨
        (sInf {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} <
          sSup {y ∈ Set.Icc (-Real.pi) Real.pi | f' y ≠ 0} ∧
         sSup {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0} <
          2 * sSup {y ∈ Set.Icc (-Real.pi) Real.pi | f' y ≠ 0} -
            sInf {z ∈ Set.Icc (-Real.pi) Real.pi | g' z ≠ 0}) := by
      rw [hbf', hag', hbg']
      by_cases h1 : -a_f ≤ -b_g
      · exact Or.inl h1
      · exact Or.inr ⟨not_le.mp h1, by linarith⟩
    exact MO235692Aux.main_case_contradiction hf'c hg'c hcos' hsin' hf'_nz hg'_nz hcase'
