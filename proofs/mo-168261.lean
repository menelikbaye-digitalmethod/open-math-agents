import OMAStatements.S_mo_168261
import Mathlib

open OMA.S_mo_168261
open MeasureTheory Filter Set Topology
open scoped ContDiff Convolution

namespace OMA.Mo168261Proof

/-- Any compactly supported function with `tsupport φ ⊆ J` (where `J` is open, nonempty,
and order-connected) has its `tsupport` contained in an open interval `(a, b)` with
`[a, b] ⊆ J`. -/
private lemma exists_Ioo_subset_of_tsupport_subset
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJ_ne : J.Nonempty)
    {φ : ℝ → ℝ} (hφ_supp : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ J) :
    ∃ a b : ℝ, a ∈ J ∧ b ∈ J ∧ a < b ∧ Icc a b ⊆ J ∧ tsupport φ ⊆ Ioo a b := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨m, hm_mem, hm_min⟩ := hφ_supp.exists_isMinOn hne continuousOn_id
    obtain ⟨M, hM_mem, hM_max⟩ := hφ_supp.exists_isMaxOn hne continuousOn_id
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hJ_open m (hφ_sub hm_mem)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp hJ_open M (hφ_sub hM_mem)
    refine ⟨m - δ₁ / 2, M + δ₂ / 2, ?_, ?_, ?_, ?_, ?_⟩
    · apply hball₁
      rw [Metric.mem_ball, Real.dist_eq]
      have : |m - δ₁ / 2 - m| = δ₁ / 2 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith
    · apply hball₂
      rw [Metric.mem_ball, Real.dist_eq]
      have : |M + δ₂ / 2 - M| = δ₂ / 2 := by
        rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    · have hmM : m ≤ M := hm_min hM_mem
      linarith
    · refine hJ_ord.out ?_ ?_
      · apply hball₁
        rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (by positivity)]
        linarith
      · apply hball₂
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
        linarith
    · intro t ht
      have h1 : m ≤ t := hm_min ht
      have h2 : t ≤ M := hM_max ht
      exact ⟨by linarith, by linarith⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    obtain ⟨t₀, ht₀⟩ := hJ_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
    have ha : t₀ - δ / 2 ∈ J := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hb : t₀ + δ / 2 ∈ J := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    exact ⟨t₀ - δ / 2, t₀ + δ / 2, ha, hb, by linarith, hJ_ord.out ha hb, by simp [hne]⟩

private lemma tsupport_deriv_subset (φ : ℝ → ℝ) : tsupport (deriv φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro t ht
  by_contra hnot
  have hzero : φ =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hd : deriv φ t = 0 := by
    simpa [deriv_const] using hzero.deriv_eq
  exact ht hd

private lemma integrable_mul_of_locallyIntegrableOn
    {J : Set ℝ} {ψ u : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ J)
    (hu : LocallyIntegrableOn u J volume) :
    Integrable (fun t => ψ t * u t) volume := by
  have hu_K : IntegrableOn u (tsupport ψ) volume :=
    hu.integrableOn_compact_subset hψ_sub hψ_supp
  obtain ⟨C, hC⟩ := hψ_supp.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hint_K : IntegrableOn (fun t => ψ t * u t) (tsupport ψ) volume := by
    refine hu_K.bdd_mul (c := C) (hψ_cont.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' (isClosed_tsupport ψ).measurableSet).mpr (Eventually.of_forall ?_)
    intro t ht
    exact hC t ht
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp hint_K
  intro t ht
  have hψt : ψ t ≠ 0 := fun h => ht (by simp [h])
  exact subset_tsupport ψ hψt

private lemma integral_eq_setIntegral_Ioc_of_tsupport_subset
    {a b : ℝ} {ψ u : ℝ → ℝ} (hsub : tsupport ψ ⊆ Ioo a b) :
    (∫ t : ℝ, ψ t * u t) = ∫ t in Ioc a b, ψ t * u t := by
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero ?_
  intro t ht
  have hnot : t ∉ tsupport ψ := fun h => ht (Ioo_subset_Ioc_self (hsub h))
  rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]

/-- Integration by parts for a scalar primitive `g(t) = ∫ r in t₀..t, f r` against a smooth
compactly supported test function `φ` supported in `J`, proved via Fubini's theorem. -/
private lemma integral_deriv_mul_primitive
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJ_ne : J.Nonempty)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {f : ℝ → ℝ} (hf : LocallyIntegrableOn f J volume)
    {φ : ℝ → ℝ} (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ J) :
    (∫ t : ℝ, deriv φ t * ∫ r in t₀..t, f r) = -(∫ t : ℝ, φ t * f t) := by
  obtain ⟨a, b, ha, hb, hab, hIcc, htsupp⟩ :=
    exists_Ioo_subset_of_tsupport_subset hJ_open hJ_ord hJ_ne hφ_supp hφ_sub
  have hab_le : a ≤ b := hab.le
  have hf_Icc : IntegrableOn f (Icc a b) volume :=
    hf.integrableOn_compact_subset hIcc isCompact_Icc
  have hf_Ioc : IntegrableOn f (Ioc a b) volume := hf_Icc.mono_set Ioc_subset_Icc_self
  have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
  have hdφ_cont : Continuous (deriv φ) := (hφ_smooth.continuous_deriv (by simp))
  have hdφ_Ioc : IntegrableOn (deriv φ) (Ioc a b) volume :=
    (hdφ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hφa : φ a = 0 := image_eq_zero_of_notMem_tsupport (fun h => (htsupp h).1.ne rfl)
  have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (htsupp h).2.ne rfl)
  have hderiv_sub : tsupport (deriv φ) ⊆ Ioo a b := (tsupport_deriv_subset φ).trans htsupp
  -- Restrict LHS to Ioc a b
  rw [integral_eq_setIntegral_Ioc_of_tsupport_subset hderiv_sub]
  -- Split primitive at `a`
  have hf_t₀a : IntervalIntegrable f volume t₀ a :=
    (hf.integrableOn_compact_subset (hJ_ord.uIcc_subset ht₀ ha) isCompact_uIcc).intervalIntegrable
  have hsplit : ∀ t ∈ Ioc a b,
      deriv φ t * (∫ r in t₀..t, f r) =
        deriv φ t * (∫ r in t₀..a, f r) + deriv φ t * (∫ r in a..t, f r) := by
    intro t ht
    have hf_at : IntervalIntegrable f volume a t :=
      (hf_Icc.mono_set (by
        rw [uIcc_of_le ht.1.le]
        exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hf_t₀a hf_at, mul_add]
  rw [setIntegral_congr_fun measurableSet_Ioc hsplit]
  -- First term integrates to 0
  have hterm1_int : IntegrableOn (fun t => deriv φ t * ∫ r in t₀..a, f r) (Ioc a b) volume :=
    hdφ_Ioc.mul_const _
  have hterm1_zero : (∫ t in Ioc a b, deriv φ t * ∫ r in t₀..a, f r) = 0 := by
    rw [integral_mul_const]
    have h0 : (∫ t in Ioc a b, deriv φ t) = 0 := by
      rw [← intervalIntegral.integral_of_le hab_le,
        intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ_diff x)
          (hdφ_cont.intervalIntegrable a b), hφb, hφa, sub_self]
    rw [h0, zero_mul]
  -- Second term via Fubini on `μ.prod μ` with `μ = volume.restrict (Ioc a b)`
  set μ : Measure ℝ := volume.restrict (Ioc a b)
  let F : ℝ → ℝ → ℝ := fun t r => if r ≤ t then deriv φ t * f r else 0
  have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      isClosed_le continuous_snd continuous_fst |>.measurableSet
    have hprod_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv φ p.1 * f p.2) (μ.prod μ) :=
      (hdφ_cont.aestronglyMeasurable.comp_fst).mul (hf_Ioc.aestronglyMeasurable.comp_snd)
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) := by
      have hEq : Function.uncurry F =
          ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p : ℝ × ℝ => deriv φ p.1 * f p.2) := by
        ext ⟨t, r⟩
        simp [F, Function.uncurry, Set.indicator]
      rw [hEq]
      exact hprod_meas.indicator hmeas_set
    have hdom : Integrable (fun p : ℝ × ℝ => ‖deriv φ p.1‖ * ‖f p.2‖) (μ.prod μ) :=
      hdφ_Ioc.norm.mul_prod hf_Ioc.norm
    refine hdom.mono' hF_meas (Eventually.of_forall fun ⟨t, r⟩ => ?_)
    by_cases hrt : r ≤ t
    · simp [F, hrt, norm_mul]
    · simp [F, hrt]
      positivity
  have hterm2_eq : ∀ t ∈ Ioc a b,
      deriv φ t * (∫ r in a..t, f r) = ∫ r, F t r ∂μ := by
    intro t ht
    rw [intervalIntegral.integral_of_le ht.1.le]
    have h1 : (∫ r, F t r ∂μ) = ∫ r in Ioc a b, (Iic t).indicator (fun r => deriv φ t * f r) r := by
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
      simp [F, Set.indicator]
    rw [h1, setIntegral_indicator measurableSet_Iic]
    have hinter : Ioc a b ∩ Iic t = Ioc a t := by
      ext r
      simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans ht.2⟩, h2⟩
    rw [hinter, integral_const_mul]
  have hterm2_int : IntegrableOn (fun t => deriv φ t * ∫ r in a..t, f r) (Ioc a b) volume := by
    refine hF_int.integral_prod_left.congr ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    exact (hterm2_eq t ht).symm
  rw [integral_add hterm1_int hterm2_int, hterm1_zero, zero_add]
  have hlhs : (∫ t in Ioc a b, deriv φ t * ∫ r in a..t, f r) = ∫ t, ∫ r, F t r ∂μ ∂μ :=
    setIntegral_congr_fun measurableSet_Ioc hterm2_eq
  rw [hlhs, MeasureTheory.integral_integral_swap hF_int]
  -- Evaluate the inner t-integral for `r ∈ Ioc a b`
  have hrhs_inner : ∀ r ∈ Ioc a b, (∫ t, F t r ∂μ) = -(φ r * f r) := by
    intro r hr
    have h1 : (∫ t, F t r ∂μ) = ∫ t in Ioc a b, (Ici r).indicator (fun t => deriv φ t * f r) t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      simp [F, Set.indicator]
    rw [h1, setIntegral_indicator measurableSet_Ici]
    have hinter : Ioc a b ∩ Ici r = Icc r b := by
      ext t
      simp only [mem_inter_iff, mem_Ioc, mem_Icc]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨hr.1.trans_le h1, h2⟩, h1⟩
    rw [hinter, integral_Icc_eq_integral_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hr.2,
      intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ_diff x)
        (hdφ_cont.intervalIntegrable r b), hφb, zero_sub, neg_mul]
  calc (∫ r, ∫ t, F t r ∂μ ∂μ)
      = ∫ r in Ioc a b, -(φ r * f r) := setIntegral_congr_fun measurableSet_Ioc hrhs_inner
    _ = -(∫ r in Ioc a b, φ r * f r) := integral_neg _
    _ = -(∫ r : ℝ, φ r * f r) := by
        rw [integral_eq_setIntegral_Ioc_of_tsupport_subset htsupp]

/-- Fundamental lemma of the calculus of variations on an open set `J ⊆ ℝ`:
if `k` is locally integrable on `J` and integrates to `0` against every smooth compactly
supported test function with `tsupport η ⊆ J`, then `k = 0` almost everywhere on `J`. -/
private lemma ae_eq_zero_of_integral_mul_eq_zero
    {J : Set ℝ} (hJ_open : IsOpen J) {k : ℝ → ℝ}
    (hk : LocallyIntegrableOn k J volume)
    (horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ J →
      (∫ t : ℝ, η t * k t) = 0) :
    ∀ᵐ t ∂(volume.restrict J), k t = 0 := by
  -- First prove `k = 0` a.e. on every open interval `(a, b)` with `[a, b] ⊆ J`.
  have hIoo : ∀ a b : ℝ, Icc a b ⊆ J → ∀ᵐ t ∂(volume.restrict (Ioo a b)), k t = 0 := by
    intro a b hIcc
    let k' : ℝ → ℝ := (Icc a b).indicator k
    have hk'_int : Integrable k' volume :=
      (hk.integrableOn_compact_subset hIcc isCompact_Icc).integrable_indicator measurableSet_Icc
    let φ : ℕ → ContDiffBump (0 : ℝ) := fun m =>
      ⟨1 / (2 * ((m : ℝ) + 1)), 1 / ((m : ℝ) + 1), by positivity, by
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hm]
        linarith⟩
    have hφ_tend : Tendsto (fun m => (φ m).rOut) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hφ_ratio : ∀ᶠ m in atTop, (φ m).rOut ≤ (2 : ℝ) * (φ m).rIn :=
      Eventually.of_forall fun m => by
        change 1 / ((m : ℝ) + 1) ≤ 2 * (1 / (2 * ((m : ℝ) + 1)))
        have : 2 * (1 / (2 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by field_simp
        linarith
    have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (μ := volume) hφ_tend hφ_ratio hk'_int.locallyIntegrable
    have hae_res : ∀ᵐ x₀ ∂(volume.restrict (Ioo a b)),
        Tendsto (fun m => ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k') x₀)
          atTop (𝓝 (k' x₀)) :=
      ae_restrict_of_ae hae
    filter_upwards [hae_res, ae_restrict_mem measurableSet_Ioo] with x₀ hx₀_tend hx₀_mem
    have hδ : 0 < min (x₀ - a) (b - x₀) := lt_min (sub_pos.mpr hx₀_mem.1) (sub_pos.mpr hx₀_mem.2)
    have hev : ∀ᶠ m in atTop, (φ m).rOut < min (x₀ - a) (b - x₀) :=
      (tendsto_order.mp hφ_tend).2 _ hδ
    have hconv_zero : ∀ᶠ m in atTop,
        ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k') x₀ = 0 := by
      filter_upwards [hev] with m hm
      let η : ℝ → ℝ := fun y => (φ m).normed volume (x₀ - y)
      have hη_smooth : ContDiff ℝ ∞ η :=
        ((φ m).contDiff_normed : ContDiff ℝ ∞ ((φ m).normed volume)).comp
          (contDiff_const.sub contDiff_id)
      have hη_tsupp_ball : tsupport η ⊆ Metric.closedBall x₀ (φ m).rOut := by
        refine closure_minimal ?_ Metric.isClosed_closedBall
        intro y hy
        have hmem : x₀ - y ∈ Function.support ((φ m).normed volume) := hy
        rw [(φ m).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
        exact hmem.le
      have hball_Icc : Metric.closedBall x₀ (φ m).rOut ⊆ Icc a b := by
        intro y hy
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hy
        have h1 : (φ m).rOut < x₀ - a := lt_of_lt_of_le hm (min_le_left _ _)
        have h2 : (φ m).rOut < b - x₀ := lt_of_lt_of_le hm (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hη_supp : HasCompactSupport η :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (φ m).rOut)
          (subset_tsupport η |>.trans hη_tsupp_ball)
      have hη_sub_Icc : tsupport η ⊆ Icc a b := hη_tsupp_ball.trans hball_Icc
      have hη_sub_J : tsupport η ⊆ J := hη_sub_Icc.trans hIcc
      rw [convolution_eq_swap]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      have hcongr : (fun y => (φ m).normed volume (x₀ - y) * k' y) = fun y => η y * k y := by
        ext y
        by_cases hy : y ∈ Icc a b
        · simp [η, k', hy]
        · have hnot : y ∉ tsupport η := fun h => hy (hη_sub_Icc h)
          have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [η, k', hy, h0]
      rw [hcongr]
      exact horth η hη_smooth hη_supp hη_sub_J
    have htend0 : Tendsto
        (fun m => ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] k') x₀)
        atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (hconv_zero.mono fun _ h => h.symm)
    have hk'0 : k' x₀ = 0 := tendsto_nhds_unique hx₀_tend htend0
    simpa [k', Ioo_subset_Icc_self hx₀_mem] using hk'0
  -- Cover `J` by countably many rational intervals `(p, q)` with `[p, q] ⊆ J`.
  let ι := {pq : ℚ × ℚ // Icc (pq.1 : ℝ) (pq.2 : ℝ) ⊆ J}
  have hcover : J = ⋃ pq : ι, Ioo (pq.1.1 : ℝ) (pq.1.2 : ℝ) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open t ht
      obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
      have hIcc : Icc (p : ℝ) (q : ℝ) ⊆ J := by
        intro s hs
        apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact mem_iUnion.mpr ⟨⟨(p, q), hIcc⟩, ⟨hp2, hq1⟩⟩
    · intro ht
      obtain ⟨⟨⟨p, q⟩, hIcc⟩, ht'⟩ := mem_iUnion.mp ht
      exact hIcc (Ioo_subset_Icc_self ht')
  rw [hcover, ae_restrict_iUnion_iff]
  intro ⟨⟨p, q⟩, hIcc⟩
  exact hIoo p q hIcc

/-- 1D Du Bois-Reymond lemma: if `h` is locally integrable on an open interval `J` and its
distributional derivative is `0` on `J`, then `h` is almost everywhere constant on `J`. -/
private lemma exists_ae_eq_const_of_integral_deriv_mul_eq_zero
    {J : Set ℝ} (hJ_open : IsOpen J) (hJ_ord : J.OrdConnected) (hJ_ne : J.Nonempty)
    {h : ℝ → ℝ} (hh : LocallyIntegrableOn h J volume)
    (hderiv : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
      (∫ t : ℝ, deriv φ t * h t) = 0) :
    ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict J), h t = c := by
  -- Construct a smooth bump function `ψ` supported in `J` with `∫ ψ = 1`.
  have ⟨t₀, ht₀⟩ := hJ_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hJ_open t₀ ht₀
  let bump : ContDiffBump t₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : ℝ → ℝ := bump.normed volume
  have hψ_smooth : ContDiff ℝ ∞ ψ := bump.contDiff_normed
  have hψ_supp : HasCompactSupport ψ := bump.hasCompactSupport_normed
  have hψ_sub : tsupport ψ ⊆ J := by
    rw [bump.tsupport_normed_eq]
    intro x hx
    apply hball
    rw [Metric.mem_closedBall] at hx
    rw [Metric.mem_ball]
    have : bump.rOut = r / 2 := rfl
    linarith
  have hψ_int1 : (∫ t : ℝ, ψ t) = 1 := bump.integral_normed
  have hψ_int : Integrable ψ volume := bump.integrable_normed
  let c : ℝ := ∫ t : ℝ, ψ t * h t
  refine ⟨c, ?_⟩
  have hk_loc : LocallyIntegrableOn (fun t => h t - c) J volume :=
    hh.sub (locallyIntegrableOn_const c)
  have horth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ J →
      (∫ t : ℝ, η t * (h t - c)) = 0 := by
    intro η hη_smooth hη_supp hη_sub
    have hη_cont : Continuous η := hη_smooth.continuous
    have hη_int : Integrable η volume := hη_cont.integrable_of_hasCompactSupport hη_supp
    let lam : ℝ := ∫ t : ℝ, η t
    let ξ : ℝ → ℝ := fun t => η t - lam * ψ t
    have hξ_smooth : ContDiff ℝ ∞ ξ := hη_smooth.sub (contDiff_const.mul hψ_smooth)
    have hξ_cont : Continuous ξ := hξ_smooth.continuous
    have hξ_supp : HasCompactSupport ξ := hη_supp.sub hψ_supp.mul_left
    have hξ_sub : tsupport ξ ⊆ J := by
      refine (tsupport_sub (f := η) (g := fun t => lam * ψ t)).trans (union_subset hη_sub ?_)
      exact (tsupport_mul_subset_right (f := fun _ => lam) (g := ψ)).trans hψ_sub
    have hξ_int0 : (∫ t : ℝ, ξ t) = 0 := by
      have : (∫ t : ℝ, ξ t) = (∫ t : ℝ, η t) - lam * (∫ t : ℝ, ψ t) := by
        rw [integral_sub hη_int (hψ_int.const_mul lam), integral_const_mul]
      rw [this, hψ_int1, mul_one, sub_self]
    obtain ⟨a, b, ha, hb, hab, hIcc, hξ_tsupp⟩ :=
      exists_Ioo_subset_of_tsupport_subset hJ_open hJ_ord hJ_ne hξ_supp hξ_sub
    let φ : ℝ → ℝ := fun t => ∫ s in a..t, ξ s
    have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (ξ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hξ_cont.intervalIntegrable a t)
        (hξ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hξ_cont.continuousAt
    have hφ_deriv : deriv φ = ξ := funext fun t => (hφ_hasDeriv t).deriv
    have hφ_diff : Differentiable ℝ φ := fun t => (hφ_hasDeriv t).differentiableAt
    have hφ_smooth : ContDiff ℝ ∞ φ :=
      contDiff_infty_iff_deriv.mpr ⟨hφ_diff, hφ_deriv.symm ▸ hξ_smooth⟩
    have hφ_supp_Icc : Function.support φ ⊆ Icc a b := by
      intro t ht
      by_contra hnot
      apply ht
      show (∫ s in a..t, ξ s) = 0
      rcases lt_or_ge t a with hta | hat
      · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
          intervalIntegral.integral_zero]
        rw [uIcc_of_ge hta.le] at hs
        have hnot_s : s ∉ tsupport ξ := fun h => not_lt.mpr hs.2 (hξ_tsupp h).1
        exact image_eq_zero_of_notMem_tsupport hnot_s
      · have hbt : b < t := by
          by_contra hle
          exact hnot ⟨hat, not_lt.mp hle⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hξ_cont.intervalIntegrable a b) (hξ_cont.intervalIntegrable b t)]
        have h1 : (∫ s in a..b, ξ s) = 0 := by
          rw [intervalIntegral.integral_of_le hab.le]
          have heq : (∫ s in Ioc a b, ξ s) = ∫ s : ℝ, ξ s :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
              image_eq_zero_of_notMem_tsupport fun h => hs (Ioo_subset_Ioc_self (hξ_tsupp h))
          rw [heq, hξ_int0]
        have h2 : (∫ s in b..t, ξ s) = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun s hs => ?_),
            intervalIntegral.integral_zero]
          rw [uIcc_of_le hbt.le] at hs
          have hnot_s : s ∉ tsupport ξ := fun h => not_lt.mpr hs.1 (hξ_tsupp h).2
          exact image_eq_zero_of_notMem_tsupport hnot_s
        rw [h1, h2, add_zero]
    have hφ_tsupp : tsupport φ ⊆ Icc a b := closure_minimal hφ_supp_Icc isClosed_Icc
    have hφ_supp : HasCompactSupport φ :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hφ_supp_Icc
    have hφ_sub : tsupport φ ⊆ J := hφ_tsupp.trans hIcc
    have h0 : (∫ t : ℝ, ξ t * h t) = 0 := by
      simpa [hφ_deriv] using hderiv φ hφ_smooth hφ_supp hφ_sub
    have hηh_int : Integrable (fun t => η t * h t) volume :=
      integrable_mul_of_locallyIntegrableOn hη_cont hη_supp hη_sub hh
    have hψh_int : Integrable (fun t => ψ t * h t) volume :=
      integrable_mul_of_locallyIntegrableOn hψ_smooth.continuous hψ_supp hψ_sub hh
    have hstep1 : (∫ t : ℝ, η t * h t) - lam * c = 0 := by
      have heq : (fun t => ξ t * h t) = fun t => η t * h t - lam * (ψ t * h t) := by
        ext t; simp [ξ, sub_mul, mul_assoc]
      rw [heq, integral_sub hηh_int (hψh_int.const_mul lam), integral_const_mul] at h0
      exact h0
    have hstep2 : (∫ t : ℝ, η t * (h t - c)) = (∫ t : ℝ, η t * h t) - lam * c := by
      have heq : (fun t => η t * (h t - c)) = fun t => η t * h t - η t * c := by
        ext t; ring
      rw [heq, integral_sub hηh_int (hη_int.mul_const c), integral_mul_const]
    rw [hstep2, hstep1]
  have hae := ae_eq_zero_of_integral_mul_eq_zero hJ_open hk_loc horth
  filter_upwards [hae] with t ht
  exact sub_eq_zero.mp ht

end OMA.Mo168261Proof

theorem OMA.solution : type_of% @OMA.S_mo_168261.main := by
  intro n _hn J hJ_open hJ_ord hJ_ne A x ⟨hx_loc, hf_loc, hweak⟩
  have ⟨t₀, ht₀⟩ := hJ_ne
  let f : ℝ → Fin n → ℝ := fun t => (A t).mulVec (x t)
  let g : ℝ → Fin n → ℝ := fun t => ∫ r in t₀..t, f r
  have hf_int_sub : ∀ s ∈ J, ∀ t ∈ J, IntervalIntegrable f volume s t := fun s hs t ht =>
    (hf_loc.integrableOn_compact_subset (hJ_ord.uIcc_subset hs ht) isCompact_uIcc).intervalIntegrable
  -- Coordinate projections of `x`, `f`, `g`
  have hproj_g : ∀ (t : ℝ), t ∈ J → ∀ i : Fin n, g t i = ∫ r in t₀..t, f r i := fun t ht i =>
    ((ContinuousLinearMap.proj (R := ℝ) i).intervalIntegral_comp_comm
      (hf_int_sub t₀ ht₀ t ht)).symm
  have hx_loc_i : ∀ i : Fin n, LocallyIntegrableOn (fun t => x t i) J volume := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).locallyIntegrableOn_comp hx_loc
  have hf_loc_i : ∀ i : Fin n, LocallyIntegrableOn (fun t => f t i) J volume := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).locallyIntegrableOn_comp hf_loc
  -- 1. Continuity of `g` on `J`
  have hg_cont : ContinuousOn g J := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open t ht
    set a := t - ε / 2 with ha_def
    set b := t + ε / 2 with hb_def
    have hab : a ≤ b := by linarith
    have hIcc_J : Icc a b ⊆ J := by
      intro s hs
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ha_J : a ∈ J := hIcc_J ⟨le_rfl, hab⟩
    have h_prim : ContinuousOn (fun u => g a + ∫ r in a..u, f r) (Icc a b) := by
      refine continuousOn_const.add ?_
      have h_int : IntegrableOn f (uIcc a b) volume := by
        rw [uIcc_of_le hab]
        exact hf_loc.integrableOn_compact_subset hIcc_J isCompact_Icc
      simpa [uIcc_of_le hab] using intervalIntegral.continuousOn_primitive_interval h_int
    have h_eq : ∀ u ∈ Icc a b, g u = g a + ∫ r in a..u, f r := fun u hu =>
      (intervalIntegral.integral_add_adjacent_intervals
        (hf_int_sub t₀ ht₀ a ha_J) (hf_int_sub a ha_J u (hIcc_J hu))).symm
    have h_cont_Icc : ContinuousOn g (Icc a b) := h_prim.congr h_eq
    have h_nhds : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact (h_cont_Icc.continuousAt h_nhds).continuousWithinAt
  have hg_loc : LocallyIntegrableOn g J volume := hg_cont.locallyIntegrableOn hJ_open.measurableSet
  -- 2 & 3 & 4. For each coordinate `i`, `x · i - g · i` is a.e. equal to a constant `c i` on `J`.
  have hconst_i : ∀ i : Fin n, ∃ c : ℝ, ∀ᵐ t ∂(volume.restrict J), x t i - g t i = c := by
    intro i
    have hg_loc_i : LocallyIntegrableOn (fun t => g t i) J volume :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).locallyIntegrableOn_comp hg_loc
    refine OMA.Mo168261Proof.exists_ae_eq_const_of_integral_deriv_mul_eq_zero
      hJ_open hJ_ord hJ_ne ((hx_loc_i i).sub hg_loc_i) ?_
    intro φ hφ_smooth hφ_supp hφ_sub
    have hdφ_cont : Continuous (deriv φ) := hφ_smooth.continuous_deriv (by simp)
    have hdφ_sub : tsupport (deriv φ) ⊆ J :=
      (OMA.Mo168261Proof.tsupport_deriv_subset φ).trans hφ_sub
    have hdφ_supp : HasCompactSupport (deriv φ) :=
      HasCompactSupport.of_support_subset_isCompact hφ_supp
        ((subset_tsupport (deriv φ)).trans (OMA.Mo168261Proof.tsupport_deriv_subset φ))
    have hint_x : Integrable (fun t => deriv φ t * x t i) volume :=
      OMA.Mo168261Proof.integrable_mul_of_locallyIntegrableOn
        hdφ_cont hdφ_supp hdφ_sub (hx_loc_i i)
    have hint_g : Integrable (fun t => deriv φ t * g t i) volume :=
      OMA.Mo168261Proof.integrable_mul_of_locallyIntegrableOn
        hdφ_cont hdφ_supp hdφ_sub hg_loc_i
    have hsub_eq : (fun t => deriv φ t * (x t i - g t i)) =
        fun t => deriv φ t * x t i - deriv φ t * g t i := by
      ext t; ring
    rw [hsub_eq, integral_sub hint_x hint_g]
    have hx_ibp : (∫ t : ℝ, deriv φ t * x t i) = -(∫ t : ℝ, φ t * f t i) :=
      hweak φ hφ_smooth hφ_supp hφ_sub i
    have hg_ibp : (∫ t : ℝ, deriv φ t * g t i) = -(∫ t : ℝ, φ t * f t i) := by
      have hcongr : (fun t => deriv φ t * g t i) =
          fun t => deriv φ t * ∫ r in t₀..t, f r i := by
        ext t
        by_cases ht : t ∈ J
        · rw [hproj_g t ht i]
        · have hnot : t ∉ tsupport (deriv φ) := fun h => ht (hdφ_sub h)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul, zero_mul]
      rw [hcongr]
      exact OMA.Mo168261Proof.integral_deriv_mul_primitive
        hJ_open hJ_ord hJ_ne ht₀ (hf_loc_i i) hφ_smooth hφ_supp hφ_sub
    rw [hx_ibp, hg_ibp, sub_self]
  choose c hc using hconst_i
  -- 5. Assemble `y t = c + g t`
  let y : ℝ → Fin n → ℝ := fun t => c + g t
  have hy_ae : ∀ᵐ t ∂(volume.restrict J), y t = x t := by
    have hall : ∀ᵐ t ∂(volume.restrict J), ∀ i : Fin n, x t i - g t i = c i :=
      ae_all_iff.mpr hc
    filter_upwards [hall] with t ht
    ext i
    have hi := ht i
    show c i + g t i = x t i
    linarith
  refine ⟨y, continuousOn_const.add hg_cont, hy_ae, ?_⟩
  intro s hs t ht
  have hsub_uIoc : uIoc s t ⊆ J := uIoc_subset_uIcc.trans (hJ_ord.uIcc_subset hs ht)
  have hy_ae_uIoc : ∀ᵐ r ∂(volume.restrict (uIoc s t)), y r = x r :=
    ae_restrict_of_ae_restrict_of_subset hsub_uIoc hy_ae
  have hint_eq : (∫ r in s..t, (A r).mulVec (y r)) = ∫ r in s..t, f r := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [hy_ae_uIoc] with r hr
    simp [f, hr]
  rw [hint_eq]
  have hg_add : g t = g s + ∫ r in s..t, f r :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf_int_sub t₀ ht₀ s hs) (hf_int_sub s hs t ht)).symm
  show c + g t = c + g s + ∫ r in s..t, f r
  rw [hg_add, add_assoc]
