import OMAStatements.S_mo_261794
import Mathlib

open OMA.S_mo_261794
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace OMA.Proof_mo_261794

private lemma contDiffBump_in_Ioo {a b : ℝ} (hab : a < b) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a b ∧
      (∀ t, 0 ≤ ψ t) ∧ 0 < ψ ((a + b) / 2) := by
  let c : ℝ := (a + b) / 2
  let rIn : ℝ := (b - a) / 6
  let rOut : ℝ := (b - a) / 3
  have hrIn : 0 < rIn := by dsimp [rIn]; linarith
  have hrInOut : rIn < rOut := by dsimp [rIn, rOut]; linarith
  let B : ContDiffBump c := ⟨rIn, rOut, hrIn, hrInOut⟩
  refine ⟨B, B.contDiff, B.hasCompactSupport, ?_, fun _ => B.nonneg, ?_⟩
  · intro t ht
    rw [B.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le] at ht
    dsimp [B, c, rOut] at ht
    exact ⟨by linarith, by linarith⟩
  · have h1 : B c = 1 := B.one_of_mem_closedBall (Metric.mem_closedBall_self hrIn.le)
    rw [h1]
    norm_num

private lemma duBoisReymond_continuous {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T))
    (h0 : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in (0 : ℝ)..T, deriv φ t * f t) = 0) :
    ∀ t ∈ Icc 0 T, f t = f 0 := by
  obtain ⟨ψ₀, hψ₀_cd, hψ₀_supp, hψ₀_tsupp, hψ₀_nn, hψ₀_pos⟩ := contDiffBump_in_Ioo hT
  have hψ₀_int_pos : 0 < ∫ t in (0 : ℝ)..T, ψ₀ t := by
    apply intervalIntegral.integral_pos hT hψ₀_cd.continuous.continuousOn
      (fun t _ => hψ₀_nn t)
    exact ⟨T / 2, ⟨by linarith, by linarith⟩, by simpa using hψ₀_pos⟩
  let Iψ : ℝ := ∫ t in (0 : ℝ)..T, ψ₀ t
  let ψ : ℝ → ℝ := fun t => Iψ⁻¹ * ψ₀ t
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_const.mul hψ₀_cd
  have hψ_supp : HasCompactSupport ψ := hψ₀_supp.mul_left
  have hψ_tsupp : tsupport ψ ⊆ Ioo 0 T :=
    (tsupport_mul_subset_right (f := fun _ => Iψ⁻¹) (g := ψ₀)).trans hψ₀_tsupp
  have hψ_int : (∫ t in (0 : ℝ)..T, ψ t) = 1 := by
    simp only [ψ, intervalIntegral.integral_const_mul]
    exact inv_mul_cancel₀ hψ₀_int_pos.ne'
  let c : ℝ := ∫ t in (0 : ℝ)..T, ψ t * f t
  have h_orth : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      (∫ t in (0 : ℝ)..T, η t * (f t - c)) = 0 := by
    intro η hη_cd hη_supp hη_tsupp
    let k : ℝ := ∫ s in (0 : ℝ)..T, η s
    let ξ : ℝ → ℝ := fun t => η t - k * ψ t
    have hξ_cd : ContDiff ℝ ∞ ξ := hη_cd.sub (contDiff_const.mul hψ_cd)
    have hξ_cont : Continuous ξ := hξ_cd.continuous
    have hξ_supp : HasCompactSupport ξ := hη_supp.sub hψ_supp.mul_left
    have hξ_tsupp : tsupport ξ ⊆ Ioo 0 T := by
      refine (tsupport_sub (f := η) (g := fun t => k * ψ t)).trans ?_
      exact Set.union_subset hη_tsupp
        ((tsupport_mul_subset_right (f := fun _ => k) (g := ψ)).trans hψ_tsupp)
    have hξ_int : (∫ s in (0 : ℝ)..T, ξ s) = 0 := by
      have h1 : IntervalIntegrable η volume 0 T := hη_cd.continuous.intervalIntegrable 0 T
      have h2 : IntervalIntegrable (fun t => k * ψ t) volume 0 T :=
        (continuous_const.mul hψ_cd.continuous).intervalIntegrable 0 T
      simp only [ξ, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
        hψ_int, mul_one, k, sub_self]
    let φ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ξ s
    have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (ξ t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hξ_cont.intervalIntegrable 0 t)
        (hξ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hξ_cont.continuousAt
    have hφ_deriv : deriv φ = ξ := funext fun t => (hφ_hasDeriv t).deriv
    have hφ_cd : ContDiff ℝ ∞ φ := by
      rw [contDiff_infty_iff_deriv]
      exact ⟨fun t => (hφ_hasDeriv t).differentiableAt, hφ_deriv ▸ hξ_cd⟩
    have hφ_tsupp_and_supp : tsupport φ ⊆ Ioo 0 T ∧ HasCompactSupport φ := by
      by_cases hne : (tsupport ξ).Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := hξ_supp.exists_isMinOn hne continuousOn_id
        obtain ⟨b, hb_mem, hb_max⟩ := hξ_supp.exists_isMaxOn hne continuousOn_id
        have ha_pos : 0 < a := (hξ_tsupp ha_mem).1
        have hb_lt : b < T := (hξ_tsupp hb_mem).2
        have hξ_sub : tsupport ξ ⊆ Icc a b := fun s hs => ⟨ha_min hs, hb_max hs⟩
        have hφ_zero : ∀ t, t ∉ Icc a b → φ t = 0 := by
          intro t ht
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with hta | hbt
          · have hzero : ∀ s ∈ uIcc 0 t, ξ s = 0 := by
              intro s hs
              have hs_lt : s < a := by
                rcases mem_uIcc.mp hs with ⟨_, hst⟩ | ⟨_, hs0⟩ <;> linarith
              exact image_eq_zero_of_notMem_tsupport fun h => not_le.mpr hs_lt (hξ_sub h).1
            dsimp [φ]
            rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ)) hzero,
              intervalIntegral.integral_zero]
          · have hsplit := intervalIntegral.integral_add_adjacent_intervals
              (hξ_cont.intervalIntegrable (μ := volume) 0 t)
              (hξ_cont.intervalIntegrable (μ := volume) t T)
            have htail : (∫ s in t..T, ξ s) = 0 := by
              have hzero : ∀ s ∈ uIcc t T, ξ s = 0 := by
                intro s hs
                have hs_gt : b < s := by
                  rcases mem_uIcc.mp hs with ⟨hts, _⟩ | ⟨hTs, _⟩ <;> linarith
                exact image_eq_zero_of_notMem_tsupport fun h => not_le.mpr hs_gt (hξ_sub h).2
              rw [intervalIntegral.integral_congr (μ := volume) (g := fun _ => (0 : ℝ)) hzero,
                intervalIntegral.integral_zero]
            dsimp [φ]
            linarith
        have hsub : tsupport φ ⊆ Icc a b :=
          closure_minimal (fun t ht => by_contra fun hnot => ht (hφ_zero t hnot)) isClosed_Icc
        refine ⟨hsub.trans (fun s hs => ⟨lt_of_lt_of_le ha_pos hs.1, lt_of_le_of_lt hs.2 hb_lt⟩), ?_⟩
        exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hξ0 : ξ = 0 := funext fun s =>
          image_eq_zero_of_notMem_tsupport (by rw [hne]; exact notMem_empty s)
        have hφ0 : φ = 0 := funext fun t => by simp [φ, hξ0]
        rw [hφ0]
        exact ⟨by simp, HasCompactSupport.zero⟩
    have hmain := h0 φ hφ_cd hφ_tsupp_and_supp.2 hφ_tsupp_and_supp.1
    rw [hφ_deriv] at hmain
    have hηf : IntervalIntegrable (fun t => η t * f t) volume 0 T :=
      (hη_cd.continuous.continuousOn.mul hf).intervalIntegrable_of_Icc hT.le
    have hψf : IntervalIntegrable (fun t => k * ψ t * f t) volume 0 T :=
      ((continuous_const.mul hψ_cd.continuous).continuousOn.mul hf).intervalIntegrable_of_Icc hT.le
    have hηc : IntervalIntegrable (fun t => η t * c) volume 0 T :=
      (hη_cd.continuous.mul continuous_const).intervalIntegrable 0 T
    have heq1 : (∫ t in (0 : ℝ)..T, ξ t * f t) =
        (∫ t in (0 : ℝ)..T, η t * f t) - k * (∫ t in (0 : ℝ)..T, ψ t * f t) := by
      have : (fun t => ξ t * f t) = fun t => η t * f t - k * ψ t * f t := by
        ext t; dsimp [ξ]; ring
      rw [this, intervalIntegral.integral_sub hηf hψf]
      congr 1
      have : (fun t => k * ψ t * f t) = fun t => k * (ψ t * f t) := by ext t; ring
      rw [this, intervalIntegral.integral_const_mul]
    have heq2 : (∫ t in (0 : ℝ)..T, η t * (f t - c)) =
        (∫ t in (0 : ℝ)..T, η t * f t) - k * c := by
      have : (fun t => η t * (f t - c)) = fun t => η t * f t - η t * c := by
        ext t; ring
      rw [this, intervalIntegral.integral_sub hηf hηc, intervalIntegral.integral_mul_const]
    rw [heq2, ← heq1]
    exact hmain
  have hIoo : EqOn f (fun _ => c) (Ioo 0 T) := by
    intro t₀ ht₀
    by_contra hne
    have hcont_at : ContinuousAt (fun t => f t - c) t₀ :=
      (hf.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)).sub continuousAt_const
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg : f t₀ - c < 0 := sub_neg.mpr hlt
      have hev : ∀ᶠ t in 𝓝 t₀, f t - c < 0 ∧ t ∈ Ioo 0 T :=
        (hcont_at.eventually (gt_mem_nhds hneg)).and (isOpen_Ioo.mem_nhds ht₀)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨η, hη_cd, hη_supp, hη_tsupp, hη_nn, hη_pos⟩ :=
        contDiffBump_in_Ioo (a := t₀ - δ) (b := t₀ + δ) (by linarith)
      have hdist_of_mem : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht => by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub_Ioo : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T := fun t ht =>
        (hball (hdist_of_mem t ht)).2
      have h_int_zero := h_orth η hη_cd hη_supp (hη_tsupp.trans hsub_Ioo)
      have h_cont_cf : ContinuousOn (fun t => η t * (c - f t)) (Icc 0 T) :=
        hη_cd.continuous.continuousOn.mul (continuousOn_const.sub hf)
      have h_int_pos : 0 < ∫ t in (0 : ℝ)..T, η t * (c - f t) := by
        apply intervalIntegral.integral_pos hT h_cont_cf
        · intro t _
          by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
          · have hlt' : f t - c < 0 := (hball (hdist_of_mem t ht)).1
            exact mul_nonneg (hη_nn t) (by linarith)
          · have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hη_tsupp h)
            simp [hη0]
        · refine ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, mul_pos ?_ (by linarith)⟩
          have : (t₀ - δ + (t₀ + δ)) / 2 = t₀ := by ring
          rwa [this] at hη_pos
      have h_neg_eq : (∫ t in (0 : ℝ)..T, η t * (c - f t)) =
          -(∫ t in (0 : ℝ)..T, η t * (f t - c)) := by
        rw [← intervalIntegral.integral_neg]
        congr 1; ext t; ring
      linarith
    · have hpos : 0 < f t₀ - c := sub_pos.mpr hgt
      have hev : ∀ᶠ t in 𝓝 t₀, 0 < f t - c ∧ t ∈ Ioo 0 T :=
        (hcont_at.eventually (lt_mem_nhds hpos)).and (isOpen_Ioo.mem_nhds ht₀)
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
      obtain ⟨η, hη_cd, hη_supp, hη_tsupp, hη_nn, hη_pos⟩ :=
        contDiffBump_in_Ioo (a := t₀ - δ) (b := t₀ + δ) (by linarith)
      have hdist_of_mem : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht => by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hsub_Ioo : Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T := fun t ht =>
        (hball (hdist_of_mem t ht)).2
      have h_int_zero := h_orth η hη_cd hη_supp (hη_tsupp.trans hsub_Ioo)
      have h_cont_fc : ContinuousOn (fun t => η t * (f t - c)) (Icc 0 T) :=
        hη_cd.continuous.continuousOn.mul (hf.sub continuousOn_const)
      have h_int_pos : 0 < ∫ t in (0 : ℝ)..T, η t * (f t - c) := by
        apply intervalIntegral.integral_pos hT h_cont_fc
        · intro t _
          by_cases ht : t ∈ Ioo (t₀ - δ) (t₀ + δ)
          · have hgt' : 0 < f t - c := (hball (hdist_of_mem t ht)).1
            exact mul_nonneg (hη_nn t) hgt'.le
          · have hη0 : η t = 0 := image_eq_zero_of_notMem_tsupport fun h => ht (hη_tsupp h)
            simp [hη0]
        · refine ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, mul_pos ?_ hpos⟩
          have : (t₀ - δ + (t₀ + δ)) / 2 = t₀ := by ring
          rwa [this] at hη_pos
      linarith
  have hIcc : EqOn f (fun _ => c) (Icc 0 T) :=
    hIoo.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo hT.ne])
  intro t ht
  rw [hIcc ht, hIcc ⟨le_rfl, hT.le⟩]

private lemma ibp_primitive {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 T) volume)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_tsupp : tsupport φ ⊆ Ioo 0 T) :
    (∫ t in (0 : ℝ)..T, deriv φ t * ∫ r in (0 : ℝ)..t, g r) =
      -(∫ t in (0 : ℝ)..T, φ t * g t) := by
  have hφ_deriv_cont : Continuous (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ_cd).2.continuous
  have hφ_zero_T : φ T = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl T) (hφ_tsupp h).2
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  have hderiv_int : Integrable (deriv φ) μ :=
    hφ_deriv_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hprod_int : Integrable (fun p : ℝ × ℝ => deriv φ p.1 * g p.2) (μ.prod μ) :=
    hderiv_int.mul_prod hg
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  have hS_meas : MeasurableSet S :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  let K : ℝ → ℝ → ℝ := fun t r => if r < t then deriv φ t * g r else 0
  have hK_uncurry : Function.uncurry K = S.indicator (fun p : ℝ × ℝ => deriv φ p.1 * g p.2) := by
    ext ⟨t, r⟩
    by_cases hrt : r < t <;> simp [K, S, hrt]
  have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
    rw [hK_uncurry]
    exact hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hlhs : (∫ t, ∫ r, K t r ∂μ ∂μ) =
      ∫ t in (0 : ℝ)..T, deriv φ t * ∫ r in (0 : ℝ)..t, g r := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have h1 : (∫ r, K t r ∂μ) = ∫ r in Ioo 0 T, (Iio t).indicator (fun r => deriv φ t * g r) r := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
      by_cases hrt : r < t <;> simp [K, hrt]
    rw [h1, setIntegral_indicator measurableSet_Iio,
      show Ioo 0 T ∩ Iio t = Ioo 0 t from by
        ext r; simp only [mem_inter_iff, mem_Ioo, mem_Iio]; constructor
        · rintro ⟨⟨h0, _⟩, hrt⟩; exact ⟨h0, hrt⟩
        · rintro ⟨h0, hrt⟩; exact ⟨⟨h0, hrt.trans ht.2⟩, hrt⟩,
      integral_const_mul, intervalIntegral.integral_of_le ht.1.le, integral_Ioc_eq_integral_Ioo]
  have hrhs : (∫ r, ∫ t, K t r ∂μ ∂μ) = -(∫ r in (0 : ℝ)..T, φ r * g r) := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    have h1 : (∫ t, K t r ∂μ) = ∫ t in Ioo 0 T, (Ioi r).indicator (fun t => deriv φ t * g r) t := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      by_cases hrt : r < t <;> simp [K, hrt]
    rw [h1, setIntegral_indicator measurableSet_Ioi,
      show Ioo 0 T ∩ Ioi r = Ioo r T from by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
        · rintro ⟨⟨_, hT'⟩, hrt⟩; exact ⟨hrt, hT'⟩
        · rintro ⟨hrt, hT'⟩; exact ⟨⟨hr.1.trans hrt, hT'⟩, hrt⟩,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.2.le,
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (contDiff_infty_iff_deriv.mp hφ_cd).1 x)
        (hφ_deriv_cont.intervalIntegrable r T),
      hφ_zero_T]
    ring
  rw [← hlhs, hswap, hrhs]

private lemma continuous_pivot
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (i : V →L[ℝ] H) :
    Continuous (pivot i) := by
  have h1 : Continuous (fun h : H => innerSL ℝ h) := (innerSL ℝ).continuous
  have h2 : Continuous (fun f : H →L[ℝ] ℝ => f.comp i) :=
    ((ContinuousLinearMap.compL ℝ V H ℝ).flip i).continuous
  exact h2.comp h1

private lemma tendsto_eLpNorm_translate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} (hg : MemLp g 2 volume) :
    Tendsto (fun s : ℝ => eLpNorm (fun t => g (t + s) - g t) 2 volume) (𝓝 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let η : ℝ≥0∞ := min 1 (ε / 3)
  have hη0 : η ≠ 0 := by
    refine ne_of_gt (lt_min one_pos ?_)
    exact ENNReal.div_pos hε.ne' (by norm_num)
  have hη_top : η ≠ ⊤ := (lt_of_le_of_lt (min_le_left _ _) ENNReal.one_lt_top).ne
  have hη_le : η + η + η ≤ ε := by
    have h3 : η ≤ ε / 3 := min_le_right _ _
    calc η + η + η ≤ ε / 3 + ε / 3 + ε / 3 := add_le_add (add_le_add h3 h3) h3
      _ = 3 * (ε / 3) := by ring
      _ ≤ ε := ENNReal.mul_div_le
  obtain ⟨φ, hφ_supp, hφ_err, hφ_cont, hφ_mem⟩ :=
    hg.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hη0
  have hφ_bdd : Bornology.IsBounded (tsupport φ) := hφ_supp.isBounded
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ Icc (-R) R := by
    obtain ⟨R₀, hR₀⟩ := hφ_bdd.subset_closedBall (0 : ℝ)
    refine ⟨max R₀ 1, by positivity, fun x hx => ?_⟩
    have hx' := hR₀ hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hx'
    exact ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
  let K : Set ℝ := Icc (-(R + 1)) (R + 1)
  have hK_meas : MeasurableSet K := measurableSet_Icc
  let M : ℝ := 2 * (R + 1)
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hη_real_pos : 0 < η.toReal := ENNReal.toReal_pos hη0 hη_top
  let c : ℝ := η.toReal / Real.sqrt M
  have hc_pos : 0 < c := div_pos hη_real_pos (Real.sqrt_pos.mpr hM_pos)
  have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc c hc_pos
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with s hs
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  have hs1 : |s| ≤ 1 := hs.le.trans (min_le_right _ _)
  have hsδ₀ : |s| < δ₀ := lt_of_lt_of_le hs (min_le_left _ _)
  have hmp : MeasurePreserving (fun t : ℝ => t + s) volume volume :=
    measurePreserving_add_right volume s
  have h1 : eLpNorm (fun t => g (t + s) - φ (t + s)) 2 volume ≤ η := by
    have heq : (fun t => g (t + s) - φ (t + s)) = (g - φ) ∘ (fun t => t + s) := rfl
    rw [heq, eLpNorm_comp_measurePreserving (hg.sub hφ_mem).aestronglyMeasurable hmp]
    exact hφ_err
  have h3 : eLpNorm (fun t => φ t - g t) 2 volume ≤ η := by
    have heq : (fun t => φ t - g t) = -(g - φ) := by ext t; simp
    rw [heq, eLpNorm_neg]
    exact hφ_err
  have h2 : eLpNorm (fun t => φ (t + s) - φ t) 2 volume ≤ η := by
    have hsupp_diff : ∀ t, t ∉ K → φ (t + s) - φ t = 0 := by
      intro t ht
      have h1' : t ∉ tsupport φ := fun h => by
        have := hR_sub h
        exact ht ⟨by linarith [this.1], by linarith [this.2]⟩
      have h2' : t + s ∉ tsupport φ := fun h => by
        have := hR_sub h
        have habs := abs_le.mp hs1
        exact ht ⟨by linarith [this.1, habs.2], by linarith [this.2, habs.1]⟩
      rw [image_eq_zero_of_notMem_tsupport h2', image_eq_zero_of_notMem_tsupport h1', sub_self]
    have h_eq_restrict : eLpNorm (fun t => φ (t + s) - φ t) 2 volume =
        eLpNorm (fun t => φ (t + s) - φ t) 2 (volume.restrict K) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
        eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      congr 1
      rw [← lintegral_indicator hK_meas]
      refine lintegral_congr fun t => ?_
      by_cases ht : t ∈ K
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hsupp_diff t ht]
        simp
    rw [h_eq_restrict]
    have hbound : ∀ t : ℝ, ‖φ (t + s) - φ t‖ ≤ c := by
      intro t
      have hdist : dist (t + s) t < δ₀ := by
        rw [Real.dist_eq]; simpa using hsδ₀
      rw [← dist_eq_norm]
      exact (hδ₀ hdist).le
    have hle := eLpNorm_le_of_ae_bound (μ := volume.restrict K)
      (p := 2) (f := fun t => φ (t + s) - φ t) (C := c)
      (Filter.Eventually.of_forall hbound)
    refine hle.trans ?_
    rw [Measure.restrict_apply_univ]
    have hvol : volume K = ENNReal.ofReal M := by
      dsimp [K, M]
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [hvol, ENNReal.toReal_ofNat]
    have hpow : (ENNReal.ofReal M) ^ (2 : ℝ)⁻¹ = ENNReal.ofReal (Real.sqrt M) := by
      rw [Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_pos hM_pos, one_div]
    rw [hpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg M)]
    have hcm : Real.sqrt M * c = η.toReal := mul_div_cancel₀ _ (Real.sqrt_pos.mpr hM_pos).ne'
    rw [hcm, ENNReal.ofReal_toReal hη_top]
  have hdecomp : (fun t => g (t + s) - g t) =
      (fun t => (g (t + s) - φ (t + s)) + (φ (t + s) - φ t)) + (fun t => φ t - g t) := by
    ext t; simp [sub_eq_add_neg]
  have h_asm1 : AEStronglyMeasurable (fun t => g (t + s) - φ (t + s)) volume :=
    (hg.sub hφ_mem).aestronglyMeasurable.comp_measurePreserving hmp
  have h_asm2 : AEStronglyMeasurable (fun t => φ (t + s) - φ t) volume :=
    ((hφ_cont.comp (continuous_id.add continuous_const)).sub hφ_cont).aestronglyMeasurable
  have h_asm3 : AEStronglyMeasurable (fun t => φ t - g t) volume :=
    (hφ_mem.sub hg).aestronglyMeasurable
  have h12 : eLpNorm (fun t => (g (t + s) - φ (t + s)) + (φ (t + s) - φ t)) 2 volume ≤
      eLpNorm (fun t => g (t + s) - φ (t + s)) 2 volume +
        eLpNorm (fun t => φ (t + s) - φ t) 2 volume :=
    eLpNorm_add_le h_asm1 h_asm2 one_le_two
  calc eLpNorm (fun t => g (t + s) - g t) 2 volume
      ≤ eLpNorm (fun t => (g (t + s) - φ (t + s)) + (φ (t + s) - φ t)) 2 volume +
          eLpNorm (fun t => φ t - g t) 2 volume := by
        rw [hdecomp]
        exact eLpNorm_add_le (h_asm1.add h_asm2) h_asm3 one_le_two
    _ ≤ eLpNorm (fun t => g (t + s) - φ (t + s)) 2 volume +
          eLpNorm (fun t => φ (t + s) - φ t) 2 volume +
          eLpNorm (fun t => φ t - g t) 2 volume :=
        add_le_add h12 le_rfl
    _ ≤ η + η + η := add_le_add (add_le_add h1 h2) h3
    _ ≤ ε := hη_le

private lemma integral_representation
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (i : V →L[ℝ] H) {T : ℝ} (hT : 0 < T)
    {u : ℝ → H} {v : ℝ → V →L[ℝ] ℝ}
    (hv_int : IntegrableOn v (Ioo 0 T) volume)
    (hu : ContinuousOn u (Icc 0 T))
    (hweak : HasWeakTimeDerivative i T u v) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      pivot i (u t) - pivot i (u s) = ∫ r in s..t, v r := by
  let U : ℝ → V →L[ℝ] ℝ := fun t => pivot i (u t)
  have hU_cont : ContinuousOn U (Icc 0 T) := (continuous_pivot i).comp_continuousOn hu
  have hv_Ioc : IntegrableOn v (Ioc 0 T) volume :=
    hv_int.congr_set_ae Ioo_ae_eq_Ioc.symm
  have hv_Icc : IntegrableOn v (uIcc 0 T) volume := by
    rw [uIcc_of_le hT.le]
    exact hv_int.congr_set_ae Ioo_ae_eq_Icc.symm
  have hv_ii : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, IntervalIntegrable v volume a b := by
    intro a ha b hb
    have hsub : uIoc a b ⊆ Ioc 0 T := by
      intro x hx
      rcases mem_uIoc.mp hx with ⟨hax, hxb⟩ | ⟨hbx, hxa⟩
      · exact ⟨lt_of_le_of_lt ha.1 hax, hxb.trans hb.2⟩
      · exact ⟨lt_of_le_of_lt hb.1 hbx, hxa.trans ha.2⟩
    exact intervalIntegrable_iff.mpr (hv_Ioc.mono_set hsub)
  let G : ℝ → V →L[ℝ] ℝ := fun t => ∫ r in (0 : ℝ)..t, v r
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval hv_Icc
    simpa [uIcc_of_le hT.le] using h
  have hU_eq_G : ∀ t ∈ Icc (0 : ℝ) T, U t - U 0 = G t := by
    intro t ht
    ext z
    let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ z
    have hGz : ∀ x ∈ Icc (0 : ℝ) T, (G x) z = ∫ r in (0 : ℝ)..x, (v r) z := fun x hx =>
      (ev.intervalIntegral_comp_comm (hv_ii 0 ⟨le_rfl, hT.le⟩ x hx)).symm
    have hfz_cont : ContinuousOn (fun x => (U x - G x) z) (Icc 0 T) :=
      ev.continuous.comp_continuousOn (hU_cont.sub hG_cont)
    have hfz_zero : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
        (∫ x in (0 : ℝ)..T, deriv φ x * (U x - G x) z) = 0 := by
      intro φ hφ_cd hφ_supp hφ_tsupp
      have hderiv_cont : Continuous (deriv φ) :=
        (contDiff_infty_iff_deriv.mp hφ_cd).2.continuous
      have h1 : IntervalIntegrable (fun x => deriv φ x * (U x) z) volume 0 T :=
        (hderiv_cont.continuousOn.mul
          (ev.continuous.comp_continuousOn hU_cont)).intervalIntegrable_of_Icc hT.le
      have h2 : IntervalIntegrable (fun x => deriv φ x * (G x) z) volume 0 T :=
        (hderiv_cont.continuousOn.mul
          (ev.continuous.comp_continuousOn hG_cont)).intervalIntegrable_of_Icc hT.le
      have hsub_eq : (fun x => deriv φ x * (U x - G x) z) =
          fun x => deriv φ x * (U x) z - deriv φ x * (G x) z := by
        ext x; simp [mul_sub]
      rw [hsub_eq, intervalIntegral.integral_sub h1 h2]
      have hw := hweak z φ hφ_cd hφ_supp hφ_tsupp
      have hibp : (∫ x in (0 : ℝ)..T, deriv φ x * (G x) z) =
          -(∫ x in (0 : ℝ)..T, φ x * (v x) z) := by
        have hcongr : (∫ x in (0 : ℝ)..T, deriv φ x * (G x) z) =
            ∫ x in (0 : ℝ)..T, deriv φ x * ∫ r in (0 : ℝ)..x, (v r) z := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le hT.le] at hx
          dsimp only
          rw [hGz x hx]
        rw [hcongr]
        exact ibp_primitive hT (ev.integrable_comp hv_int) hφ_cd hφ_tsupp
      dsimp [U] at hw ⊢
      linarith
    have hconst := duBoisReymond_continuous hT hfz_cont hfz_zero t ht
    have hG0 : G 0 = 0 := by simp [G]
    simp only [FunLike.coe_sub, Pi.sub_apply, hG0, sub_zero] at hconst ⊢
    change (U t) z - (U 0) z = (G t) z
    linarith
  intro s hs t ht
  have h1 := hU_eq_G t ht
  have h2 := hU_eq_G s hs
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hv_ii 0 ⟨le_rfl, hT.le⟩ s hs) (hv_ii s hs t ht)
  dsimp [U, G] at h1 h2
  calc pivot i (u t) - pivot i (u s)
      = (pivot i (u t) - pivot i (u 0)) - (pivot i (u s) - pivot i (u 0)) := by abel
    _ = (∫ r in (0 : ℝ)..t, v r) - (∫ r in (0 : ℝ)..s, v r) := by rw [h1, h2]
    _ = ∫ r in s..t, v r := (eq_sub_of_add_eq' hadj).symm

private lemma diff_quotient_eq_avg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {U v : ℝ → E}
    (hv_int : IntegrableOn v (Ioo 0 T) volume)
    (hU_diff : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, U t - U s = ∫ r in s..t, v r)
    {h : ℝ} (hh : 0 < h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    h⁻¹ • (U (min (t + h) T) - U t) - v t =
      h⁻¹ • ∫ s in Ioo (0 : ℝ) h, ((Ioo (0 : ℝ) T).indicator v (t + s) -
        (Ioo (0 : ℝ) T).indicator v t) := by
  let g : ℝ → E := (Ioo (0 : ℝ) T).indicator v
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hv_int
  have hmin_mem : min (t + h) T ∈ Icc (0 : ℝ) T :=
    ⟨le_min (by linarith [ht.1]) hT.le, min_le_right _ _⟩
  rw [hU_diff t ⟨ht.1.le, ht.2.le⟩ (min (t + h) T) hmin_mem]
  have h_int_eq : (∫ r in t..min (t + h) T, v r) = ∫ r in t..(t + h), g r := by
    by_cases hle : t + h ≤ T
    · rw [min_eq_left hle, intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr_mem : r ∈ Ioo (0 : ℝ) T := ⟨ht.1.trans hr.1, hr.2.trans_le hle⟩
      simp [g, hr_mem]
    · push Not at hle
      rw [min_eq_right hle.le]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hg_int.intervalIntegrable (a := t) (b := T))
        (hg_int.intervalIntegrable (a := T) (b := t + h))
      rw [← hsplit]
      have htail : (∫ r in T..(t + h), g r) = 0 := by
        rw [intervalIntegral.integral_of_le hle.le, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
        have hr_not : r ∉ Ioo (0 : ℝ) T := fun h' => not_lt.mpr h'.2.le hr.1
        simp [g, hr_not]
      rw [htail, add_zero, intervalIntegral.integral_of_le ht.2.le,
        intervalIntegral.integral_of_le ht.2.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
      have hr_mem : r ∈ Ioo (0 : ℝ) T := ⟨ht.1.trans hr.1, hr.2⟩
      simp [g, hr_mem]
  rw [h_int_eq]
  have hshift : (∫ r in t..(t + h), g r) = ∫ s in (0 : ℝ)..h, g (t + s) := by
    have := intervalIntegral.integral_comp_add_left g t (a := (0 : ℝ)) (b := h)
    simp only [add_zero] at this
    exact this.symm
  rw [hshift, intervalIntegral.integral_of_le hh.le, integral_Ioc_eq_integral_Ioo]
  have hgt : v t = g t := by simp [g, ht]
  have hconst : h⁻¹ • ∫ s in Ioo (0 : ℝ) h, g t = g t := by
    rw [setIntegral_const, smul_smul, Measure.real_def, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hh.le, inv_mul_cancel₀ hh.ne', one_smul]
  have hsub_int : (∫ s in Ioo (0 : ℝ) h, (g (t + s) - g t)) =
      (∫ s in Ioo (0 : ℝ) h, g (t + s)) - ∫ s in Ioo (0 : ℝ) h, g t := by
    apply integral_sub
    · exact ((measurePreserving_add_left volume t).integrable_comp_emb
        (measurableEmbedding_addLeft t) |>.mpr hg_int).integrableOn
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  change h⁻¹ • (∫ s in Ioo (0 : ℝ) h, g (t + s)) - v t =
    h⁻¹ • ∫ s in Ioo (0 : ℝ) h, (g (t + s) - g t)
  rw [hgt, hsub_int, smul_sub, hconst]

private lemma l2_avg_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T h : ℝ} (hh : 0 < h) {D g g' : ℝ → E}
    (hg'_sm : StronglyMeasurable g') (hg'_ae : g =ᵐ[volume] g')
    (hD_rep : ∀ t ∈ Ioo (0 : ℝ) T, D t = h⁻¹ • ∫ s in Ioo (0 : ℝ) h, (g (t + s) - g t))
    {ε : ℝ≥0∞} (hε : ∀ s ∈ Ioo (0 : ℝ) h, eLpNorm (fun t => g' (t + s) - g' t) 2 volume ≤ ε) :
    eLpNorm D 2 (volume.restrict (Ioo (0 : ℝ) T)) ≤ ε := by
  have hpointwise : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ‖D t‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal h)⁻¹ *
        ∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ) := by
    have hae_gt : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), g t = g' t :=
      ae_restrict_of_ae hg'_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_gt] with t ht hgt
    have hshift_ae :
        (fun s => g (t + s)) =ᵐ[volume.restrict (Ioo (0 : ℝ) h)] (fun s => g' (t + s)) := by
      have hmp := measurePreserving_add_left volume t
      exact ae_restrict_of_ae (hmp.quasiMeasurePreserving.ae_eq_comp hg'_ae)
    have hDt : D t = h⁻¹ • ∫ s in Ioo (0 : ℝ) h, (g' (t + s) - g' t) := by
      rw [hD_rep t ht]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hshift_ae] with s hs
      rw [hs, hgt]
    rw [hDt]
    have h_enorm_smul : ‖h⁻¹ • ∫ s in Ioo (0 : ℝ) h, (g' (t + s) - g' t)‖ₑ =
        (ENNReal.ofReal h)⁻¹ * ‖∫ s in Ioo (0 : ℝ) h, (g' (t + s) - g' t)‖ₑ := by
      rw [enorm_smul, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hh),
        ENNReal.ofReal_inv_of_pos hh]
    rw [h_enorm_smul]
    have h_le1 : ‖∫ s in Ioo (0 : ℝ) h, (g' (t + s) - g' t)‖ₑ ≤
        ∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ :=
      enorm_integral_le_lintegral_enorm _
    have h_cs : (∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ) ≤
        (ENNReal.ofReal h) ^ (1 / (2 : ℝ)) *
          (∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      have hmeas : AEMeasurable (fun s => ‖g' (t + s) - g' t‖ₑ)
          (volume.restrict (Ioo (0 : ℝ) h)) :=
        ((hg'_sm.comp_measurable (measurable_const.add measurable_id)).sub
          stronglyMeasurable_const).enorm.aemeasurable
      have hpq : Real.HolderConjugate 2 2 := by
        rw [Real.holderConjugate_iff]
        norm_num
      have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo (0 : ℝ) h))
        hpq (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hmeas
      simpa [Real.volume_Ioo, sub_zero, ENNReal.one_rpow] using hho
    have h_comb : (ENNReal.ofReal h)⁻¹ * ‖∫ s in Ioo (0 : ℝ) h, (g' (t + s) - g' t)‖ₑ ≤
        (ENNReal.ofReal h)⁻¹ * ((ENNReal.ofReal h) ^ (1 / (2 : ℝ)) *
          (∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) := by
      gcongr
      exact h_le1.trans h_cs
    have h_sq := ENNReal.rpow_le_rpow h_comb (by norm_num : (0 : ℝ) ≤ 2)
    refine h_sq.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
    have hne0 : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh).ne'
    have hne_top : ENNReal.ofReal h ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [← mul_assoc]
    congr 1
    rw [sq, mul_assoc, ENNReal.inv_mul_cancel hne0 hne_top, mul_one]
  have hmeas_pair :
      Measurable (Function.uncurry fun t s : ℝ => ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ)) := by
    have h1 : StronglyMeasurable (fun p : ℝ × ℝ => g' (p.1 + p.2)) :=
      hg'_sm.comp_measurable (measurable_fst.add measurable_snd)
    have h2 : StronglyMeasurable (fun p : ℝ × ℝ => g' p.1) :=
      hg'_sm.comp_measurable measurable_fst
    exact (h1.sub h2).enorm.pow_const (2 : ℝ)
  have h_lint : (∫⁻ t in Ioo (0 : ℝ) T, ‖D t‖ₑ ^ (2 : ℝ)) ≤ ε ^ (2 : ℝ) := by
    calc (∫⁻ t in Ioo (0 : ℝ) T, ‖D t‖ₑ ^ (2 : ℝ))
        ≤ ∫⁻ t in Ioo (0 : ℝ) T, (ENNReal.ofReal h)⁻¹ *
            ∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ) :=
          lintegral_mono_ae hpointwise
      _ ≤ ∫⁻ t, (ENNReal.ofReal h)⁻¹ *
            ∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ) :=
          setLIntegral_le_lintegral _ _
      _ = (ENNReal.ofReal h)⁻¹ *
            ∫⁻ t, ∫⁻ s in Ioo (0 : ℝ) h, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ) :=
          lintegral_const_mul _ hmeas_pair.lintegral_prod_right'
      _ = (ENNReal.ofReal h)⁻¹ *
            ∫⁻ s in Ioo (0 : ℝ) h, ∫⁻ t, ‖g' (t + s) - g' t‖ₑ ^ (2 : ℝ) := by
          congr 1
          exact lintegral_lintegral_swap hmeas_pair.aemeasurable
      _ ≤ (ENNReal.ofReal h)⁻¹ * ∫⁻ s in Ioo (0 : ℝ) h, ε ^ (2 : ℝ) := by
          refine mul_le_mul le_rfl (setLIntegral_mono' measurableSet_Ioo fun s hs => ?_)
            zero_le zero_le
          have hεs := hε s hs
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hεs
          have hsq := ENNReal.rpow_le_rpow hεs (by norm_num : (0 : ℝ) ≤ 2)
          rw [← ENNReal.rpow_mul] at hsq
          simpa using hsq
      _ = ε ^ (2 : ℝ) := by
          rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm (ε ^ (2 : ℝ)), ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hh).ne' ENNReal.ofReal_ne_top,
            one_mul]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h1 := ENNReal.rpow_le_rpow h_lint (by norm_num : (0 : ℝ) ≤ 1 / (2 : ℝ))
  rw [← ENNReal.rpow_mul] at h1
  simpa using h1

private lemma memLp_two_integrableOn
    {E : Type*} [NormedAddCommGroup E] {T : ℝ} {v : ℝ → E}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T))) :
    IntegrableOn v (Ioo 0 T) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  exact hv.integrable one_le_two

private lemma tendsto_diff_quotient_of_integral_rep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {U v : ℝ → E}
    (hv : MemLp v 2 (volume.restrict (Ioo 0 T)))
    (hU_diff : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, U t - U s = ∫ r in s..t, v r) :
    Tendsto
      (fun h : ℝ => eLpNorm
        (fun t => h⁻¹ • (U (min (t + h) T) - U t) - v t)
        2 (volume.restrict (Ioo (0 : ℝ) T)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hv_int : IntegrableOn v (Ioo 0 T) volume := memLp_two_integrableOn hv
  let g : ℝ → E := (Ioo (0 : ℝ) T).indicator v
  have hg_memLp : MemLp g 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo).mpr hv
  let g' : ℝ → E := hg_memLp.aestronglyMeasurable.mk g
  have hg'_sm : StronglyMeasurable g' := hg_memLp.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_ae : g =ᵐ[volume] g' := hg_memLp.aestronglyMeasurable.ae_eq_mk
  have hg'_memLp : MemLp g' 2 volume := hg_memLp.ae_eq hg'_ae
  have htrans := tendsto_eLpNorm_translate hg'_memLp
  rw [ENNReal.tendsto_nhds_zero] at htrans ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (htrans ε hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun h hh_ball hh_pos => ?_⟩
  rw [mem_Ioi] at hh_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos] at hh_ball
  refine l2_avg_bound (T := T) (h := h)
    (D := fun t => h⁻¹ • (U (min (t + h) T) - U t) - v t)
    (g := g) (g' := g') hh_pos hg'_sm hg'_ae
    (fun t ht => diff_quotient_eq_avg hT hv_int hU_diff hh_pos ht) fun s hs => ?_
  apply hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
  exact hs.2.trans hh_ball

end OMA.Proof_mo_261794

theorem OMA.solution : type_of% @OMA.S_mo_261794.main := by
  intro V H _ _ _ _ _ _ _ i _ _ T hT _ u v _ hv hu _ hweak
  have hv_int : IntegrableOn v (Ioo 0 T) volume :=
    OMA.Proof_mo_261794.memLp_two_integrableOn hv
  exact OMA.Proof_mo_261794.tendsto_diff_quotient_of_integral_rep
    (U := fun t => pivot i (u t)) hT hv
    (OMA.Proof_mo_261794.integral_representation i hT hv_int hu hweak)
