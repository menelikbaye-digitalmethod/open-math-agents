import FormalConjectures.ErdosProblems.«1204»

/-!
A one-sided prime number estimate from the boundary values of the von Mangoldt
L-series. Fourier smoothing of the bounded Chebyshev error on the logarithmic
scale gives the lower bound needed for the prime-index estimate.

The prime-index and admissible-set arguments are adapted from @Halldon.
-/

namespace OMA.PrimeLowerBound

open Filter MeasureTheory Set Real FourierTransform Asymptotics
open Complex hiding log exp sqrt
open scoped Topology ContDiff FourierTransform Chebyshev ArithmeticFunction.vonMangoldt
open scoped ComplexConjugate Convolution SchwartzMap

noncomputable section

private def ratio (x : ℝ) : ℝ := ψ (exp x) / exp x

private theorem ratio_measurable : Measurable ratio :=
  (Chebyshev.psi_mono.measurable.comp continuous_exp.measurable).div continuous_exp.measurable

private theorem ratio_nonneg (x : ℝ) : 0 ≤ ratio x := by unfold ratio; positivity

private theorem ratio_le (x : ℝ) : ratio x ≤ log 4 + 4 :=
  (div_le_iff₀ (exp_pos x)).2 (Chebyshev.psi_le_const_mul_self (exp_nonneg x))

private def err : ℝ → ℝ := (Ioi 0).indicator (fun x ↦ ratio x - 1)

private theorem err_measurable : Measurable err :=
  (ratio_measurable.sub measurable_const).indicator measurableSet_Ioi

private theorem err_bound (x : ℝ) : ‖err x‖ ≤ log 4 + 5 := by
  have hlog : 0 ≤ log 4 := log_nonneg (by norm_num)
  by_cases hx : 0 < x
  · rw [err, indicator_of_mem (show x ∈ Ioi 0 from hx), Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ratio_nonneg x, ratio_le x]
  · rw [err, indicator_of_notMem (show x ∉ Ioi 0 from hx), norm_zero]
    linarith

private def regular (s : ℂ) : ℂ :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1 s

private theorem regular_eq {s : ℂ} (hs : 1 < s.re) :
    regular s = LSeries (fun n ↦ (Λ n : ℂ)) s - 1 / (s - 1) := by
  rw [regular, ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (q := 1) isUnit_one hs]
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one,
    inv_one, one_div, sub_left_inj]
  apply LSeries_congr
  intro n _
  simp [Subsingleton.eq_one (n : ZMod 1)]

private def boundary (s : ℂ) : ℂ := (regular (s + 1) - 1) / (s + 1)

private theorem boundary_continuous : ContinuousOn boundary {s | 0 ≤ s.re} := by
  have hc : ContinuousOn regular {s | 1 ≤ s.re} :=
    ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  refine ((hc.comp (continuous_id.add continuous_const).continuousOn ?_).sub
    continuousOn_const).div (continuous_id.add continuous_const).continuousOn ?_
  · intro s hs
    simpa [add_re] using (show 0 ≤ s.re from hs)
  · intro s hs
    apply Complex.ne_zero_of_re_pos
    simp only [add_re, one_re]
    exact add_pos_of_nonneg_of_pos hs zero_lt_one

private theorem vonMangoldt_sum (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n) = ψ x := rfl

private theorem psi_mellin {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n ↦ (Λ n : ℂ)) s =
      s * ∫ x in Ioi (1 : ℝ), (ψ x : ℂ) * (x : ℂ) ^ (-(s + 1)) := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    simp only [rpow_one]
    refine isBigO_iff.mpr ⟨log 4 + 4, .of_forall fun n ↦ ?_⟩
    have hn : (∑ k ∈ Finset.Icc 1 n, Λ k) = ψ (n : ℝ) := by
      simpa using vonMangoldt_sum (n : ℝ)
    rw [hn]
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg n), Real.norm_of_nonneg
      (Chebyshev.psi_nonneg _)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  simpa only [← Complex.ofReal_sum, vonMangoldt_sum] using
    LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hs hO
      (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

private theorem laplace_eq {s : ℂ} (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), ((ratio t - 1 : ℝ) : ℂ) * Complex.exp (-s * t)) = boundary s := by
  have he := integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) 0
  have hr : IntegrableOn (fun t ↦ (ratio t : ℂ) * Complex.exp (-s * t)) (Ioi 0) :=
    he.bdd_mul (Complex.continuous_ofReal.measurable.comp ratio_measurable).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa [Complex.norm_real, abs_of_nonneg (ratio_nonneg t)] using ratio_le t)
  have hsm : 1 < (s + 1).re := by simpa [add_re] using hs
  have hs0 := Complex.ne_zero_of_re_pos hs
  have hs1 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hsm)
  have hM := psi_mellin hsm
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi] at hM
  have hrw (t : ℝ) :
      exp t • ((ψ (exp t) : ℂ) * (exp t : ℂ) ^ (-((s + 1) + 1))) =
        (ratio t : ℂ) * Complex.exp (-s * t) := by
    have ht : (exp t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (exp_pos t).ne'
    rw [ratio, Complex.ofReal_div, real_smul, cpow_def_of_ne_zero ht,
      ← ofReal_log (exp_nonneg t), Real.log_exp]
    rw [ofReal_exp]
    have hex : (t : ℂ) * (-((s + 1) + 1)) = -s * t + -(t : ℂ) + -(t : ℂ) := by ring
    rw [hex, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  simp only [hrw] at hM
  push_cast
  simp_rw [sub_mul, one_mul]
  rw [integral_sub hr he, integral_exp_mul_complex_Ioi (a := -s) (by simpa),
    boundary, regular_eq hsm, add_sub_cancel_right]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero, div_neg]
  rw [hM]
  field_simp
  ring

private def damp (σ : ℝ) (x : ℝ) : ℂ := (err x : ℂ) * (exp (-σ * x) : ℝ)

private theorem damp_measurable (σ : ℝ) : Measurable (damp σ) :=
  (Complex.continuous_ofReal.measurable.comp err_measurable).mul (by fun_prop)

private theorem damp_bound {σ : ℝ} (hσ : 0 ≤ σ) (x : ℝ) : ‖damp σ x‖ ≤ log 4 + 5 := by
  by_cases hx : 0 < x
  · rw [damp, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) hx.le))).trans (err_bound x)
  · simp [damp, err, indicator_of_notMem (show x ∉ Ioi 0 from hx)]
    positivity

private theorem damp_integrable {σ : ℝ} (hσ : 0 < σ) : Integrable (damp σ) := by
  have hi := (integrable_indicator_iff measurableSet_Ioi).2
    ((integrableOn_exp_mul_Ioi (a := -σ) (neg_neg_of_pos hσ) 0).const_mul (log 4 + 5))
  refine hi.mono' (damp_measurable σ).aestronglyMeasurable (.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · rw [indicator_of_mem (show t ∈ Ioi 0 from ht), damp, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (exp_nonneg _)]
    exact mul_le_mul_of_nonneg_right (err_bound t) (exp_nonneg _)
  · simp [damp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)]

private def phase (x y : ℝ) : ℂ := Complex.exp (↑(-2 * π * x * y) * I)

private theorem phase_norm (x y : ℝ) : ‖phase x y‖ = 1 := by
  simp [phase, Complex.norm_exp, mul_re]

private theorem fourier_integral (φ : ℝ → ℂ) (x : ℝ) :
    𝓕 φ x = ∫ y, phase y x * φ y := by
  simp only [phase, Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]

private theorem damp_fourier {σ : ℝ} (hσ : 0 < σ) (w : ℝ) :
    𝓕 (damp σ) w = boundary ((σ : ℂ) + (2 * π * w : ℝ) * I) := by
  have hp : 0 < ((σ : ℂ) + (2 * π * w : ℝ) * I).re := by simp [add_re, mul_re, hσ]
  rw [fourier_integral, ← laplace_eq hp, ← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 < t
  · simp only [damp, err, indicator_of_mem (show t ∈ Ioi 0 from ht), phase, ofReal_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · simp [damp, err, indicator_of_notMem (show t ∉ Ioi 0 from ht)]

-- Passing to the boundary gives decay against every integrable Fourier test
-- whose frequency support is compact.
private theorem smooth_decay {φ : ℝ → ℂ} (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (hft : Integrable (𝓕 φ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ ∫ y, (err y : ℂ) * 𝓕 φ (a * (y - x))) atTop (𝓝 0) := by
  let G (σ w : ℝ) := boundary ((σ : ℂ) + (2 * π * (a * w) : ℝ) * I)
  have hG : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Ici 0 ×ˢ univ) :=
    boundary_continuous.comp (by fun_prop) (by
      intro p hp
      simpa [G, add_re, mul_re] using (mem_prod.mp hp).1)
  have htop := (Real.zero_at_infty_fourier fun w ↦ G 0 w * φ w).comp
    ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha)).mono_right atBot_le_cocompact)
  refine htop.congr fun x ↦ ?_
  have hr : ContinuousOn (fun σ ↦ ∫ w, phase w (-(a * x)) * (G σ w * φ w)) (Ici 0) := by
    apply continuousOn_integral_of_compact_support hcs.isCompact
    · exact (by unfold phase; fun_prop : Continuous fun p : ℝ × ℝ ↦
        phase p.2 (-(a * x))).continuousOn.mul (hG.mul (hφ.comp continuous_snd).continuousOn)
    · intro σ w _ hw
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hi := (hft.comp_mul_left' ha.ne').comp_sub_right x
  have hl : Tendsto (fun σ : ℝ ↦ ∫ y, damp σ y * 𝓕 φ (a * (y - x))) (𝓝[>] 0)
      (𝓝 (∫ y, (err y : ℂ) * 𝓕 φ (a * (y - x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y ↦ (log 4 + 5) * ‖𝓕 φ (a * (y - x))‖)
      (.of_forall fun σ ↦ (damp_measurable σ).aestronglyMeasurable.mul hi.1) ?_
      (hi.norm.const_mul _) (.of_forall fun y ↦ ?_)
    · refine eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ .of_forall fun y ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (damp_bound hσ.le y) (norm_nonneg _)
    · have hc : Continuous (fun σ ↦ damp σ y * 𝓕 φ (a * (y - x))) := by unfold damp; fun_prop
      simpa [damp] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have heq {σ : ℝ} (hσ : 0 < σ) :
      (∫ y, damp σ y * 𝓕 φ (a * (y - x))) =
        ∫ w, phase w (-(a * x)) * (G σ w * φ w) := by
    have hdi := damp_integrable hσ
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hcs
    calc
      _ = ∫ y, ∫ w, phase w (a * (y - x)) * (damp σ y * φ w) := by
        simp_rw [fourier_integral, ← integral_const_mul]
        congr with y
        congr with w
        ring
      _ = ∫ w, ∫ y, phase w (a * (y - x)) * (damp σ y * φ w) := by
        apply integral_integral_swap
        exact (hdi.norm.mul_prod hφi.norm).mono'
          ((by unfold phase; fun_prop : Continuous fun p : ℝ × ℝ ↦
            phase p.2 (a * (p.1 - x))).aestronglyMeasurable.mul (hdi.1.comp_fst.mul hφi.1.comp_snd))
          (.of_forall fun ⟨y, w⟩ ↦ by simp [phase_norm])
      _ = _ := by
        congr with w
        have hp (y : ℝ) : phase w (a * (y - x)) = phase w (-(a * x)) * phase y (a * w) := by
          unfold phase
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        dsimp only [G]
        rw [← damp_fourier hσ, fourier_integral, ← integral_mul_const, ← integral_const_mul]
        congr with y
        rw [hp]
        ring
  rw [Function.comp_apply, fourier_integral]
  exact (tendsto_nhds_unique_of_eventuallyEq hl
    ((hr 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall fun σ hσ ↦ heq hσ)).symm

-- Autocorrelating a frequency bump yields a nonnegative integrable kernel.
set_option maxHeartbeats 800000 in
private theorem smoothing_kernel :
    ∃ (φ : 𝓢(ℝ, ℂ)) (K : ℝ → ℝ), HasCompactSupport φ ∧ Integrable K ∧
      0 < (∫ u, K u) ∧ (∀ u, 0 ≤ K u) ∧ ∀ u, (𝓕 φ) u = (K u : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := default
  have hb : HasCompactSupport (ofRealCLM ∘ (bump : ℝ → ℝ)) :=
    bump.hasCompactSupport.comp_left rfl
  let b := hb.toSchwartzMap (ofRealCLM.contDiff.comp bump.contDiff)
  let neg := LinearIsometryEquiv.neg ℝ (E := ℝ)
  let c := SchwartzMap.postcompCLM (conjCLE : ℂ →L[ℝ] ℂ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ neg.toContinuousLinearEquiv b)
  have hc : HasCompactSupport (c : ℝ → ℂ) :=
    (hb.comp_homeomorph neg.toHomeomorph).comp_left (g := conjCLE) (by simp)
  let B := ContinuousLinearMap.mul ℂ ℂ
  let φ := SchwartzMap.convolution B b c
  have hcs : HasCompactSupport (φ : ℝ → ℂ) := by
    have h : (φ : ℝ → ℂ) = (b ⋆[B] c : ℝ → ℂ) :=
      funext (SchwartzMap.convolution_apply B b c)
    rw [h]
    exact hb.convolution B hc
  have hF (u : ℝ) : (𝓕 c) u = conj ((𝓕 b) u) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, fourier_integral, fourier_integral,
      ← integral_conj, ← integral_neg_eq_self (fun w ↦ conj (phase w u * b w))]
    apply integral_congr_ae
    filter_upwards with w
    have hp : phase w u = conj (phase (-w) u) := by
      rw [phase, phase, ← Complex.exp_conj]
      congr 1
      simp [mul_assoc, conj_ofNat]
    change phase w u * conj (b (-w)) = conj (phase (-w) u * b (-w))
    rw [hp, map_mul]
  let K (u : ℝ) := ‖(𝓕 b) u‖ ^ 2
  have hK (u : ℝ) : (𝓕 φ) u = (K u : ℂ) := by
    rw [SchwartzMap.fourier_convolution]
    change (𝓕 b) u * (𝓕 c) u = (K u : ℂ)
    rw [hF, mul_conj, normSq_eq_norm_sq]
  have hi : Integrable K := by
    have eq : K = fun u ↦ ((𝓕 φ) u).re := funext fun u ↦ by rw [hK, ofReal_re]
    rw [eq]
    exact reCLM.integrable_comp (𝓕 φ).integrable
  have hb0 : (𝓕 b) 0 ≠ 0 := by
    rw [SchwartzMap.fourier_coe, fourier_integral]
    simp only [phase, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    change (∫ w, (bump w : ℂ)) ≠ 0
    rw [integral_complex_ofReal]
    exact ofReal_ne_zero.mpr (bump.integral_pos (μ := volume)).ne'
  exact ⟨φ, K, hcs, hi,
    integral_pos_of_integrable_nonneg_nonzero ((𝓕 b).continuous.norm.pow 2) hi
      (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.2 hb0)),
    fun _ ↦ sq_nonneg _, hK⟩

private theorem rescaled_decay {φ : 𝓢(ℝ, ℂ)} (hcs : HasCompactSupport φ)
    {K : ℝ → ℝ} (hK : ∀ u, (𝓕 φ) u = (K u : ℂ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ ∫ u, err (x + u / a) * K u) atTop (𝓝 0) := by
  have h := smooth_decay φ.continuous hcs (𝓕 φ).integrable ha
  refine tendsto_ofReal_iff.mp ?_
  simpa only [mul_zero, ofReal_zero] using (h.const_mul (a : ℂ)).congr fun x ↦ by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul, ← hK]
    let g (y : ℝ) := (err y : ℂ) * (𝓕 φ) (a * (y - x))
    calc
      (a : ℂ) * (∫ y, g y) = ∫ u : ℝ, g (u / a + x) := by
        simpa only [abs_of_pos ha, real_smul, integral_add_right_eq_self] using
          (Measure.integral_comp_div (fun y ↦ g (y + x)) a).symm
      _ = _ := by
        congr with u
        have hu : a * (u / a + x - x) = u := by rw [add_sub_cancel_right, mul_div_cancel₀ _ ha.ne']
        change (err (u / a + x) : ℂ) * (𝓕 φ) (a * (u / a + x - x)) = _
        rw [hu, add_comm (u / a) x]

private theorem ratio_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, 1 - ε ≤ ratio x := by
  obtain ⟨φ, K, hcs, hi, hpos, hnonneg, hK⟩ := smoothing_kernel
  let M := ∫ u, K u
  let C := log 4 + 5
  let d := log ((1 - ε / 2) / (1 - ε))
  have hden : 0 < 1 - ε := by linarith
  have hdiv : 1 < (1 - ε / 2) / (1 - ε) := (lt_div_iff₀ hden).2 (by linarith)
  have hd : 0 < d := log_pos hdiv
  have hde : exp d * (1 - ε) = 1 - ε / 2 := by
    rw [show exp d = (1 - ε / 2) / (1 - ε) from exp_log (zero_lt_one.trans hdiv),
      div_mul_cancel₀ _ hden.ne']
  have hC : 0 < C + ε / 2 := by dsimp [C]; linarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  let tail (R : ℝ) := (Icc (-R) R)ᶜ
  have htail : Tendsto (fun R ↦ ∫ u in tail R, K u) atTop (𝓝 0) := by
    have himpty : (⋂ R, tail R) = ∅ := by
      ext u
      simp only [mem_iInter, tail, mem_compl_iff, mem_empty_iff_false]
      exact ⟨fun h ↦ h |u| ⟨neg_abs_le _, le_abs_self _⟩, False.elim⟩
    simpa only [himpty, setIntegral_empty] using tendsto_setIntegral_of_antitone
      (f := K) (s := tail) (fun _ ↦ measurableSet_Icc.compl)
      (fun R S h ↦ compl_subset_compl.mpr (Icc_subset_Icc (neg_le_neg h) h))
      ⟨0, hi.integrableOn⟩
  have hδ : 0 < ε * M / (4 * (C + ε / 2)) := by positivity
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (htail.eventually (gt_mem_nhds hδ))).exists
  let a := 2 * R / d
  have ha : 0 < a := by positivity
  have hda : d / 2 * a = R := by dsimp [a]; field_simp
  have hlim := (rescaled_decay hcs hK ha).comp
    (tendsto_atTop_add_const_right _ (-d / 2) tendsto_id)
  filter_upwards [eventually_gt_atTop d,
    hlim.eventually (lt_mem_nhds (show -(ε * M / 4) < 0 from neg_neg_of_pos (by positivity)))] with t ht htend
  by_contra! hbad
  let z (u : ℝ) := t - d / 2 + u / a
  have hnear {u : ℝ} (hu : u ∈ Icc (-R) R) : err (z u) ≤ -(ε / 2) := by
    have hL : -(d / 2) ≤ u / a := (le_div_iff₀ ha).2 (by rw [neg_mul, hda]; exact hu.1)
    have hU : u / a ≤ d / 2 := (div_le_iff₀ ha).2 (by rw [hda]; exact hu.2)
    have hz0 : 0 < z u := by dsimp [z]; linarith
    have hzt : z u ≤ t := by dsimp [z]; linarith
    have hzd : t - z u ≤ d := by dsimp [z]; linarith
    have hle : ratio (z u) ≤ 1 - ε / 2 := calc
      _ ≤ ψ (exp t) / exp (z u) :=
        div_le_div_of_nonneg_right (Chebyshev.psi_mono (exp_le_exp.mpr hzt)) (exp_nonneg _)
      _ = ratio t * exp (t - z u) := by
        rw [ratio, Real.exp_sub, div_mul_div_cancel₀ (exp_pos t).ne']
      _ ≤ (1 - ε) * exp d := mul_le_mul hbad.le (exp_le_exp.mpr hzd) (exp_nonneg _) hden.le
      _ = _ := (mul_comm _ _).trans hde
    rw [err, indicator_of_mem (show z u ∈ Ioi 0 from hz0)]
    linarith
  have hE : Integrable (fun u ↦ err (z u) * K u) :=
    hi.bdd_mul (err_measurable.comp (by unfold z; fun_prop)).aestronglyMeasurable
      (.of_forall fun u ↦ err_bound (z u))
  have hInt : Integrable (fun u ↦ (err (z u) + ε / 2) * K u) := by
    simp_rw [add_mul]
    change Integrable ((fun u ↦ err (z u) * K u) + fun u ↦ ε / 2 * K u)
    exact hE.add (hi.const_mul _)
  have hI : Integrable ((tail R).indicator (fun u ↦ (C + ε / 2) * K u)) :=
    (integrable_indicator_iff measurableSet_Icc.compl).2 (hi.const_mul _).integrableOn
  have hle := integral_mono hInt hI fun u ↦ by
    by_cases hu : u ∈ Icc (-R) R
    · rw [indicator_of_notMem (show u ∉ tail R from not_not_intro hu)]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hnear hu]) (hnonneg u)
    · rw [indicator_of_mem (show u ∈ tail R from hu)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add_left ((Real.le_norm_self _).trans (err_bound (z u))) _) (hnonneg u)
  rw [integral_indicator (show MeasurableSet (tail R) from measurableSet_Icc.compl),
    integral_const_mul] at hle
  simp_rw [add_mul] at hle
  rw [integral_add hE (hi.const_mul _), integral_const_mul] at hle
  have hsmall' := (lt_div_iff₀ (show 0 < 4 * (C + ε / 2) by positivity)).mp hsmall
  change -(ε * M / 4) < ∫ u, err (t + -d / 2 + u / a) * K u at htend
  have heq : t + -d / 2 = t - d / 2 := by ring
  simp only [heq] at htend
  rw [← add_mul] at hle
  change (∫ u, err (z u) * K u) + ε / 2 * M ≤ (C + ε / 2) * ∫ u in tail R, K u at hle
  nlinarith

private theorem theta_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ θ x := by
  have hs : sqrt =o[atTop] (id : ℝ → ℝ) := by
    rw [isLittleO_iff_tendsto (fun x hx ↦ by simp at hx; simp [hx])]
    simpa only [Function.comp_def, id_eq, sqrt_div_self] using (tendsto_inv_atTop_zero.comp tendsto_sqrt_atTop)
  have hdiff := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hs).bound (half_pos hε)
  filter_upwards [tendsto_log_atTop.eventually (ratio_lower (half_pos hε) (by linarith)),
    hdiff, eventually_gt_atTop (0 : ℝ)] with x h₁ h₂ hx
  have hl : (1 - ε / 2) * x ≤ ψ x := (le_div_iff₀ hx).mp (by simpa [ratio, Real.exp_log hx] using h₁)
  simp only [Pi.sub_apply, id_eq, Real.norm_of_nonneg hx.le] at h₂
  linarith [Real.le_norm_self (ψ x - θ x)]

end
end OMA.PrimeLowerBound

namespace OMA.AdmissiblePrimeAverage

open Filter Finset Asymptotics
open scoped Topology

private theorem nth_le_of_theta {j : ℕ} {y : ℝ} (hy : 1 < y)
    (h : ((j : ℝ) + 1) * Real.log y ≤ Chebyshev.theta y) :
    (Nat.nth Nat.Prime j : ℝ) ≤ y := by
  have hc := (mul_le_mul_iff_of_pos_right (Real.log_pos hy)).1
    (h.trans (Chebyshev.theta_le_pi_mul_log' y))
  have hj : j + 1 ≤ Nat.primeCounting ⌊y⌋₊ := by exact_mod_cast hc
  have hp := Nat.nth_lt_of_lt_count (p := Nat.Prime)
    (show j < Nat.count Nat.Prime (⌊y⌋₊ + 1) from hj)
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ hp)).trans (Nat.floor_le (by linarith))

private theorem sparse_primes (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
    (Nat.primeCounting n : ℝ) ≤ e * (n : ℝ) := by
  have hX : Tendsto ((↑) : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  let C := Real.log 4 + 1
  filter_upwards [hX.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one),
    (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop (C / e)] with n hπ hL
  have h : (Nat.primeCounting n : ℝ) ≤ C * n / Real.log n := by simpa [C] using hπ
  have hC : 0 < C := add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) zero_lt_one
  refine h.trans ((div_le_iff₀ ((div_pos hC he).trans_le hL)).2 ?_)
  nlinarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).1 hL) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem admissible_of_large_primes {S : Finset ℕ} {n : ℕ} (hc : S.card = n)
    (hS : ∀ q ∈ S, n < q ∧ q.Prime) : Erdos1204.IsAdmissible S := by
  intro p hp
  by_cases hpn : p ≤ n
  · refine ⟨0, fun q hq h0 => ?_⟩
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have heq : p = q := (Nat.dvd_prime_two_le (hS q hq).2 hp.two_le).mp hpq
    have hnq := (hS q hq).1
    omega
  · let _ : NeZero p := ⟨hp.ne_zero⟩
    let T : Finset (ZMod p) := S.image Nat.cast
    have ht : T.card ≤ S.card := Finset.card_image_le
    have hu : T.card < (Finset.univ : Finset (ZMod p)).card := by
      rw [Finset.card_univ, ZMod.card]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
    refine ⟨r, fun q hq heq => hr ?_⟩
    exact Finset.mem_image.mpr ⟨q, hq, heq⟩

private theorem sum_indices (m : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (m + (j : ℝ) + 1)) = (n : ℝ) * (m + ((n : ℝ) + 1) / 2) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

end OMA.AdmissiblePrimeAverage

open Filter Finset OMA.AdmissiblePrimeAverage in
theorem OMA.solution : type_of% @Erdos1204.erdos_1204.variants.B_upper := by
  intro ε hε
  let e : ℝ := min (1 / 10) (ε / 10)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he₁ : e ≤ 1 / 10 := min_le_left _ _
  have heε : 10 * e ≤ ε := by linarith [min_le_right (1 / 10 : ℝ) (ε / 10)]
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (OMA.PrimeLowerBound.theta_lower he (by linarith))
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [sparse_primes e he, hlog.eventually_ge_atTop (max 4 Y),
    hlog.eventually (Real.isLittleO_log_id_atTop.bound (half_pos he)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / e)] with n hm hn hlogn hn'
  let L := Real.log (n : ℝ)
  let m := Nat.primeCounting n
  have hL₄ : 4 ≤ L := (le_max_left _ _).trans hn
  have hL : 0 < L := by linarith
  have hn₀ : (0 : ℝ) < n := (div_pos zero_lt_one he).trans_le hn'
  have hTiny : 1 ≤ e * (n : ℝ) := by simpa [mul_comm] using (div_le_iff₀ he).1 hn'
  have hCorr : Real.log 4 + Real.log L ≤ e * L := by
    change ‖Real.log L‖ ≤ e / 2 * ‖L‖ at hlogn
    rw [Real.norm_of_nonneg hL.le] at hlogn
    linarith [Real.le_norm_self (Real.log L), Real.log_le_log (by norm_num) hL₄]
  let p (j : ℕ) := Nat.nth Nat.Prime (m + j)
  let idx : ℕ ↪ ℕ := ⟨p, fun j k h ↦
    Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h)⟩
  let S := (Finset.range n).map idx
  have hcard : S.card = n := by simp [S]
  have hS q (hq : q ∈ S) : n < q ∧ q.Prime := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hq
    have hfirst : n + 1 ≤ Nat.nth Nat.Prime m :=
      Nat.le_nth_count Nat.infinite_setOfPred_prime (n + 1)
    exact ⟨hfirst.trans (Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_add_right m j)),
      Nat.prime_nth_prime _⟩
  have hmin : Erdos1204.minSum n ≤ ∑ q ∈ S, q :=
    Nat.sInf_le ⟨S, hcard, admissible_of_large_primes hcard hS, rfl⟩
  -- Invert the lower bound for theta at a trial point for each prime index.
  have hterm (j : ℕ) (hj : j ∈ Finset.range n) :
      (p j : ℝ) ≤ ((1 + 3 * e) * L) * ((m : ℝ) + j + 1) := by
    let d := (m : ℝ) + j + 1
    let y := (1 + 3 * e) * L * d
    have hd : 1 ≤ d := le_add_of_nonneg_left (by positivity)
    have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
    have hm' : (m : ℝ) ≤ e * (n : ℝ) := hm
    have hd' : d ≤ 2 * n := by
      dsimp [d]
      nlinarith [mul_nonneg (show 0 ≤ 1 - e by linarith) hn₀.le]
    have hy : L ≤ y := calc
      L = 1 * L * 1 := by ring
      _ ≤ y := by dsimp [y]; gcongr; linarith
    have hy' : y ≤ 4 * (n : ℝ) * L := calc
      y ≤ 2 * L * (2 * n) := by dsimp [y]; gcongr; linarith
      _ = _ := by ring
    have hl := Real.log_le_log (hL.trans_le hy) hy'
    rw [Real.log_mul (by positivity) hL.ne', Real.log_mul (by norm_num) hn₀.ne'] at hl
    have hl' : Real.log y ≤ (1 + e) * L := by linarith
    have hfac : 1 + e ≤ (1 - e) * (1 + 3 * e) := by
      nlinarith [mul_nonneg he.le (show 0 ≤ 1 - 3 * e by linarith)]
    have hθ : d * Real.log y ≤ Chebyshev.theta y := calc
      _ ≤ d * ((1 + e) * L) := by gcongr
      _ = (1 + e) * (L * d) := by ring
      _ ≤ ((1 - e) * (1 + 3 * e)) * (L * d) := by gcongr
      _ = (1 - e) * y := by dsimp [y]; ring
      _ ≤ _ := hY y (((le_max_right _ _).trans hn).trans hy)
    apply nth_le_of_theta (by linarith)
    simpa only [Nat.cast_add, d] using hθ
  have hsum : (∑ q ∈ S, (q : ℝ)) ≤ ((1 + 3 * e) * L) *
      ((n : ℝ) * ((m : ℝ) + ((n : ℝ) + 1) / 2)) := by
    simp only [S, Finset.sum_map]
    rw [← sum_indices, Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have havg : (m : ℝ) + ((n : ℝ) + 1) / 2 ≤ (1 / 2 + 2 * e) * (n : ℝ) := by
    change (m : ℝ) ≤ e * (n : ℝ) at hm
    linarith
  have hcoef : (1 + 3 * e) * (1 / 2 + 2 * e) ≤ 1 / 2 + ε := by
    nlinarith [mul_nonneg he.le (show 0 ≤ 1 - e by linarith)]
  apply (div_le_iff₀ hn₀).2
  calc
    (Erdos1204.minSum n : ℝ) ≤ ∑ q ∈ S, (q : ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast hmin
    _ ≤ ((1 + 3 * e) * L) * ((n : ℝ) * ((m : ℝ) + ((n : ℝ) + 1) / 2)) := hsum
    _ ≤ ((1 + 3 * e) * L) * ((n : ℝ) * ((1 / 2 + 2 * e) * n)) := by gcongr
    _ = ((1 + 3 * e) * (1 / 2 + 2 * e)) * ((n : ℝ) ^ 2 * L) := by ring
    _ ≤ (1 / 2 + ε) * ((n : ℝ) ^ 2 * L) := by gcongr
    _ = ((1 / 2 + ε) * (n : ℝ) * Real.log n) * n := by dsimp [L]; ring
