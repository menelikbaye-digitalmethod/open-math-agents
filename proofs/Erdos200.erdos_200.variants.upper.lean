import FormalConjectures.ErdosProblems.«200»

/-!
The progression bound follows from primorial divisibility and a one-sided
Chebyshev asymptotic. Fourier smoothing gives the asymptotic from the regularized
von Mangoldt Dirichlet series.

Credit: @marcusbuffett for the progression argument.
-/
open Asymptotics Filter Topology MeasureTheory Set Finset
open Complex hiding exp log
open scoped BigOperators FourierTransform Chebyshev ArithmeticFunction.vonMangoldt
  Convolution ComplexConjugate SchwartzMap ContDiff

namespace Progression200

private noncomputable def decay (s : ℂ) (x : ℝ) := Complex.exp (-s * x)

private theorem decay_cont (s : ℂ) : Continuous (decay s) := by
  unfold decay
  fun_prop

private theorem norm_decay (s : ℂ) (x : ℝ) : ‖decay s x‖ = Real.exp (-s.re * x) := by
  simp [decay, Complex.norm_exp, Complex.mul_re]

private theorem decay_add (s t : ℂ) (x : ℝ) :
    decay (s + t) x = decay s x * decay t x := by
  rw [decay, neg_add, add_mul, Complex.exp_add]
  rfl

private noncomputable def psiError (x : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun x ↦ ψ (Real.exp x) / Real.exp x - 1) x

private theorem psiError_of_pos {x : ℝ} (hx : 0 < x) :
    psiError x = ψ (Real.exp x) / Real.exp x - 1 :=
  indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx) _

private theorem psiError_of_nonpos {x : ℝ} (hx : x ≤ 0) : psiError x = 0 :=
  indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from not_lt.mpr hx) _

private theorem psiError_measurable : Measurable psiError :=
  ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
    Real.continuous_exp.measurable |>.sub measurable_const).indicator measurableSet_Ioi

private noncomputable def chebC : ℝ := Real.log 4 + 4 + 1

private theorem chebC_pos : 0 < chebC := by
  unfold chebC
  linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

private theorem psiError_bound (x : ℝ) : ‖psiError x‖ ≤ chebC := by
  have hC : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [psiError, indicator_of_mem hx, Real.norm_eq_abs, abs_le]
    have hi := div_nonneg (Chebyshev.psi_nonneg (Real.exp x)) (Real.exp_pos x).le
    have hs := (div_le_iff₀ (Real.exp_pos x)).mpr
      (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le)
    unfold chebC
    constructor <;> linarith
  · rw [psiError, indicator_of_notMem hx, norm_zero]
    unfold chebC
    linarith

private theorem mul_decay_integrable {f : ℝ → ℂ} {C : ℝ} (hf : Measurable f)
    (hb : ∀ x, ‖f x‖ ≤ C) (hz : ∀ x ≤ 0, f x = 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x ↦ f x * decay s x) := by
  have hbInt : Integrable ((Set.Ioi 0).indicator (fun x ↦ C * Real.exp (-s.re * x))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0).const_mul C)
  refine hbInt.mono' (hf.mul (decay_cont s).measurable).aestronglyMeasurable ?_
  filter_upwards [] with x
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hx, norm_mul, norm_decay]
    gcongr
    exact hb x
  · rw [indicator_of_notMem hx, hz x (le_of_not_gt fun h => hx h), zero_mul, norm_zero]

private noncomputable def residue (s : ℂ) :=
  ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (q := 1) 1 s

private theorem residue_eq {s : ℂ} (hs : 1 < s.re) :
    residue s = LSeries (fun n ↦ (Λ n : ℂ)) s - 1 / (s - 1) := by
  unfold residue
  rw [ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, sub_left_inj]
  congr 1
  funext n
  simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 1]

private noncomputable def laplaceBoundary (s : ℂ) := (residue (1 + s) - 1) / (1 + s)

private theorem laplaceBoundary_cont : ContinuousOn laplaceBoundary {s | 0 ≤ s.re} := by
  have hc : Continuous (fun s : ℂ ↦ 1 + s) := by fun_prop
  refine (((ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux
    (q := 1) 1).comp hc.continuousOn ?_).sub continuousOn_const).div hc.continuousOn ?_
  · intro s hs
    change 0 ≤ s.re at hs
    simpa [add_re] using hs
  · intro s hs
    change 0 ≤ s.re at hs
    apply Complex.ne_zero_of_re_pos
    simp only [add_re, one_re]
    linarith

private theorem psi_sum (x : ℝ) : ψ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
  rw [Chebyshev.psi_eq_sum_Icc, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le _),
    Finset.sum_insert (by simp)]
  simp

private theorem psi_bigO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop]
    (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  simp only [Real.rpow_one]
  apply IsBigO.of_bound (Real.log 4 + 4)
  filter_upwards [] with n
  have he := psi_sum (n : ℝ)
  rw [Nat.floor_natCast] at he
  rw [← he]
  simpa only [Real.norm_of_nonneg (Chebyshev.psi_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg n)]
    using Chebyshev.psi_le_const_mul_self (x := n) (Nat.cast_nonneg n)

-- Abel summation and the substitution y = exp x give the Laplace transform.
private theorem psi_laplace {s : ℂ} (hs : 0 < s.re) :
    (∫ x, (psiError x : ℂ) * decay s x) = laplaceBoundary s := by
  have hσ : 1 < (1 + s).re := by simpa [add_re] using hs
  have hne : 1 + s ≠ 0 := Complex.ne_zero_of_re_pos (zero_lt_one.trans hσ)
  have hsne : s ≠ 0 := Complex.ne_zero_of_re_pos hs
  have hsint : IntegrableOn (decay s) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hs) 0
  have hψint : IntegrableOn
      (fun x ↦ ((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x) (Ioi 0) := by
    refine (hsint.norm.const_mul (Real.log 4 + 4)).mono'
      ((Chebyshev.psi_mono.measurable.comp Real.continuous_exp.measurable).div
        Real.continuous_exp.measurable |>.complex_ofReal |>.mul (by unfold decay; fun_prop)
        |>.aestronglyMeasurable) ?_
    filter_upwards [] with x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    exact (div_le_iff₀ (Real.exp_pos x)).mpr
      (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le)
  have htransform :
      (∫ x in Ioi (0 : ℝ), ((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) * decay s x) =
        ∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero x)),
      ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp, decay]
    rw [show (x : ℂ) * -(1 + s + 1) = -s * x + -(x : ℂ) + -(x : ℂ) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  have hL : LSeries (fun n ↦ (Λ n : ℂ)) (1 + s) = (1 + s) *
      ∫ y in Ioi (1 : ℝ), (ψ y : ℂ) * (y : ℂ) ^ (-(1 + s + 1)) := by
    simpa only [← Complex.ofReal_sum, ← psi_sum] using
      LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) (r := 1) zero_le_one hσ psi_bigO
        (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hbase : (∫ x in Ioi (0 : ℝ), decay s x) = 1 / s := by
    unfold decay
    rw [integral_exp_mul_complex_Ioi (by simpa using neg_lt_zero.mpr hs)]
    simp
  calc
    _ = ∫ x in Ioi (0 : ℝ), (((ψ (Real.exp x) / Real.exp x : ℝ) : ℂ) - 1) * decay s x := by
      rw [← integral_indicator measurableSet_Ioi]
      congr with x
      simp only [psiError]
      by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
    _ = LSeries (fun n ↦ (Λ n : ℂ)) (1 + s) / (1 + s) - 1 / s := by
      simp_rw [sub_mul, one_mul]
      rw [integral_sub hψint hsint, hbase, htransform, hL, mul_div_cancel_left₀ _ hne]
    _ = _ := by
      rw [laplaceBoundary, residue_eq hσ]
      field_simp [hsne, hne]
      ring

private noncomputable def freq (r : ℝ) : ℂ := (↑(2 * Real.pi * r) : ℂ) * I

private theorem freq_add (a b : ℝ) : freq (a + b) = freq a + freq b := by
  unfold freq
  push_cast
  ring

private theorem freq_re (r : ℝ) : (freq r).re = 0 := by
  simp [freq, Complex.mul_re]

private theorem fourier_real (f : ℝ → ℂ) (r : ℝ) :
    𝓕 f r = ∫ x, decay (freq r) x * f x := by
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, smul_eq_mul, decay, freq]
  congr with x
  congr 2
  push_cast
  ring

private theorem freq_cont : Continuous freq := by
  unfold freq
  fun_prop

private theorem phase_bound (r x : ℝ) : ‖decay (freq r) x‖ = 1 := by
  simp [norm_decay, freq_re]

private theorem fourier_modulate (g : ℝ → ℂ) (x t : ℝ) :
    𝓕 (fun r ↦ decay (freq (-x)) r * g r) t = 𝓕 g (t - x) := by
  rw [fourier_real, fourier_real]
  congr with r
  rw [sub_eq_add_neg t x, freq_add, decay_add, mul_assoc]

private theorem damp_fourier (σ r : ℝ) (hσ : 0 < σ) :
    𝓕 (fun x ↦ (psiError x : ℂ) * decay σ x) r = laplaceBoundary ((σ : ℂ) + freq r) := by
  rw [fourier_real, ← psi_laplace (s := (σ : ℂ) + freq r) (by simpa [add_re, freq_re] using hσ)]
  simp_rw [decay_add]
  congr with x
  ring

-- On compact frequency bands the Fourier transform of the damped error
-- converges to the boundary value of its Laplace transform.
private theorem smoothed_decay (g : ℝ → ℂ) (hg : Integrable g)
    (hgc : HasCompactSupport g) (hfg : Integrable (𝓕 g)) :
    Tendsto (fun x ↦ ∫ y, (psiError y : ℂ) * 𝓕 g (y - x)) atTop (𝓝 0) := by
  let boundary : ℝ → ℂ := fun r ↦ laplaceBoundary (freq r) * g r
  have eq (x : ℝ) : (∫ y, (psiError y : ℂ) * 𝓕 g (y - x)) = 𝓕 boundary (-x) := by
    let modg : ℝ → ℂ := fun r ↦ decay (freq (-x)) r * g r
    have hmodg : Integrable modg := hg.bdd_mul (by unfold decay; fun_prop)
      (Eventually.of_forall fun r ↦ (phase_bound (-x) r).le)
    have hpos : ∀ᶠ σ : ℝ in 𝓝[>] 0, 0 < σ := self_mem_nhdsWithin
    have hsmall : ∀ᶠ σ : ℝ in 𝓝[>] 0, σ < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    have hfreq (r : ℝ) (σ : ℝ) : (((σ : ℂ) + freq r)).re = σ := by
      simp [add_re, freq_re]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) + freq p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).add (freq_cont.comp continuous_snd)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod hgc.isCompact :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ tsupport g)).exists_bound_of_continuousOn
      (laplaceBoundary_cont.comp hcont.continuousOn fun p hp ↦ by simpa [hfreq] using hp.1.1)
    have time :
        Tendsto (fun σ : ℝ ↦ ∫ y, ((psiError y : ℂ) * decay σ y) * 𝓕 g (y - x))
          (𝓝[>] 0) (𝓝 (∫ y, (psiError y : ℂ) * 𝓕 g (y - x))) := by
      have htrans : Integrable (fun y ↦ 𝓕 g (y - x)) := by
        simpa only [sub_eq_add_neg] using hfg.comp_add_right (-x)
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y ↦ chebC * ‖𝓕 g (y - x)‖) (Eventually.of_forall fun σ ↦ ?_)
        (hpos.mono fun σ hσ ↦ Eventually.of_forall fun y ↦ ?_)
        (htrans.norm.const_mul chebC) (Eventually.of_forall fun y ↦ ?_)
      · exact (psiError_measurable.complex_ofReal.mul (decay_cont σ).measurable
          |>.aestronglyMeasurable).mul htrans.aestronglyMeasurable
      · by_cases hy : 0 < y
        · rw [norm_mul, norm_mul, norm_decay, Complex.norm_real, ofReal_re]
          have hb : Real.exp (-σ * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          gcongr
          exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (psiError_bound y)
        · rw [psiError_of_nonpos (le_of_not_gt hy), Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
          exact mul_nonneg chebC_pos.le (norm_nonneg _)
      · have hc : Continuous (fun σ : ℝ ↦ ((psiError y : ℂ) * decay σ y) * 𝓕 g (y - x)) := by
          unfold decay
          fun_prop
        simpa [decay] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have spectral :
        Tendsto (fun σ : ℝ ↦ ∫ r, laplaceBoundary ((σ : ℂ) + freq r) * modg r)
          (𝓝[>] 0) (𝓝 (𝓕 boundary (-x))) := by
      rw [fourier_real]
      simp_rw [show ∀ r, decay (freq (-x)) r * boundary r =
        laplaceBoundary (freq r) * modg r by intro r; simp only [boundary, modg]; ring]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun r ↦ C * ‖modg r‖) (hpos.mono fun σ hσ ↦ ?_)
        ((hpos.and hsmall).mono fun σ hσ ↦ Eventually.of_forall fun r ↦ ?_)
        (hmodg.norm.const_mul C) (Eventually.of_forall fun r ↦ ?_)
      · have hc : Continuous (fun r : ℝ ↦ laplaceBoundary ((σ : ℂ) + freq r)) := by
          apply laplaceBoundary_cont.comp_continuous (continuous_const.add freq_cont)
          intro r
          change 0 ≤ ((σ : ℂ) + freq r).re
          rw [hfreq]
          exact hσ.le
        exact hc.aestronglyMeasurable.mul hmodg.aestronglyMeasurable
      · by_cases hr : g r = 0
        · simp [modg, hr]
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (hC (σ, r) ⟨⟨hσ.1.le, hσ.2.le⟩, subset_closure hr⟩) (norm_nonneg _)
      · have hr : Tendsto (fun σ : ℝ ↦ (σ : ℂ) + freq r) (𝓝[>] 0)
            (𝓝[{s : ℂ | 0 ≤ s.re}] (freq r)) := by
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨?_, hpos.mono (by intro σ hσ; change 0 ≤ ((σ : ℂ) + freq r).re; simpa [hfreq] using hσ.le)⟩
          have hc : Continuous (fun σ : ℝ ↦ (σ : ℂ) + freq r) := Complex.continuous_ofReal.add continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hc := laplaceBoundary_cont (freq r) (by simp [freq_re])
        exact (hc.tendsto.comp hr).mul_const _
    refine tendsto_nhds_unique (time.congr' ?_) spectral
    filter_upwards [hpos] with σ hσ
    have hd : Integrable (fun y ↦ (psiError y : ℂ) * decay σ y) :=
      mul_decay_integrable psiError_measurable.complex_ofReal
        (by simpa using psiError_bound)
        (fun y hy ↦ by simp [psiError_of_nonpos hy]) (by simpa)
    have flip := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hd hmodg
    rw [flip_innerₗ] at flip
    change (∫ r, 𝓕 (fun y ↦ (psiError y : ℂ) * decay σ y) r * modg r) =
      ∫ y, ((psiError y : ℂ) * decay σ y) * 𝓕 modg y at flip
    simp_rw [damp_fourier _ _ hσ, show ∀ y, 𝓕 modg y = 𝓕 g (y - x) from fourier_modulate g x] at flip
    exact flip.symm
  simp_rw [eq]
  exact (Real.zero_at_infty_fourier boundary).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

private theorem fourier_reflect_conj (g : ℝ → ℂ) (r : ℝ) :
    𝓕 (fun x ↦ conj (g (-x))) r = conj (𝓕 g r) := by
  rw [fourier_real, fourier_real, ← integral_conj,
    ← integral_neg_eq_self (fun x ↦ decay (freq r) x * conj (g (-x)))]
  congr with x
  rw [neg_neg, map_mul]
  congr 1
  simp [decay, freq, ← Complex.exp_conj, map_ofNat]

-- A compactly supported autocorrelation gives a nonnegative Fourier kernel.
private theorem positive_kernel :
    ∃ (g : ℝ → ℂ) (K : ℝ → ℝ), Integrable g ∧ HasCompactSupport g ∧
      Integrable K ∧ (∀ y, 0 ≤ K y) ∧ 0 < (∫ y, K y) ∧ ∀ y, 𝓕 g y = (K y : ℂ) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b : ℝ → ℂ := fun x ↦ (bump x : ℝ)
  let b' : ℝ → ℂ := fun x ↦ conj (b (-x))
  have hbc : HasCompactSupport b := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hbc' : HasCompactSupport b' :=
    (hbc.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero _)
  have hbd : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp bump.contDiff
  have hb : Integrable b := hbd.continuous.integrable_of_hasCompactSupport hbc
  have hb' : Integrable b' :=
    (Complex.continuous_conj.comp (hbd.continuous.comp continuous_neg)).integrable_of_hasCompactSupport hbc'
  let G : 𝓢(ℝ, ℂ) := 𝓕 (hbc.toSchwartzMap hbd)
  have hG : (G : ℝ → ℂ) = 𝓕 b := SchwartzMap.fourier_coe _
  let K : ℝ → ℝ := fun y ↦ ‖G y‖ ^ 2
  have hKn (y : ℝ) : 0 ≤ K y := sq_nonneg _
  have hKi : Integrable K := by
    refine (G.integrable.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 G)).mono'
      (G.continuous.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hKn y), show K y = ‖G y‖ * ‖G y‖ by simp [K, pow_two]]
    exact mul_le_mul_of_nonneg_right (G.norm_le_seminorm ℂ y) (norm_nonneg _)
  have hK0 : K 0 ≠ 0 := by
    have hb0 : (bump (0 : ℝ) : ℝ) = 1 := bump.one_of_mem_closedBall (by simp [bump])
    have hi : 0 < ∫ y : ℝ, (bump y : ℝ) :=
      bump.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero bump.hasCompactSupport
        (fun _ ↦ bump.nonneg) (by rw [hb0]; norm_num)
    have he : G 0 = Complex.ofReal (∫ y : ℝ, (bump y : ℝ)) := by
      rw [hG, fourier_real]
      simp [freq, decay, b, integral_complex_ofReal]
    change ‖G 0‖ ^ 2 ≠ 0
    rw [he, Complex.norm_real, Real.norm_of_nonneg hi.le]
    exact pow_ne_zero _ hi.ne'
  let g := b ⋆[ContinuousLinearMap.mul ℂ ℂ] b'
  refine ⟨g, K, hb.integrable_convolution _ hb', hbc.convolution _ hbc', hKi, hKn,
    integral_pos_of_integrable_nonneg_nonzero (G.continuous.norm.pow 2) hKi hKn hK0, fun y ↦ ?_⟩
  rw [Real.fourier_mul_convolution_eq hb hb', fourier_reflect_conj, Complex.mul_conj, ← Complex.sq_norm]
  exact congrArg (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (congrFun hG y).symm

private theorem fourier_scale (g : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    𝓕 (fun r ↦ g (r / a)) t = (a : ℂ) * 𝓕 g (a * t) := by
  rw [fourier_real, fourier_real]
  calc
    _ = ∫ r, decay (freq (a * t)) (r / a) * g (r / a) := by
      congr with r
      congr 1
      unfold decay freq
      congr 1
      push_cast
      field_simp [ha.ne']
    _ = _ := by
      rw [Measure.integral_comp_div (fun r ↦ decay (freq (a * t)) r * g r),
        abs_of_pos ha, Complex.real_smul]

private theorem scaled_average {g : ℝ → ℂ} {K : ℝ → ℝ}
    (hg : Integrable g) (hgc : HasCompactSupport g) (hKi : Integrable K)
    (hK : ∀ y, 𝓕 g y = (K y : ℂ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ ∫ y, psiError (x + y / a) * K y) atTop (𝓝 0) := by
  let g' : ℝ → ℂ := fun r ↦ g (r / a)
  have hg' : Integrable g' := hg.comp_div ha.ne'
  have hgc' : HasCompactSupport g' := by
    let e : ℝ ≃ₜ ℝ := Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
    rw [show g' = g ∘ e by
      funext r
      change g (r / a) = g (a⁻¹ * r)
      rw [div_eq_inv_mul]]
    exact hgc.comp_homeomorph e
  have he (y : ℝ) : 𝓕 g' y = (a : ℂ) * (K (a * y) : ℂ) := by
    rw [fourier_scale g ha, hK]
  have hfg' : Integrable (𝓕 g') := by
    rw [funext he]
    exact ((hKi.comp_mul_left' ha.ne').ofReal (𝕜 := ℂ)).const_mul _
  have ht := smoothed_decay g' hg' hgc' hfg'
  have heq (x : ℝ) : (∫ y, (psiError y : ℂ) * 𝓕 g' (y - x)) =
      Complex.ofReal (∫ y, psiError (x + y / a) * K y) := by
    simp_rw [he, ← Complex.ofReal_mul, integral_complex_ofReal]
    congr 1
    let F : ℝ → ℝ := fun y ↦ psiError (x + y / a) * K y
    calc
      (∫ y, psiError y * (a * K (a * (y - x)))) =
          ∫ y, a * F (a * (y - x)) := by
        congr with y
        have hh : x + a * (y - x) / a = y := by field_simp; ring
        simp only [F, hh]
        ring
      _ = ∫ y, a * F (a * y) := integral_sub_right_eq_self (fun y ↦ a * F (a * y)) x
      _ = ∫ y, F y := by
        rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
          abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  simp_rw [heq] at ht
  exact tendsto_ofReal_iff.mp (by simpa only [Complex.ofReal_zero] using ht)

private theorem kernel_tail {K : ℝ → ℝ} (hK : Integrable K) :
    Tendsto (fun R : ℝ ↦ ∫ y in (Icc (-R) R)ᶜ, K y) atTop (𝓝 0) := by
  have hunion : (⋃ R : ℝ, Icc (-R) R) = univ := by
    ext y
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨|y|, neg_abs_le _, le_abs_self _⟩
  have hm : Monotone (fun R : ℝ ↦ Icc (-R) R) :=
    fun _ _ h ↦ Icc_subset_Icc (neg_le_neg h) h
  have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Icc) hm hK.integrableOn
  rw [hunion, setIntegral_univ] at ht
  have he (R : ℝ) : (∫ y in (Icc (-R) R)ᶜ, K y) = (∫ y, K y) - ∫ y in Icc (-R) R, K y :=
    eq_sub_of_add_eq' (integral_add_compl measurableSet_Icc hK)
  simp_rw [he]
  simpa using ht.const_sub (∫ y, K y)

private theorem psiError_left {t z ε d : ℝ} (hz : 0 < z) (hzt : z ≤ t) (hd : t - z ≤ d)
    (hε : 0 < ε) (hde : Real.exp d = 1 + ε / 2) (ht : psiError t < -ε) :
    psiError z ≤ -(ε / 2) := by
  rw [psiError_of_pos (hz.trans_le hzt)] at ht
  rw [psiError_of_pos hz]
  have hR : ψ (Real.exp t) / Real.exp t ≤ 1 - ε := by linarith
  have hx : Real.exp (t - z) ≤ 1 + ε / 2 := hde ▸ Real.exp_le_exp.mpr hd
  calc
    ψ (Real.exp z) / Real.exp z - 1 ≤
        (ψ (Real.exp t) / Real.exp t) * Real.exp (t - z) - 1 := by
      rw [Real.exp_sub, div_mul_div_cancel₀ (Real.exp_ne_zero t)]
      exact sub_le_sub_right
        (div_le_div_of_nonneg_right (Chebyshev.psi_mono (Real.exp_le_exp.mpr hzt)) (Real.exp_pos _).le) _
    _ ≤ (1 - ε) * (1 + ε / 2) - 1 :=
      sub_le_sub_right
        ((mul_le_mul_of_nonneg_left hx (div_nonneg (Chebyshev.psi_nonneg _) (Real.exp_pos _).le)).trans
          (mul_le_mul_of_nonneg_right hR (by positivity))) _
    _ ≤ -(ε / 2) := by nlinarith [sq_nonneg ε]

-- A downward excursion of the error would make a short average negative:
-- monotonicity of ψ forces the excursion to persist to its left.
private theorem psiError_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, -ε ≤ psiError t := by
  obtain ⟨g, K, hg, hgc, hKi, hKn, hM, hK⟩ := positive_kernel
  let M := ∫ y, K y
  have hC := chebC_pos
  let τ := (ε * M / 4) / (chebC + ε / 2)
  have hτ : 0 < τ := by
    have hM' : 0 < M := hM
    unfold τ
    positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((kernel_tail hKi).eventually_lt_const hτ)
  let R' := max R 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have htail := hR R' (le_max_left _ _)
  let d := Real.log (1 + ε / 2)
  have hd : 0 < d := Real.log_pos (by linarith)
  have hde : Real.exp d = 1 + ε / 2 := Real.exp_log (by linarith)
  let a := 2 * (R' + 1) / d
  have ha : 0 < a := by unfold a; positivity
  have had : d / 2 * a = R' + 1 := by unfold a; field_simp [hd.ne']
  have ht := (scaled_average hg hgc hKi hK ha).comp
    (tendsto_atTop_add_const_right atTop (-d / 2) tendsto_id)
  have hav : ∀ᶠ t : ℝ in atTop, -(ε * M / 4) <
      ∫ y, psiError (t - d / 2 + y / a) * K y := by
    have hm : -(ε * M / 4) < 0 := neg_neg_of_pos (by positivity)
    simpa only [Function.comp_apply, id_eq, sub_eq_add_neg, neg_div] using ht.eventually_const_lt hm
  filter_upwards [eventually_gt_atTop d, hav] with t ht' hmean
  by_contra! hbad
  have hleft (y : ℝ) (hy : y ∈ Icc (-R') R') :
      psiError (t - d / 2 + y / a) ≤ -(ε / 2) := by
    have hl : -(d / 2) ≤ y / a := (le_div_iff₀ ha).mpr (by rw [neg_mul, had]; linarith [hy.1])
    have hu : y / a ≤ d / 2 := (div_le_iff₀ ha).mpr (by rw [had]; linarith [hy.2])
    exact psiError_left (by linarith) (by linarith) (by linarith) hε hde hbad
  let S := Icc (-R') R'
  have htailInt : Integrable (Sᶜ.indicator K) := hKi.indicator measurableSet_Icc.compl
  have hshift : Measurable (fun y ↦ psiError (t - d / 2 + y / a)) :=
    psiError_measurable.comp (by fun_prop)
  have hcmp := integral_mono
    (hKi.bdd_mul hshift.aestronglyMeasurable (Eventually.of_forall fun _ ↦ psiError_bound _))
    ((hKi.const_mul (-(ε / 2))).add (htailInt.const_mul (chebC + ε / 2)))
    (fun y ↦ show psiError (t - d / 2 + y / a) * K y ≤
      -(ε / 2) * K y + (chebC + ε / 2) * (Sᶜ.indicator K) y from by
        by_cases hy : y ∈ S
        · rw [indicator_of_notMem (show y ∉ Sᶜ from by simpa using hy), mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_right (hleft y hy) (hKn _)
        · rw [indicator_of_mem (show y ∈ Sᶜ from hy), ← add_mul,
            show -(ε / 2) + (chebC + ε / 2) = chebC by ring]
          exact mul_le_mul_of_nonneg_right
            ((Real.le_norm_self _).trans (psiError_bound _)) (hKn _))
  rw [integral_add' (hKi.const_mul _) (htailInt.const_mul _),
    integral_const_mul, integral_const_mul, integral_indicator measurableSet_Icc.compl] at hcmp
  have hsmall : (∫ y in Sᶜ, K y) * (chebC + ε / 2) < ε * M / 4 :=
    (lt_div_iff₀ (show 0 < chebC + ε / 2 by positivity)).mp htail
  change _ ≤ -(ε / 2) * M + _ at hcmp
  nlinarith only [hcmp, hmean, hsmall]

private theorem psi_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ ψ x := by
  filter_upwards [Real.tendsto_log_atTop.eventually (psiError_eventually_ge ε hε),
    eventually_gt_atTop (1 : ℝ)] with x h hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  change -ε ≤ psiError (Real.log x) at h
  rw [psiError_of_pos (Real.log_pos hx), Real.exp_log hx0] at h
  exact (le_div_iff₀ hx0).mp (by linarith)

private theorem theta_eventually_ge (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, (1 - ε) * x ≤ θ x := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have ht : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
    apply (tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 2 by norm_num)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hx.ne', show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  have hsub : ∀ᶠ x : ℝ in atTop, ψ x - θ x ≤ ε / 2 * x := by
    have ht' : Tendsto (fun x : ℝ ↦ C * (Real.sqrt x / x)) atTop (𝓝 0) :=
      by simpa using ht.const_mul C
    filter_upwards [ht'.eventually_lt_const (half_pos hε), eventually_gt_atTop (0 : ℝ)] with x hl hx
    apply (hC x).trans
    have : C * Real.sqrt x / x < ε / 2 := by simpa only [mul_div_assoc] using hl
    exact ((div_lt_iff₀ hx).mp this).le
  filter_upwards [psi_eventually_ge (ε / 2) (half_pos hε), hsub] with x hp hdiff
  linarith

open Real

noncomputable abbrev L := Erdos200.longestPrimeArithmeticProgressions
private theorem attained {n} (hn : 0 < L n) : ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength (L n) ∧ ∀ m ∈ s, m.Prime := by
  let S := {k : ℕ | ∃ s ⊆ Set.Icc 1 n, s.IsAPOfLength k ∧ ∀ m ∈ s, m.Prime}
  have ne : S.Nonempty := ⟨0, ∅, Set.empty_subset _, by simp, by simp⟩
  have hb : BddAbove S := by
    by_contra h
    change 0 < sSup S at hn
    rw [Nat.sSup_of_not_bddAbove h] at hn
    omega
  exact Nat.sSup_mem ne hb

private theorem start {s : Set ℕ} {k : ℕ} (hk : 0 < k) (hap : s.IsAPOfLength k) :
    ∃ a d : ℕ, a ∈ s ∧ (∀ i < k, a+i*d ∈ s) ∧ (2 ≤ k → 0 < d) := by
  obtain ⟨a,d,hc,he⟩ := hap
  have hmem (i : ℕ) (hi : i < k) : a+i*d ∈ s := by
    rw [he]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  refine ⟨a,d,by simpa using hmem 0 hk,hmem,?_⟩
  intro h2
  by_contra! hd
  have hd' := Nat.eq_zero_of_le_zero hd
  have single : s = {a} := by
    ext x
    constructor
    · rw [he]; rintro ⟨j,_,rfl⟩; simp [hd']
    · intro h; have := Set.mem_singleton_iff.mp h; subst x; simpa using hmem 0 hk
  change s.encard = k at hc
  rw [single, Set.encard_singleton] at hc
  have : (1:ℕ) = k := by exact_mod_cast hc
  omega

private theorem theta_bound (n : ℕ) (hbig : 2 ≤ L n) :
    Chebyshev.theta ((L n - 1 : ℕ) : ℝ) ≤ log n := by
  let k := L n
  obtain ⟨s,hs,hap,hprime⟩ := attained (by omega : 0 < L n)
  obtain ⟨a,d,ha,hm,hd⟩ := start (by omega : 0 < L n) hap
  have hd0 := hd hbig
  have hpa := hprime a ha
  have hka : k ≤ a := by
    by_contra! h
    have hcomp := hprime _ (hm a h)
    have hdiv : a ∣ a+a*d := dvd_add dvd_rfl (dvd_mul_right ..)
    have ee := (Nat.dvd_prime hcomp).mp hdiv
    rcases ee with h1 | h1
    · exact hpa.ne_one h1
    · nlinarith [Nat.mul_pos hpa.pos hd0]
  have div_step {p} (hp : p.Prime) (hlt : p < k) : p ∣ d := by
    by_contra h
    let _ : Fact p.Prime := ⟨hp⟩
    have hd' : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff ..).mp h
    let z : ZMod p := -(a : ZMod p) / d
    have ht : z.val < k := z.val_lt.trans hlt
    have hh : p ∣ a+z.val*d := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      dsimp [z]; rw [div_mul_cancel₀ _ hd',add_neg_cancel]
    have hP := hprime _ (hm z.val ht)
    rcases (Nat.dvd_prime hP).mp hh with h1 | h1
    · exact hp.ne_one h1
    · omega
  have hpdiv : primorial (k-1) ∣ d := by
    unfold primorial
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hne)
    · intro p hp
      obtain ⟨hl,pp⟩ := mem_filter.mp hp
      exact div_step pp (by have := mem_range.mp hl; omega)
  have hdle := (hs (hm 1 (by omega))).2
  have H : primorial (k-1) ≤ n := (Nat.le_of_dvd hd0 hpdiv).trans (by simpa using (show d ≤ a+1*d by omega) |>.trans hdle)
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
  exact Real.log_le_log (by exact_mod_cast primorial_pos (k-1)) (by exact_mod_cast H)

private theorem finish :
    type_of% @Erdos200.erdos_200.variants.upper := by
  let o := fun n : ℕ => max 0 ((L n : ℝ)/log n-1)
  have bounds (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (L n : ℝ) ≤ (1+ε)*log n := by
    let δ := ε/(2*(1+ε))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨X,hX⟩ := eventually_atTop.mp (theta_eventually_ge δ hδ)
    let Y := max (max X (2/ε)) 1
    have logtop : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [logtop.eventually_ge_atTop (Y+2)] with n hn
    have hY : 1 ≤ Y := le_max_right ..
    have hlpos : 0 ≤ log n := by linarith
    by_cases hlarge : Y+1 ≤ (L n : ℝ)
    · have hL : 2 ≤ L n := by exact_mod_cast (show (2:ℝ) ≤ L n by linarith)
      let u := ((L n - 1 : ℕ) : ℝ)
      have hu : u = (L n:ℝ)-1 := by dsimp [u]; rw [Nat.cast_sub (by omega)]; simp
      have huX : X ≤ u := by linarith [show X ≤ Y from (le_max_left ..).trans (le_max_left ..)]
      have huε : 2/ε ≤ u := by linarith [show 2/ε ≤ Y from (le_max_right ..).trans (le_max_left ..)]
      have ht := hX u huX
      have hl := theta_bound n hL
      change Chebyshev.theta u ≤ log n at hl
      have hδeq : δ*(1+ε) = ε/2 := by dsimp [δ]; field_simp
      have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ 1+ε by linarith)
      have hh := (div_le_iff₀ hε).mp huε
      nlinarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 1+ε by linarith), congrArg (· * u) hδeq]
    · nlinarith [mul_nonneg hε.le hlpos]
  refine ⟨o,?_,?_⟩
  · apply IsLittleO.of_bound
    intro ε hε
    filter_upwards [bounds ε hε,eventually_ge_atTop 2] with n hn h2
    have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    have he : (L n:ℝ)/log n ≤ 1+ε := (div_le_iff₀ hlog).mpr hn
    simpa [o, Real.norm_eq_abs, abs_of_nonneg (le_max_left (0:ℝ) _)] using
      (max_le hε.le (show (L n:ℝ)/log n-1 ≤ ε by linarith))
  · intro n
    by_cases hn : 2 ≤ n
    · have hlog : 0 < log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hh := le_max_right 0 ((L n:ℝ)/log n-1)
      apply (div_le_iff₀ hlog).mp
      dsimp [o]
      linarith
    · have hz : L n = 0 := by
        by_contra! h
        obtain ⟨s,hs,ha,hp⟩ := attained (Nat.pos_of_ne_zero h)
        obtain ⟨a,d,hmem,_⟩ := start (Nat.pos_of_ne_zero h) ha
        have := (hp a hmem).two_le
        have := (hs hmem).2
        omega
      interval_cases n <;> simp [L] at hz ⊢ <;> exact hz
end Progression200

theorem OMA.solution : type_of% @Erdos200.erdos_200.variants.upper :=
  Progression200.finish
