import FormalConjectures.ErdosProblems.«1204»

/-!
The lower Chebyshev asymptotic follows by Fourier averaging a bounded
function whose Laplace transform has continuous boundary values.
The primes in a suitable interval then furnish an admissible set.
The admissibility argument follows the previous proof shared with B_upper.
The previous Chebyshev proof was ported by @ldy985 from PrimeNumberTheoremAnd
by Alex Kontorovich, Terence Tao, and contributors (Apache 2.0, revision 55270df807).
-/

open Filter Set MeasureTheory Complex Asymptotics Chebyshev
open ArithmeticFunction (vonMangoldt_nonneg)
open ArithmeticFunction.vonMangoldt
open scoped Topology FourierTransform Convolution ContDiff Chebyshev
  ArithmeticFunction.vonMangoldt ComplexConjugate

namespace OMA.PrimeEndpoint

private noncomputable def phase (t u : ℝ) : ℂ :=
  exp ((↑(-2 * Real.pi * t * u) : ℂ) * I)

private theorem norm_phase (t u : ℝ) : ‖phase t u‖ = 1 := by
  simp [phase, norm_exp, mul_re]

private theorem fourier_eq (f : ℝ → ℂ) (u : ℝ) :
    𝓕 f u = ∫ t, phase t u * f t := by
  simp [Real.fourier_real_eq_integral_exp_smul, phase, smul_eq_mul]

private theorem fourier_pair {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ u, 𝓕 f u * g u) = ∫ t, f t * 𝓕 g t := by
  simpa only [flip_innerₗ, smul_eq_mul] using!
    VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf hg

private noncomputable def damp (f : ℝ → ℂ) (s t : ℝ) : ℂ :=
  (Real.exp (-s * max t 0) : ℂ) * f t

private theorem damp_integrable {f : ℝ → ℂ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ M) (hz : ∀ t ≤ 0, f t = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (damp f s) := by
  have hi : IntegrableOn (damp f s) (Ioi 0) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0).mul_const M).mono' ?_ ?_
    · exact ((by unfold damp; fun_prop : Measurable (damp f s))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp only [damp, max_eq_left (mem_Ioi.mp ht).le, norm_mul, norm_real, Real.norm_of_nonneg
        (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le
  rw [← integrable_indicator_iff measurableSet_Ioi] at hi
  refine hi.congr (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp [ht]
  · simp [damp, ht, hz t (not_lt.mp ht)]

/-- Abel damping identifies the averages against a Fourier test function with
the Fourier transform of the boundary value. -/
private theorem boundary_average {f : ℝ → ℂ} (hf : Measurable f) {M : ℝ}
    (hb : ∀ t, ‖f t‖ ≤ M) (hz : ∀ t ≤ 0, f t = 0)
    {G : ℝ × ℝ → ℂ} (hc : ContinuousOn G (Ici 0 ×ˢ univ))
    (hG : ∀ s > 0, ∀ u, 𝓕 (damp f s) u = G (s, u))
    {w : ℝ → ℂ} (hw : Continuous w) (hws : HasCompactSupport w) (hk : Integrable (𝓕 w)) :
    Tendsto (fun T : ℝ ↦ ∫ t, f t * 𝓕 w (t - T)) atTop (𝓝 0) := by
  have hkw : Continuous (𝓕 w) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (hw.integrable_of_hasCompactSupport hws)
  have eq (T : ℝ) :
      (∫ t, f t * 𝓕 w (t - T)) = 𝓕 (fun u ↦ G (0, u) * w u) (-T) := by
    let v (u : ℝ) := phase u (-T) * w u
    have hv : Continuous v := by unfold v phase; fun_prop
    have hvs : HasCompactSupport v := hws.mul_left
    have hshift (t : ℝ) : 𝓕 v t = 𝓕 w (t - T) := by
      simp only [fourier_eq, v, phase, ← mul_assoc, ← exp_add]
      congr with u
      push_cast
      ring_nf
    have hleft : Tendsto (fun s : ℝ ↦ ∫ t, damp f s t * 𝓕 w (t - T)) (𝓝[>] 0)
        (𝓝 (∫ t, f t * 𝓕 w (t - T))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ M * ‖𝓕 w (t - T)‖) ?_ ?_ ((hk.comp_sub_right T).norm.const_mul M) ?_
      · filter_upwards with s
        exact Measurable.aestronglyMeasurable (by unfold damp; fun_prop)
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
        filter_upwards with t
        simp only [damp, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have he := Real.exp_le_one_iff.mpr (show -s * max t 0 ≤ 0 by
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mem_Ioi.mp hs).le)
            (le_max_right _ _))
        gcongr
        simpa using mul_le_mul he (hb t) (norm_nonneg _) zero_le_one
      · filter_upwards with t
        have H : Continuous (fun s : ℝ ↦ damp f s t * 𝓕 w (t - T)) := by
          unfold damp
          fun_prop
        simpa [damp] using (H.tendsto 0).mono_left
          (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hright : ContinuousOn (fun s : ℝ ↦ ∫ u, G (s, u) * v u) (Ici 0) := by
      refine continuousOn_integral_of_compact_support (f := fun s u ↦ G (s, u) * v u) hvs
        (hc.mul (hv.comp continuous_snd).continuousOn) ?_
      exact fun s u _ hu ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hu)
    rw [fourier_eq]
    have E : (∫ u, phase u (-T) * (G (0, u) * w u)) = ∫ u, G (0, u) * v u := by
      congr with u
      unfold v
      ring
    rw [E]
    refine tendsto_nhds_unique_of_eventuallyEq hleft
      ((hright 0 (le_refl 0 : 0 ≤ (0 : ℝ))).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with s hs
    change 0 < s at hs
    have H := fourier_pair (damp_integrable hf hb hz hs) (hv.integrable_of_hasCompactSupport hvs)
    simp_rw [hshift] at H
    rw [← H]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ congrArg (· * v u) (hG s hs u))
  exact ((Real.zero_at_infty_fourier _).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun T ↦ (eq T).symm

private noncomputable def density (t : ℝ) : ℝ :=
  if 0 < t then ψ (Real.exp t) / Real.exp t else 1

private theorem measurable_density : Measurable density := by
  have hψ : Measurable psi := psi_mono.measurable
  exact ((hψ.comp Real.continuous_exp.measurable).div Real.continuous_exp.measurable).ite
    measurableSet_Ioi measurable_const

private theorem density_bounds (t : ℝ) : 0 ≤ density t ∧ density t ≤ Real.log 4 + 4 := by
  unfold density
  split_ifs
  · exact ⟨div_nonneg (psi_nonneg _) (Real.exp_pos _).le,
      (div_le_iff₀ (Real.exp_pos _)).mpr (psi_le_const_mul_self (Real.exp_pos _).le)⟩
  · constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

private noncomputable def centered (t : ℝ) : ℂ := (density t - 1 : ℝ)

private theorem centered_measurable : Measurable centered :=
  measurable_ofReal.comp (measurable_density.sub_const 1)

private theorem centered_zero (t : ℝ) (ht : t ≤ 0) : centered t = 0 := by
  simp [centered, density, not_lt.mpr ht]

private theorem centered_bound (t : ℝ) : ‖centered t‖ ≤ Real.log 4 + 5 := by
  rw [centered, norm_real, Real.norm_eq_abs, abs_le]
  obtain ⟨h₀, h₁⟩ := density_bounds t
  constructor <;> linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]

private noncomputable def regularized (z : ℂ) : ℂ :=
  LFunctionResidueClassAux (q := 1) 1 z

private theorem regularized_eq {z : ℂ} (hz : 1 < z.re) :
    regularized z = LSeries (fun n ↦ (Λ n : ℂ)) z - 1 / (z - 1) := by
  have h := eqOn_LFunctionResidueClassAux
    (a := (1 : ZMod 1)) isUnit_one hz
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h
  rw [regularized, h]
  congr 2
  funext n
  simp [residueClass,
    show (n : ZMod 1) = 1 from Subsingleton.elim ..]

private theorem psi_sum (x : ℝ) : ψ x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := rfl

private theorem mangoldt_laplace {z : ℂ} (hz : 1 < z.re) :
    (∫ t in Ioi (0 : ℝ), exp (-z * t) * (ψ (Real.exp t) : ℂ)) =
      LSeries (fun n ↦ (Λ n : ℂ)) z / z := by
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, Λ k) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le' atTop (c := Real.log 4 + 4) fun n ↦ ?_
    have H : ψ (n : ℝ) = ∑ k ∈ Finset.Icc 1 n, Λ k := by simpa using psi_sum n
    change ‖∑ k ∈ Finset.Icc 1 n, Λ k‖ ≤ _
    rw [← H, Real.norm_of_nonneg (psi_nonneg _)]
    simpa using psi_le_const_mul_self (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n ↦ Λ n) zero_le_one hz hO
    (fun _ ↦ vonMangoldt_nonneg)
  simp_rw [← ofReal_sum, ← psi_sum] at hL
  have hsub := integral_comp_exp_Ioi (fun x ↦ (ψ x : ℂ) * (x : ℂ) ^ (-(z + 1))) 0
  rw [Real.exp_zero] at hsub
  rw [hL, ← hsub, mul_div_cancel_left₀ _ (show z ≠ 0 by rintro rfl; norm_num at hz)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  change exp (-z * t) * (ψ (Real.exp t) : ℂ) =
    Real.exp t • ((ψ (Real.exp t) : ℂ) * (Real.exp t : ℂ) ^ (-(z + 1)))
  rw [Complex.cpow_def_of_ne_zero (by simp),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.real_smul, Complex.ofReal_exp]
  have E : exp (t : ℂ) * exp ((t : ℂ) * -(z + 1)) =
      exp (-z * t) := by
    rw [← exp_add]
    congr 1
    ring
  rw [← E]
  ring

private noncomputable def laplaceArg (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + ((2 * Real.pi * p.2 : ℝ) : ℂ) * I

private theorem re_laplaceArg (p : ℝ × ℝ) : (laplaceArg p).re = p.1 := by
  simp [laplaceArg, mul_re]

private noncomputable def boundary (p : ℝ × ℝ) : ℂ :=
  (regularized (1 + laplaceArg p) - 1) / (1 + laplaceArg p)

private theorem continuous_boundary : ContinuousOn boundary (Ici 0 ×ˢ univ) := by
  have hA : Continuous (fun p ↦ 1 + laplaceArg p) := by unfold laplaceArg; fun_prop
  have hRe (p : ℝ × ℝ) : (1 + laplaceArg p).re = 1 + p.1 := by simp [re_laplaceArg]
  unfold boundary
  refine (((continuousOn_LFunctionResidueClassAux
    (1 : ZMod 1)).comp hA.continuousOn ?_).sub continuousOn_const).div hA.continuousOn ?_
  · intro p hp
    change 1 ≤ (1 + laplaceArg p).re
    rw [hRe]
    exact le_add_of_nonneg_right hp.1
  · intro p hp h
    have := congrArg Complex.re h
    rw [hRe, zero_re] at this
    linarith [show 0 ≤ p.1 from hp.1]

private theorem fourier_density (s : ℝ) (hs : 0 < s) (u : ℝ) :
    𝓕 (damp centered s) u = boundary (s, u) := by
  let z := laplaceArg (s, u)
  have hz : 0 < z.re := by simpa [z, re_laplaceArg]
  have hz₁ : 1 < (1 + z).re := by simpa using hz
  have hz₀ : z ≠ 0 := by intro h; rw [h, zero_re] at hz; exact (lt_irrefl _ hz)
  have h₁ : 1 + z ≠ 0 := by intro h; rw [h, zero_re] at hz₁; linarith
  have e (t : ℝ) (ht : 0 < t) :
      phase t u * damp centered s t =
        exp (-(1 + z) * t) * (ψ (Real.exp t) : ℂ) - exp (-z * t) := by
    have hphase : phase t u * exp (-((s : ℂ)) * t) = exp (-z * t) := by
      rw [phase, ← exp_add]
      congr 1
      unfold z laplaceArg
      push_cast
      ring
    rw [damp, max_eq_left ht.le, centered, density, if_pos ht, ofReal_sub, ofReal_div, ofReal_one,
      ofReal_exp, ofReal_exp, ofReal_mul, ofReal_neg, ← mul_assoc, hphase, mul_sub, mul_one]
    congr 1
    have E : exp (-z * t) * exp (-(t : ℂ)) =
        exp (-(1 + z) * t) := by
      rw [← exp_add]
      congr 1
      ring
    rw [div_eq_mul_inv, ← exp_neg, ← E]
    ring
  rw [fourier_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (fun t ht ↦ by simp [damp, centered_zero t (le_of_not_gt ht)])]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ e t ht)]
  have he : IntegrableOn (fun t : ℝ ↦ exp (-z * t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi (by simpa) 0
  have hdiff : IntegrableOn (fun t : ℝ ↦ exp (-(1 + z) * t) * (ψ (Real.exp t) : ℂ)
      - exp (-z * t)) (Ioi 0) := by
    have hp : Continuous (fun t ↦ phase t u) := by unfold phase; fun_prop
    exact ((damp_integrable centered_measurable centered_bound centered_zero hs).bdd_mul
      hp.aestronglyMeasurable (.of_forall fun t ↦ (norm_phase t u).le)).integrableOn.congr_fun
        e measurableSet_Ioi
  have hpsi : IntegrableOn (fun t : ℝ ↦ exp (-(1 + z) * t) * (ψ (Real.exp t) : ℂ))
      (Ioi 0) := by
    simpa only [Pi.add_def, sub_add_cancel] using hdiff.add he
  rw [integral_sub hpsi he, mangoldt_laplace hz₁,
    integral_exp_mul_complex_Ioi (by simpa : (-z).re < 0)]
  simp only [ofReal_zero, mul_zero, exp_zero, div_neg]
  change _ = (regularized (1 + z) - 1) / (1 + z)
  rw [regularized_eq hz₁, add_sub_cancel_left]
  field_simp
  ring

private theorem fourier_conj_reflect (f : ℝ → ℂ) (u : ℝ) :
    𝓕 (fun t ↦ conj (f (-t))) u = conj (𝓕 f u) := by
  rw [fourier_eq, fourier_eq, ← integral_conj,
    ← integral_neg_eq_self (fun t ↦ conj (phase t u * f t)) volume]
  congr with t
  simp only [map_mul, phase, ← exp_conj, conj_ofReal, conj_I]
  congr 1
  apply congrArg exp
  push_cast
  ring

/-- Squaring the modulus of the transform of a smooth bump gives a nonnegative,
integrable kernel whose Fourier representation has compact support. -/
private theorem positive_kernel :
    ∃ (w : ℝ → ℂ) (K : ℝ → ℝ), Continuous w ∧ HasCompactSupport w ∧ Integrable K ∧
      (∀ x, 0 ≤ K x) ∧ (0 < ∫ x, K x) ∧ ∀ x, 𝓕 w x = (K x : ℂ) := by
  let b : ContDiffBump (0 : ℝ) := default
  let f (t : ℝ) : ℂ := b t
  have hfs : HasCompactSupport f := b.hasCompactSupport.comp_left (g := Complex.ofReal) ofReal_zero
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  let F := hfs.toSchwartzMap hf
  let B := ContinuousLinearMap.mul ℂ ℂ
  let W := SchwartzMap.convolution B F F
  have wEq : (W : ℝ → ℂ) = f ⋆[B] f :=
    funext fun t ↦ SchwartzMap.convolution_apply B F F t
  have hfF (u : ℝ) : 𝓕 f u = conj (𝓕 f u) := by
    simpa [f, b.neg] using fourier_conj_reflect f u
  have hval (u : ℝ) : 𝓕 W u = (normSq (𝓕 f u) : ℂ) := by
    change 𝓕 (W : ℝ → ℂ) u = _
    have hi : Integrable f := F.integrable
    rw [wEq, Real.fourier_mul_convolution_eq hi hi,
      ← Complex.mul_conj]
    exact congrArg (𝓕 f u * ·) (hfF u)
  let K (x : ℝ) := (𝓕 W x).re
  have hKi : Integrable K := (𝓕 W).integrable.re
  have hK (x : ℝ) : K x = normSq (𝓕 f x) := by simp [K, hval]
  have hKn (x : ℝ) : 0 ≤ K x := by rw [hK]; exact normSq_nonneg _
  have hf₀ : 𝓕 f 0 ≠ 0 := by
    simpa [fourier_eq, phase, f, integral_complex_ofReal] using
      (b.integral_pos (μ := (volume : Measure ℝ))).ne'
  refine ⟨W, K, W.continuous, wEq.symm ▸ hfs.convolution B hfs, hKi, hKn, ?_, ?_⟩
  · refine integral_pos_of_integrable_nonneg_nonzero
      (Complex.continuous_re.comp (𝓕 W).continuous) hKi hKn (x := 0) ?_
    rw [hK, ← Complex.sq_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hf₀)
  · intro x
    exact (hval x).trans (congrArg Complex.ofReal (hK x).symm)

private theorem fourier_dilate {a : ℝ} (ha : 0 < a) (w : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun u ↦ w (u / a)) x = (a : ℂ) * 𝓕 w (a * x) := by
  simp only [fourier_eq]
  have H := Measure.integral_comp_div (fun u ↦ phase u (a * x) * w u) a
  rw [abs_of_pos ha, Complex.real_smul] at H
  rw [← H]
  congr with u
  congr 1
  unfold phase
  congr 2
  field_simp

private theorem moving_average {w : ℝ → ℂ} {K : ℝ → ℝ} (hw : Continuous w)
    (hs : HasCompactSupport w) (hk : Integrable K) (hK : ∀ x, 𝓕 w x = (K x : ℂ))
    {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ ↦ ∫ x, (density (T + x / a) - 1) * K x) atTop (𝓝 0) := by
  let w' (u : ℝ) := w (u / a)
  have hw' : Continuous w' := hw.comp (by fun_prop)
  have hws : HasCompactSupport w' := by
    have H : HasCompactSupport (fun u ↦ w (a⁻¹ * u)) :=
      hs.comp_homeomorph (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha.ne'))
    simpa [w', div_eq_mul_inv, mul_comm] using H
  have hFour (x : ℝ) : 𝓕 w' x = (↑(a * K (a * x)) : ℂ) := by
    change 𝓕 (fun u ↦ w (u / a)) x = _
    rw [fourier_dilate ha, hK, ofReal_mul]
  have hFi : Integrable (𝓕 w') := by
    rw [funext hFour]
    exact ((hk.comp_mul_left' ha.ne').const_mul a).ofReal
  have H := boundary_average centered_measurable centered_bound centered_zero
    continuous_boundary fourier_density hw' hws hFi
  have e (T : ℝ) : (∫ t, centered t * 𝓕 w' (t - T)) =
      (↑(∫ x, (density (T + x / a) - 1) * K x) : ℂ) := by
    simp only [centered, hFour, ← ofReal_mul, integral_complex_ofReal]
    congr 1
    rw [← integral_add_right_eq_self
      (fun t ↦ (density t - 1) * (a * K (a * (t - T)))) (μ := volume) T]
    simp only [add_sub_cancel_right]
    let g (x : ℝ) := (density (T + x / a) - 1) * K x
    have E (t : ℝ) : (density (t + T) - 1) * (a * K (a * t)) = a * g (a * t) := by
      unfold g
      rw [mul_div_cancel_left₀ _ ha.ne', add_comm t T]
      ring
    simp_rw [E, integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
      abs_of_pos (inv_pos.mpr ha), ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rfl
  have HH := H.congr e
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto 0).comp HH

private theorem vanishing_tail {K : ℝ → ℝ} (hk : Integrable K) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun a : ℝ ↦ ∫ x in {x | a * δ < |x|}, K x) atTop (𝓝 0) := by
  let S (a : ℝ) := {x : ℝ | a * δ < |x|}
  have hm (a : ℝ) : MeasurableSet (S a) := measurableSet_lt measurable_const continuous_abs.measurable
  have he : (⋂ a, S a) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    have H : (|x| / δ) * δ < |x| := mem_iInter.mp hx (|x| / δ)
    rw [div_mul_cancel₀ _ hδ.ne'] at H
    exact (lt_irrefl _ H)
  simpa [he] using tendsto_setIntegral_of_antitone hm
    (fun i j hij x hx ↦ (mul_le_mul_of_nonneg_right hij hδ.le).trans_lt hx : Antitone S)
    ⟨0, hk.integrableOn⟩

private theorem density_le_shift {t T : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    density t ≤ Real.exp (T - t) * density T := by
  simp only [density, if_pos ht, if_pos (ht.trans_le htT), Real.exp_sub]
  calc
    _ ≤ ψ (Real.exp T) / Real.exp t :=
      div_le_div_of_nonneg_right (psi_mono (Real.exp_le_exp.mpr htT)) (Real.exp_pos _).le
    _ = _ := by field_simp

/-- A deficit at T persists on a short preceding interval by monotonicity.
Concentrate the positive kernel on that interval to exclude such deficits. -/
private theorem density_lower {e : ℝ} (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, 1 - e ≤ density T := by
  obtain ⟨w, K, hw, hs, hk, hKn, hKm, hK⟩ := positive_kernel
  let m := ∫ x, K x
  let C := Real.log 4 + 5
  let δ := Real.log (1 + e / 2) / 2
  have hm : 0 < m := hKm
  have hC : 0 < C + e / 2 := by
    dsimp [C]
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hexp : Real.exp (2 * δ) = 1 + e / 2 := by
    rw [show 2 * δ = Real.log (1 + e / 2) by unfold δ; ring, Real.exp_log (by positivity)]
  obtain ⟨a, ha, htail⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((vanishing_tail hk hδ).eventually (gt_mem_nhds
      (show 0 < e * m / (4 * (C + e / 2)) by positivity)))).exists
  have ht := (moving_average hw hs hk hK ha).comp
    (tendsto_atTop_add_const_right _ (-δ) tendsto_id)
  filter_upwards [eventually_gt_atTop (2 * δ), ht.eventually (lt_mem_nhds
    (show -e * m / 4 < (0 : ℝ) by nlinarith [mul_pos he hm]))] with T hT havg
  by_contra! hbad
  let S := {x : ℝ | a * δ < |x|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  let err (x : ℝ) := density (T + -δ + x / a) - 1
  have herrI : Integrable (fun x ↦ err x * K x) := by
    refine hk.bdd_mul (c := C) ((measurable_density.comp (by fun_prop)).sub_const 1
      |>.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
    change ‖err x‖ ≤ C
    simpa only [C, err, centered, norm_real] using centered_bound (T + -δ + x / a)
  have hpoint (x : ℝ) : err x * K x ≤ (-e / 2) * K x + (C + e / 2) * S.indicator K x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      have hc : err x ≤ C := by
        unfold err C
        linarith [(density_bounds (T + -δ + x / a)).2]
      nlinarith [mul_le_mul_of_nonneg_right hc (hKn x)]
    · rw [indicator_of_notMem hx, mul_zero, add_zero]
      apply mul_le_mul_of_nonneg_right _ (hKn x)
      have hx' : |x| ≤ a * δ := le_of_not_gt hx
      obtain ⟨h₁, h₂⟩ := abs_le.mp hx'
      have h₁' : -δ ≤ x / a := (le_div_iff₀ ha).mpr (by linarith)
      have h₂' : x / a ≤ δ := (div_le_iff₀ ha).mpr (by linarith)
      have hD := density_le_shift (t := T + -δ + x / a) (T := T) (by linarith) (by linarith)
      have hExp := Real.exp_le_exp.mpr (show T - (T + -δ + x / a) ≤ 2 * δ by linarith)
      rw [hexp] at hExp
      have h := mul_le_mul hExp hbad.le ((density_bounds T).1) (by positivity : 0 ≤ 1 + e / 2)
      unfold err
      nlinarith [sq_nonneg e]
  have h₁ := hk.const_mul (-e / 2)
  have h₂ := (hk.indicator hS).const_mul (C + e / 2)
  have H := integral_mono herrI (h₁.add h₂) hpoint
  change _ ≤ ∫ x, (-e / 2) * K x + (C + e / 2) * S.indicator K x at H
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_indicator hS] at H
  have Htail := (lt_div_iff₀ (show 0 < 4 * (C + e / 2) by positivity)).mp htail
  change -e * m / 4 < ∫ x, err x * K x at havg
  change _ ≤ (-e / 2) * m + (C + e / 2) * (∫ x in S, K x) at H
  change (∫ x in S, K x) * (4 * (C + e / 2)) < e * m at Htail
  nlinarith only [H, Htail, havg]

private theorem theta_lower {e : ℝ} (he : 0 < e) :
    ∀ᶠ x : ℝ in atTop, (1 - e) * x ≤ θ x := by
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have hs : Tendsto (fun x : ℝ ↦ C / Real.sqrt x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
  filter_upwards [Real.tendsto_log_atTop.eventually (density_lower (show 0 < e / 2 by positivity)),
    eventually_gt_atTop (1 : ℝ), hs.eventually (gt_mem_nhds (show 0 < e / 2 by positivity))]
    with x h hx hsmall
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hψ : (1 - e / 2) * x ≤ ψ x := by
    change 1 - e / 2 ≤ density (Real.log x) at h
    rw [density, if_pos (Real.log_pos hx), Real.exp_log hx₀] at h
    exact (le_div_iff₀ hx₀).mp h
  have hCs := (div_le_iff₀ (Real.sqrt_pos.2 hx₀)).mp hsmall.le
  have hdiff := mul_le_mul_of_nonneg_right hCs (Real.sqrt_nonneg x)
  rw [mul_assoc, Real.mul_self_sqrt hx₀.le] at hdiff
  linarith [hC x]

open Finset

private theorem admissible_bound {n m : ℕ} (h : n + Nat.primeCounting n ≤ Nat.primeCounting m) :
    Erdos1204.A n ≤ m := by
  classical
  have hc : n ≤ (m.primesLE \ n.primesLE).card := by
    have H := Finset.le_card_sdiff n.primesLE m.primesLE
    simp only [Nat.primesLE_card_eq_primeCounting] at H
    omega
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hc
  have hp q (hq : q ∈ S) : q ≤ m ∧ q.Prime := Nat.mem_primesLE.mp (mem_sdiff.mp (hS hq)).1
  refine Erdos1204.A_le hcard ?_ (fun q hq ↦ (hp q hq).1)
  intro p hprime
  by_cases hpn : p ≤ n
  · refine ⟨0, fun q hq heq ↦ ?_⟩
    have hdvd := (ZMod.natCast_eq_zero_iff q p).mp heq
    have hpq := (Nat.dvd_prime_two_le (hp q hq).2 hprime.two_le).mp hdvd
    exact (mem_sdiff.mp (hS hq)).2 (Nat.mem_primesLE.mpr ⟨hpq ▸ hpn, (hp q hq).2⟩)
  · let _ : NeZero p := ⟨hprime.ne_zero⟩
    have hr : (S.image (Nat.cast : ℕ → ZMod p)).card < (univ : Finset (ZMod p)).card := by
      rw [card_univ, ZMod.card]
      exact card_image_le.trans_lt (by omega)
    obtain ⟨r, _, hr'⟩ := exists_mem_notMem_of_card_lt_card hr
    exact ⟨r, fun q hq hqr ↦ hr' (mem_image.mpr ⟨q, hq, hqr⟩)⟩

private theorem sparse_primes {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ d * n := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := Real.tendsto_log_atTop.comp ht
  filter_upwards [ht.eventually (eventually_primeCounting_le (ε := 1) zero_lt_one),
    hl.eventually_ge_atTop ((Real.log 4 + 1) / d), hl.eventually_ge_atTop 1] with n hn h₁ h₂
  change (Nat.primeCounting ⌊(n : ℝ)⌋₊ : ℝ) ≤ _ at hn
  rw [Nat.floor_natCast] at hn
  change 1 ≤ Real.log (n : ℝ) at h₂
  refine hn.trans ((div_le_iff₀ (zero_lt_one.trans_le h₂)).mpr ?_)
  have h := (div_le_iff₀ hd).mp h₁
  simpa [mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n : (0 : ℝ) ≤ n)

end OMA.PrimeEndpoint

open OMA.PrimeEndpoint in
theorem OMA.solution : type_of% @Erdos1204.erdos_1204.variants.A_upper := by
  intro ε hε
  let d : ℝ := min (1 / 10) (ε / 4)
  have hd : 0 < d := lt_min (by norm_num) (by positivity)
  have hd₁ : d ≤ 1 / 10 := min_le_left ..
  have hdε : 4 * d ≤ ε := by linarith [min_le_right (1 / 10 : ℝ) (ε / 4)]
  let Y (n : ℕ) : ℝ := (1 + 4 * d) * n * Real.log n
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hn
  have hYn : ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ Y n := by
    filter_upwards [hlog.eventually_ge_atTop 1] with n h
    change 1 ≤ Real.log (n : ℝ) at h
    unfold Y
    calc
      (n : ℝ) = 1 * n * 1 := by ring
      _ ≤ _ := by
        gcongr
        linarith
  have hY := tendsto_atTop_mono' atTop hYn hn
  have hcorr : ∀ᶠ x : ℝ in atTop, Real.log (1 + 4 * d) + Real.log x ≤ d * x := by
    filter_upwards [((isLittleO_const_id_atTop (Real.log (1 + 4 * d))).add
      Real.isLittleO_log_id_atTop).bound hd, eventually_ge_atTop 0] with x h hx
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hx] using h)
  filter_upwards [hn.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1, hlog.eventually hcorr,
    sparse_primes hd, hY.eventually (theta_lower hd), hYn] with n hn₂ hl hx hs hθ hy
  change 1 ≤ Real.log (n : ℝ) at hl
  change Real.log (1 + 4 * d) + Real.log (Real.log n) ≤ d * Real.log n at hx
  have hn₀ : (0 : ℝ) < n := by linarith
  have hlogp := zero_lt_one.trans_le hl
  have hY₂ := hn₂.trans hy
  have hYlog := Real.log_pos (show 1 < Y n by linarith)
  have hYL : Real.log (Y n) ≤ (1 + d) * Real.log n := by
    dsimp only [Y]
    rw [Real.log_mul (by positivity : (1 + 4 * d) * n ≠ 0) hlogp.ne',
      Real.log_mul (by positivity : 1 + 4 * d ≠ 0) hn₀.ne']
    linarith
  have hscale : (1 + d)^2 ≤ (1 - d) * (1 + 4 * d) := by
    nlinarith [mul_nonneg hd.le (show 0 ≤ 1 - 5 * d by linarith)]
  have hπ : (n : ℝ) + (Nat.primeCounting n : ℝ) ≤ (Nat.primeCounting ⌊Y n⌋₊ : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hYlog).mp
    calc
      _ ≤ ((1 + d) * n) * ((1 + d) * Real.log n) :=
        mul_le_mul (by linarith) hYL hYlog.le (by positivity)
      _ = (1 + d)^2 * (n * Real.log n) := by ring
      _ ≤ ((1 - d) * (1 + 4 * d)) * (n * Real.log n) :=
        mul_le_mul_of_nonneg_right hscale (by positivity)
      _ = (1 - d) * Y n := by unfold Y; ring
      _ ≤ θ (Y n) := hθ
      _ ≤ _ := theta_le_pi_mul_log' _
  have hcount : n + Nat.primeCounting n ≤ Nat.primeCounting ⌊Y n⌋₊ := by exact_mod_cast hπ
  calc
    (Erdos1204.A n : ℝ) ≤ (⌊Y n⌋₊ : ℕ) := Nat.cast_le.mpr (admissible_bound hcount)
    _ ≤ Y n := Nat.floor_le (by linarith)
    _ ≤ (1 + ε) * n * Real.log n := by
      unfold Y
      gcongr
