import OMAStatements.S_arxiv_2611_22414

/-!
A reduction of Jiahua Tian's Conjecture E via the spherical Barnes integral.
The first step is a Gaussian/Wishart identity. The second concerns a concrete
ordinary integral in spectral coordinates and contains no random matrices.
The proof evaluates the confluent reciprocal-factorial determinant, applies Gamma reflection,
proves the occupation cutoff by exchange, and counts the vanishing cross-ladder factors.
It converts the scalar and ladder residue products into Tian's positive coefficient and
proves the one-sided Tauberian theorem by polynomial approximation, including zero limits.
The public residue lemmas below can be reused in the contour calculation for H2.
For a single rectangular matrix the small-ball result follows unconditionally.
The two displayed analytic hypotheses concern products of at least two factors.
-/

namespace OMA.R_arxiv_2611_22414_R2

open OMA.S_arxiv_2611_22414
open Filter MeasureTheory Set Real ProbabilityTheory
open scoped Topology BigOperators NNReal

/-- Multiplying the Laplace parameter by c divides its leading coefficient by c^a. -/
private theorem laplace_scale {a K c : ℝ} {q : ℕ} {J : ℝ → ℝ} (hc : 0 < c)
    (h : Tendsto (fun x : ℝ => x ^ a / (Real.log x) ^ q * J x) atTop (𝓝 K)) :
    Tendsto (fun t : ℝ => t ^ a / (Real.log t) ^ q * J (c*t)) atTop (𝓝 (K/c^a)) := by
  have hct : Tendsto (fun t : ℝ => c*t) atTop atTop := tendsto_id.const_mul_atTop hc
  have hr : Tendsto (fun t : ℝ => 1 + Real.log c / Real.log t) atTop (𝓝 1) := by
    have hz := (tendsto_const_nhds (x := Real.log c)).div_atTop Real.tendsto_log_atTop
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  have hadj := (((h.comp hct).mul (hr.pow q)).div_const (c^a))
  simp only [one_pow, mul_one] at hadj
  apply hadj.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ), hct.eventually (eventually_gt_atTop (1 : ℝ))] with t ht hct'
  change ((c*t)^a / Real.log (c*t)^q * J (c*t)) * (1 + Real.log c / Real.log t)^q / c^a = _
  have ht0 : 0 < t := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have hsum : Real.log c + Real.log t ≠ 0 := by
    rw [← Real.log_mul hc.ne' ht0.ne']; exact (Real.log_pos hct').ne'
  have hratio : 1 + Real.log c / Real.log t = (Real.log c + Real.log t) / Real.log t := by
    field_simp; ring
  rw [hratio, Real.mul_rpow hc.le ht0.le, Real.log_mul hc.ne' ht0.ne', div_pow]
  field_simp [hsum, hlog, (Real.rpow_pos_of_pos hc a).ne']

private theorem karamata {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
    {a K : ℝ} (ha : 0 < a) {q : ℕ}
    (hl : Tendsto (fun t : ℝ => t ^ a / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 (Real.Gamma (a+1) * K))) :
    Tendsto (fun ε : ℝ => P.real {x | X x ≤ ε} /
      (ε ^ a * (Real.log (1/ε))^q)) (𝓝[>] 0) (𝓝 K) := by

  -- The normalizing weight for a power with an integral logarithmic correction.
  let weight (a : ℝ) (q : ℕ) (t : ℝ) := t ^ a / (Real.log t) ^ q

  have weight_pos {a t : ℝ} (q : ℕ) (ht : 1 < t) : 0 < weight a q t := by
    exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (pow_pos (Real.log_pos ht) _)

  -- Dilation of the Laplace parameter multiplies the limit by c to the power -a.
  have dilation {a A : ℝ} {q : ℕ} {Z : ℝ → ℝ}
      (h : Tendsto (fun t => weight a q t * Z t) atTop (𝓝 A)) {c : ℝ} (hc : 0 < c) :
      Tendsto (fun t => weight a q t * Z (c * t)) atTop (𝓝 (A / c ^ a)) := by
    exact laplace_scale hc h

  let y (s : ℝ) := Real.exp (-s)

  have y_mem {s : ℝ} (hs : 0 ≤ s) : y s ∈ Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

  have y_pow (s : ℝ) (k : ℕ) : y s * y s ^ k = Real.exp (-((k + 1 : ℝ) * s)) := by
    dsimp only [y]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring

  have gammaWeight_integrable {a : ℝ} (ha : 0 < a) :
      IntegrableOn (fun s : ℝ => s ^ (a-1) * y s) (Ioi 0) := by
    simpa [y] using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := 1)
      (by linarith) (by norm_num) (by norm_num))

  have gamma_moment {a : ℝ} (ha : 0 < a) (k : ℕ) :
      (∫ s : ℝ in Ioi 0, (s ^ (a - 1) * y s) * y s ^ k) =
        Real.Gamma a / (k + 1 : ℝ) ^ a := by
    simp_rw [mul_assoc, y_pow]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by positivity),
      Real.div_rpow (by norm_num) (by positivity), Real.one_rpow]
    ring

  have integral_y_pow {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      (X : Ω → ℝ) (t : ℝ) (k : ℕ) :
      (∫ x, y (t * X x) * y (t * X x) ^ k ∂P) =
      ∫ x, Real.exp (-((k + 1 : ℝ) * t) * X x) ∂P := by
    apply integral_congr_ae
    filter_upwards with x
    rw [y_pow]
    congr 1
    ring

  -- Every moment of the exponentially tilted distribution on the compact unit interval.
  have tilted_moment {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
      {a A : ℝ} {q : ℕ}
      (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 A))
      (k : ℕ) :
      Tendsto (fun t => weight a q t *
        ∫ x, Real.exp (-(t * X x)) * Real.exp (-(t * X x)) ^ k ∂P)
        atTop (𝓝 (A / (k + 1 : ℝ) ^ a)) := by
    change Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * y (t * X x) ^ k ∂P) _ _
    simp_rw [integral_y_pow]
    exact dilation hl (c := (k : ℝ) + 1) (by positivity)

  have weighted_integrable {B : Type} [MeasurableSpace B] {m : Measure B}
      {G Z : B → ℝ} (hG : Integrable G m) (hZ : Measurable Z)
      (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) {f : ℝ → ℝ} (hf : Continuous f) :
      Integrable (fun x => G x * f (Z x)) m := by
    obtain ⟨u, _, hub⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hf.abs.continuousOn
    refine (hG.norm.const_mul |f u|).mono'
      (hG.aestronglyMeasurable.mul (hf.measurable.comp hZ).aestronglyMeasurable) ?_
    filter_upwards [hs] with x hx
    simp only [Real.norm_eq_abs, abs_mul]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hub hx) (abs_nonneg (G x))

  have weighted_error {B : Type} [MeasurableSpace B] {m : Measure B}
      {G Z : B → ℝ} (hG : Integrable G m) (hg : 0 ≤ᵐ[m] G) (hZ : Measurable Z)
      (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) {f g : ℝ → ℝ} (hf : Continuous f)
      (hgc : Continuous g) {η : ℝ} (hfg : ∀ z ∈ Icc (0 : ℝ) 1, |f z - g z| ≤ η) :
      |(∫ x, G x * f (Z x) ∂m) - ∫ x, G x * g (Z x) ∂m| ≤ η * ∫ x, G x ∂m := by
    have hF := weighted_integrable hG hZ hs hf
    have hH := weighted_integrable hG hZ hs hgc
    rw [← integral_sub hF hH, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hF.sub hH).norm
      (hG.const_mul η) ?_)
    filter_upwards [hg, hs] with x hx hz
    change 0 ≤ G x at hx
    change |G x * f (Z x) - G x * g (Z x)| ≤ η * G x
    rw [← mul_sub, abs_mul, abs_of_nonneg hx]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hfg _ hz) hx

  have weighted_polynomial {B : Type} [MeasurableSpace B] {m : Measure B}
      {G Z : B → ℝ} (hG : Integrable G m) (hZ : Measurable Z)
      (hs : ∀ᵐ x ∂m, Z x ∈ Icc (0 : ℝ) 1) (p : Polynomial ℝ) :
      (∫ x, G x * p.eval (Z x) ∂m) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ x, G x * (Z x)^k ∂m := by
    have hi (k : ℕ) : Integrable (fun x => p.coeff k * (G x * (Z x)^k)) m := (weighted_integrable hG hZ hs
      (continuous_id.pow k : Continuous (fun z : ℝ => z ^ k))).const_mul (p.coeff k)
    have he (x : B) : G x * p.eval (Z x) =
        ∑ k ∈ Finset.range (p.natDegree+1), p.coeff k * (G x * (Z x)^k) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [he]
    rw [integral_finsetSum _ fun k _ => hi k]
    simp_rw [integral_const_mul]

  have y_meas : Measurable y := Real.continuous_exp.measurable.comp measurable_neg

  have sample_y_int {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x) {t : ℝ} (ht : 0 ≤ t) :
      Integrable (fun x => y (t * X x)) P := by
    refine (integrable_const (1 : ℝ)).mono'
      ((y_meas.comp (hX.const_mul _)).aestronglyMeasurable) ?_
    filter_upwards with x
    have hx := y_mem (mul_nonneg ht (hn x))
    simpa [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2

  have limit_y_mem :
      ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), y s ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact y_mem (le_of_lt hs)

  have gammaWeight_nn (a : ℝ) :
      0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun s : ℝ => s ^ (a-1) * y s) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with s hs
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le

  have sample_y_lim {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
      {a A : ℝ} {q : ℕ}
      (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P) atTop (𝓝 A)) :
      Tendsto (fun t => weight a q t * ∫ x, y (t * X x) ∂P) atTop (𝓝 A) := by
    simpa [y, neg_mul] using hl

  have polynomial_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
      {a M : ℝ} (ha : 0 < a) {q : ℕ}
      (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
        atTop (𝓝 (M * Real.Gamma a))) (p : Polynomial ℝ) :
      Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * p.eval (y (t * X x)) ∂P)
        atTop (𝓝 (M * ∫ s in Ioi 0, (s ^ (a-1) * y s) * p.eval (y s))) := by
    rw [weighted_polynomial (gammaWeight_integrable ha) y_meas limit_y_mem p, Finset.mul_sum]
    simp_rw [gamma_moment ha]
    have hm (k : ℕ) := (tilted_moment P X hl k).const_mul (p.coeff k)
    have H := tendsto_finsetSum (Finset.range (p.natDegree + 1)) fun k _ => hm k
    have hv : (∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * (M * Real.Gamma a / (k+1:ℝ)^a)) =
        ∑ k ∈ Finset.range (p.natDegree + 1), M * (p.coeff k * (Real.Gamma a / (k+1:ℝ)^a)) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [← hv]
    apply H.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [weighted_polynomial (Z := fun x => y (t * X x)) (sample_y_int P hX hn ht) (y_meas.comp (hX.const_mul _))
        (ae_of_all _ fun x => y_mem (mul_nonneg ht (hn x))) p, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by dsimp [y]; ring

  -- Polynomial density extends convergence to every continuous test function on the compactified Laplace variable. The limit is an explicit gamma-kernel integral.
  have continuous_test_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
      {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) {q : ℕ}
      (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
        atTop (𝓝 (M * Real.Gamma a))) {f : ℝ → ℝ} (hf : Continuous f) :
      Tendsto (fun t => weight a q t * ∫ x, y (t * X x) * f (y (t * X x)) ∂P)
        atTop (𝓝 (M * ∫ s in Ioi 0, (s ^ (a-1) * y s) * f (y s))) := by
    let A := M * Real.Gamma a
    have hA : 0 ≤ A := mul_nonneg hM (Real.Gamma_pos_of_pos ha).le
    have mass := sample_y_lim P X hl
    have small := mass.eventually (gt_mem_nhds (show M * Real.Gamma a < A + 1 by dsimp [A]; linarith))
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let η := ε / (4 * (A + 1))
    have hη : 0 < η := div_pos hε (by positivity)
    have key : η * (A+1) = ε / 4 := by dsimp [η]; field_simp
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn η hη
    have hc : Continuous (fun z : ℝ => p.eval z) := p.continuous
    have limErr := weighted_error (gammaWeight_integrable ha) (gammaWeight_nn a) y_meas
      limit_y_mem hc hf (fun z hz => (hp z hz).le)
    have gammaMass : (∫ s : ℝ in Ioi 0, s ^ (a-1) * y s) = Real.Gamma a := by
      simpa using gamma_moment ha 0
    rw [gammaMass] at limErr
    have realErr : |M * (∫ s in Ioi 0, (s ^ (a-1) * y s) * p.eval (y s)) -
        M * (∫ s in Ioi 0, (s ^ (a-1) * y s) * f (y s))| ≤ η * A := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hM]
      calc _ ≤ M * (η * Real.Gamma a) := mul_le_mul_of_nonneg_left limErr hM
           _ = _ := by dsimp [A]; ring
    have poly := (Metric.tendsto_nhds.mp (polynomial_limit P hX hn ha hl p)) (ε/4) (by linarith)
    filter_upwards [small, poly, eventually_gt_atTop (1 : ℝ)] with t ht1 ht2 ht
    rw [Real.dist_eq] at ht2 ⊢
    have ht0 : 0 ≤ t := by linarith
    have e := weighted_error (sample_y_int P hX hn ht0)
      (ae_of_all _ fun x => (y_mem (mul_nonneg ht0 (hn x))).1)
      (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x => y_mem (mul_nonneg ht0 (hn x)))
      hc hf (fun z hz => (hp z hz).le)
    have obsErr : |weight a q t * (∫ x, y (t * X x) * f (y (t * X x)) ∂P) -
        weight a q t * (∫ x, y (t * X x) * p.eval (y (t * X x)) ∂P)| ≤ η * (A + 1) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (weight_pos q ht).le, abs_sub_comm]
      calc _ ≤ weight a q t * (η * ∫ x, y (t * X x) ∂P) :=
              mul_le_mul_of_nonneg_left e (weight_pos q ht).le
           _ = η * (weight a q t * ∫ x, y (t * X x) ∂P) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left ht1.le hη.le
    rw [key] at obsErr
    have e2 : η * A ≤ ε/4 := by rw [← key]; nlinarith
    rcases abs_le.mp obsErr with ⟨h1, h2⟩
    rcases abs_lt.mp ht2 with ⟨h3, h4⟩
    rcases abs_le.mp (realErr.trans e2) with ⟨h5, h6⟩
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

  let threshold := Real.exp (-1)

  let ramp (n : ℕ) (b z : ℝ) :=
    max 0 (min 1 (b + (n : ℝ) * (z - threshold))) / max z threshold

  have ramp_cont (n : ℕ) (b : ℝ) : Continuous (ramp n b) := by
    unfold ramp
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun z => (lt_of_lt_of_le (Real.exp_pos _) (le_max_right z threshold)).ne'

  have ramp_range (n : ℕ) (b z : ℝ) :
      0 ≤ ramp n b z ∧ ramp n b z ≤ 1 / threshold := by
    have hc : 0 < threshold := Real.exp_pos _
    have hd := hc.trans_le (le_max_right z threshold)
    refine ⟨div_nonneg (le_max_left ..) hd.le, ?_⟩
    exact div_le_div₀ (by norm_num) (max_le (by norm_num) (min_le_left ..)) hc (le_max_right ..)

  have compare_ramp (n : ℕ) (s : ℝ) :
      y s * ramp n 0 (y s) ≤ (if s ≤ 1 then 1 else 0) ∧
      (if s ≤ 1 then (1 : ℝ) else 0) ≤ y s * ramp n 1 (y s) := by
    have hy : 0 < y s := Real.exp_pos _
    have hc : 0 < threshold := Real.exp_pos _
    by_cases hs : s ≤ 1
    · have hc' : threshold ≤ y s := Real.exp_le_exp.mpr (by linarith)
      have hn : 0 ≤ (n : ℝ) * (y s - threshold) := mul_nonneg (by positivity) (sub_nonneg.mpr hc')
      simp only [if_pos hs, ramp, max_eq_left hc', zero_add, min_eq_left (by linarith : (1:ℝ) ≤ 1 + n*(y s-threshold)), max_eq_right zero_le_one]
      constructor
      · calc
          _ = max 0 (min 1 ((n : ℝ)*(y s-threshold))) := by field_simp
          _ ≤ 1 := max_le zero_le_one (min_le_left _ _)
      · field_simp; exact le_rfl
    · have hc' : y s < threshold := Real.exp_lt_exp.mpr (by linarith)
      have hn : (n : ℝ) * (y s - threshold) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc'.le)
      simp only [if_neg hs]
      constructor
      · simp [ramp, max_eq_left (show min 1 ((n:ℝ)*(y s-threshold)) ≤ 0 from (min_le_right _ _).trans hn)]
      · exact mul_nonneg hy.le (ramp_range _ _ _).1

  have gamma_cut_value {a : ℝ} (ha : 0 < a) :
      (∫ s : ℝ in Ioi 0, (if s ≤ 1 then s ^ (a-1) else 0)) = 1/a := by
    have he : (fun s : ℝ => if s ≤ 1 then s ^ (a-1) else 0) =
        (Iic 1).indicator (fun s : ℝ => s ^ (a-1)) := by
      funext s; simp [Set.indicator_apply]
    rw [he, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, Ioi_inter_Iic, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by linarith))]
    have h : a - 1 + 1 = a := by ring
    simp [h, Real.zero_rpow ha.ne']

  have gamma_ramp_limit {a : ℝ} (ha : 0 < a) (b : ℝ) :
      Tendsto (fun n => ∫ s : ℝ in Ioi 0, (s ^ (a-1) * y s) * ramp n b (y s))
        atTop (𝓝 (1/a)) := by
    rw [← gamma_cut_value ha]
    let m : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    have hG := gammaWeight_integrable ha
    have hnn := gammaWeight_nn a
    have hc : 0 < threshold := Real.exp_pos _
    apply tendsto_integral_of_dominated_convergence (fun s : ℝ => 1/threshold * (s ^ (a-1) * y s))
    · intro n
      exact (weighted_integrable hG y_meas limit_y_mem (ramp_cont n b)).aestronglyMeasurable
    · exact hG.const_mul _
    · intro n
      filter_upwards [hnn] with s hs
      change 0 ≤ s ^ (a-1) * y s at hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs, abs_of_nonneg (ramp_range _ _ _).1]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left (ramp_range n b (y s)).2 hs
    · have hn1 : ∀ᵐ s ∂m, s ≠ 1 := by
        exact ae_restrict_of_ae (volume.ae_ne (1 : ℝ))
      filter_upwards [hn1] with s hs
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · have hlt' : threshold < y s := Real.exp_lt_exp.mpr (by linarith)
        have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hlt')
        have ev := hn.eventually (eventually_ge_atTop (1 - b))
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [ev] with n h
        have hk : 1 ≤ b + (n : ℝ) * (y s - threshold) := by linarith
        simp only [if_pos hlt.le, ramp, min_eq_left hk, max_eq_right zero_le_one, max_eq_left hlt'.le]
        field_simp [(Real.exp_pos (-s)).ne', show y s ≠ 0 from (Real.exp_pos _).ne']
      · have hlt' : y s < threshold := Real.exp_lt_exp.mpr (by linarith)
        have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hlt')
        have ev := hn.eventually (eventually_ge_atTop b)
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [ev] with n h
        have hk : b + (n : ℝ) * (y s - threshold) ≤ 0 := by nlinarith
        simp only [if_neg hgt.not_ge, ramp, max_eq_left ((min_le_right _ _).trans hk), zero_div, mul_zero]

  have laplace_to_cdf_atTop {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) (hn : ∀ x, 0 ≤ X x)
      {a K : ℝ} (ha : 0 < a) {q : ℕ}
      (hl : Tendsto (fun t => weight a q t * ∫ x, Real.exp (-t * X x) ∂P)
        atTop (𝓝 (Real.Gamma (a+1) * K))) :
      Tendsto (fun t : ℝ => weight a q t * P.real {x | t * X x ≤ 1}) atTop (𝓝 K) := by
    let M := a*K
    have hA : 0 ≤ Real.Gamma (a+1)*K := by
      apply ge_of_tendsto hl
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      exact mul_nonneg (weight_pos _ ht).le (integral_nonneg fun _ => (Real.exp_pos _).le)
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_right hA (Real.Gamma_pos_of_pos (by linarith))
    have hM : 0 ≤ M := mul_nonneg ha.le hK
    have hscale : Real.Gamma (a+1)*K = M * Real.Gamma a := by
      rw [Real.Gamma_add_one ha.ne']; dsimp [M]; ring
    rw [hscale] at hl
    have sm (n : ℕ) (b : ℝ) := continuous_test_limit P hX hn ha hM hl (ramp_cont n b)
    have lim (b : ℝ) : Tendsto (fun n => M * ∫ s in Ioi 0,
        (s ^ (a-1) * y s) * ramp n b (y s)) atTop (𝓝 K) := by
      have h := (gamma_ramp_limit ha b).const_mul M
      convert h using 2
      dsimp [M]
      field_simp
    have bracket (n : ℕ) {t : ℝ} (ht : 1 < t) :
        weight a q t * (∫ x, y (t * X x) * ramp n 0 (y (t * X x)) ∂P) ≤
          weight a q t * P.real {x | t * X x ≤ 1} ∧
        weight a q t * P.real {x | t * X x ≤ 1} ≤
          weight a q t * ∫ x, y (t * X x) * ramp n 1 (y (t * X x)) ∂P := by
      have ht0 : 0 ≤ t := by linarith
      have smeas : MeasurableSet {x | t * X x ≤ 1} := measurableSet_le (hX.const_mul _) measurable_const
      have hi : Integrable (fun x => if t * X x ≤ 1 then (1 : ℝ) else 0) P :=
        (integrable_const (1 : ℝ)).indicator smeas
      have he : P.real {x | t * X x ≤ 1} = ∫ x, (if t * X x ≤ 1 then (1 : ℝ) else 0) ∂P := by
        simpa [Set.indicator_apply] using (integral_indicator_const (μ := P) (1 : ℝ) smeas).symm
      have hr (b : ℝ) := weighted_integrable (sample_y_int P hX hn ht0)
        (y_meas.comp (hX.const_mul _)) (ae_of_all _ fun x => y_mem (mul_nonneg ht0 (hn x))) (ramp_cont n b)
      rw [he]
      exact ⟨mul_le_mul_of_nonneg_left (integral_mono (hr 0) hi fun x => (compare_ramp n (t * X x)).1)
                (weight_pos _ ht).le,
             mul_le_mul_of_nonneg_left (integral_mono hi (hr 1) fun x => (compare_ramp n (t * X x)).2)
                (weight_pos _ ht).le⟩
    apply tendsto_order.mpr
    constructor
    · intro b hb
      obtain ⟨n, hn'⟩ := ((lim 0).eventually (lt_mem_nhds hb)).exists
      filter_upwards [(sm n 0).eventually (lt_mem_nhds hn'), eventually_gt_atTop (1 : ℝ)] with t h ht
      exact h.trans_le (bracket n ht).1
    · intro b hb
      obtain ⟨n, hn'⟩ := ((lim 1).eventually (gt_mem_nhds hb)).exists
      filter_upwards [(sm n 1).eventually (gt_mem_nhds hn'), eventually_gt_atTop (1 : ℝ)] with t h ht
      exact lt_of_le_of_lt (bracket n ht).2 h

  have h := (laplace_to_cdf_atTop P hX hn ha hl).comp tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  change weight a q ε⁻¹ * P.real {x | ε⁻¹ * X x ≤ 1} = _
  have he : {x | ε⁻¹ * X x ≤ 1} = {x | X x ≤ ε} := by
    ext x
    change ε⁻¹ * X x ≤ 1 ↔ _
    rw [← div_eq_inv_mul, div_le_iff₀ hε, one_mul]
    rfl
  dsimp only [weight]
  rw [he, Real.inv_rpow hε.le, one_div]
  ring

/-- Updating one ladder changes the sum by the corresponding one-coordinate difference. -/
private lemma update_balance {N : ℕ} (e : Fin N → ℕ) (F : Fin N → ℕ → ℕ)
    (i : Fin N) (b : ℕ) :
    (∑ j, F j (Function.update e i b j)) + F i (e i) =
    (∑ j, F j (e j)) + F i b := by
  classical
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
    (fun j => F j (Function.update e i b j)) (Finset.mem_univ i)
  have h₂ := Finset.sum_erase_add (Finset.univ : Finset (Fin N))
    (fun j => F j (e j)) (Finset.mem_univ i)
  have h₃ : (∑ j ∈ Finset.univ.erase i, F j (Function.update e i b j)) =
      ∑ j ∈ Finset.univ.erase i, F j (e j) :=
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_self] at h₁
  omega

/-- No occupied site of a minimizing vector has energy above any unoccupied site. -/
private theorem occupied_le_first_empty {N n : ℕ} {ν e : Fin N → ℕ} (he : ∑ j, e j = n)
    (hmin : ∀ e' : Fin N → ℕ, (∑ j, e' j) = n → occupationCost n ν e ≤ occupationCost n ν e')
    (i j : Fin N) {l : ℕ} (hl : l < e j) : ν j + l ≤ ν i + e i := by
  classical
  by_cases hij : i = j
  · subst j; omega
  let d := Function.update e j (e j - 1)
  let e' := Function.update d i (e i + 1)
  have hdi : d i = e i := Function.update_of_ne hij _ _
  have hdec := update_balance e (fun _ x => x) j (e j - 1)
  have hinc := update_balance d (fun _ x => x) i (e i + 1)
  change (∑ k, d k) + e j = (∑ k, e k) + (e j - 1) at hdec
  change (∑ k, e' k) + d i = (∑ k, d k) + (e i + 1) at hinc
  have hmass : (∑ k, e' k) = n := by omega
  have hcmp := hmin e' hmass
  let F (k : Fin N) (v : ℕ) : ℕ := ∑ l ∈ Finset.range v, (ν k + l)
  have h1 := update_balance e F j (e j - 1)
  have h2 := update_balance d F i (e i + 1)
  change (∑ k, F k (d k)) + F j (e j) = (∑ k, F k (e k)) + F j (e j - 1) at h1
  change (∑ k, F k (e' k)) + F i (d i) = (∑ k, F k (d k)) + F i (e i + 1) at h2
  rw [hdi] at h2
  have hsucc (k : Fin N) (v : ℕ) : F k (v+1) = F k v + (ν k + v) := by
    dsimp only [F]
    exact Finset.sum_range_succ (fun l => ν k + l) v
  have hlast : e j - 1 + 1 = e j := by omega
  have hj := hsucc j (e j-1)
  rw [hlast] at hj
  rw [hsucc] at h2
  have hcost : (∑ k, F k (e k)) ≤ ∑ k, F k (e' k) := by
    simpa [occupationCost, F] using hcmp
  omega

/-- A minimizing vector occupies every site strictly below the Fermi level, no
site above it, and at most one site of each ladder at the level itself. -/
private theorem cutoff_occupation {N n : ℕ} {ν e : Fin N → ℕ} (he : ∑ j, e j = n)
    (hmin : ∀ e' : Fin N → ℕ, (∑ j, e' j) = n → occupationCost n ν e ≤ occupationCost n ν e')
    {L : ℕ} (hlo : levelsBelow ν L < n) (hhi : n ≤ levelsBelow ν (L+1)) (j : Fin N) :
    L - ν j ≤ e j ∧ e j ≤ L+1 - ν j := by
  classical
  constructor
  · by_contra! h
    have hall (i : Fin N) : e i ≤ L - ν i := by
      by_contra! hi
      have hE := occupied_le_first_empty he hmin j i hi
      omega
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hall i)
    change (∑ i, e i) ≤ levelsBelow ν L at this
    omega
  · by_contra! h
    have hall (i : Fin N) : L+1 - ν i ≤ e i := by
      by_contra! hi
      have hE := occupied_le_first_empty he hmin i j h
      omega
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hall i)
      ⟨j, Finset.mem_univ _, h⟩
    change levelsBelow ν (L+1) < (∑ i, e i) at hh
    omega

/-- The poles at zero are exactly pairs consisting of a filled last-shell
site and a first empty site at the same level. -/
private theorem zero_gap_count {N n : ℕ} {ν e : Fin N → ℕ} {L : ℕ} (he : ∑ j, e j = n)
    (hfill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L+1 - ν j) :
    (∑ i, ∑ j ∈ Finset.univ.erase i,
      ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card) =
    (n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L)) := by
  classical
  let filled (j : Fin N) := ν j ≤ L ∧ e j = L+1 - ν j
  let empty (i : Fin N) := ν i ≤ L ∧ e i = L - ν i
  let f (j : Fin N) : ℕ := if filled j then 1 else 0
  let g (i : Fin N) : ℕ := if empty i then 1 else 0
  have occ (j : Fin N) : e j = (L - ν j) + f j := by
    have h := hfill j
    dsimp [f, filled]
    split <;> omega
  have onShell (j : Fin N) : f j + g j = if ν j ≤ L then 1 else 0 := by
    have h := hfill j
    dsimp [f, g, filled, empty]
    split_ifs <;> omega
  have hf : ∑ j, f j = n - levelsBelow ν L := by
    have hn : (∑ j, e j) = (∑ j, (L - ν j)) + ∑ j, f j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => occ j)
    change (∑ j, e j) = levelsBelow ν L + ∑ j, f j at hn
    omega
  have hg : ∑ j, g j = shellSize ν L - (n - levelsBelow ν L) := by
    have hsum : (∑ j, f j) + (∑ j, g j) = shellSize ν L := by
      rw [← Finset.sum_add_distrib]
      simp_rw [onShell]
      simp [shellSize]
    omega
  have diag (i : Fin N) : g i * f i = 0 := by
    dsimp [g, f, empty, filled]
    split_ifs <;> omega
  have charGap (i j : Fin N) (l : ℕ) (hl : l < e j) :
      ν i + e i = ν j + l ↔ empty i ∧ filled j ∧ l = L - ν j := by
    have hi := hfill i
    have hj := hfill j
    dsimp [empty, filled]
    omega
  have perPair (i j : Fin N) :
      ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card = g i * f j := by
    by_cases hi : empty i <;> by_cases hj : filled j
    · have hsite : L - ν j < e j := by dsimp [filled] at hj; omega
      have hset : ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)) = {L - ν j} := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hl, h⟩
          exact ((charGap i j l hl).mp h).2.2
        · rintro rfl
          exact ⟨hsite, (charGap i j _ hsite).mpr ⟨hi, hj, rfl⟩⟩
      simp [hset, f, g, hi, hj]
    all_goals
      have hset : ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨hr, h⟩ := Finset.mem_filter.mp hl
        obtain ⟨hi', hj', _⟩ := (charGap i j l (Finset.mem_range.mp hr)).mp h
        contradiction
      simp [hset, f, g, hi, hj]
  simp_rw [perPair]
  have hr (i : Fin N) : ∑ j ∈ Finset.univ.erase i, g i * f j = g i * ∑ j, f j := by
    rw [Finset.mul_sum]
    have h := Finset.sum_erase_add (Finset.univ : Finset (Fin N)) (fun j => g i * f j) (Finset.mem_univ i)
    simpa [diag i] using h
  simp_rw [hr]
  rw [← Finset.sum_mul, hf, hg, mul_comm]

/-- The number of nonsingular factors on the boundary gives a strictly positive
coefficient in Tian's normalization for every minimizing occupation. -/
private theorem coefficient_pos {N n : ℕ} {ν e : Fin N → ℕ} (he : ∑ j, e j = n)
    (hmin : ∀ e' : Fin N → ℕ, (∑ j, e' j) = n → occupationCost n ν e ≤ occupationCost n ν e')
    (C μ h : ℕ) : 0 < shellVolume μ h * realParticleConstant n C ν e := by
  classical
  have sf (v : ℕ) : 0 < gammaSuperfactorial v := by
    apply Finset.prod_pos
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).1
    have hkpos : 0 < k := by omega
    exact Real.Gamma_pos_of_pos (by positivity)
  have hs : 0 < shellVolume μ h := by
    apply Finset.prod_pos
    intro s _
    exact div_pos (by exact_mod_cast Nat.factorial_pos s)
      (by exact_mod_cast Nat.factorial_pos (μ-1-s))
  apply mul_pos hs
  unfold realParticleConstant
  apply mul_pos
  · apply mul_pos
    · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.Gamma_pos_of_pos (by positivity))
    · exact div_pos (Finset.prod_pos fun j _ => sf (e j)) (sf n)
  · apply div_pos
    · apply Finset.prod_pos
      intro i _
      apply Finset.prod_pos
      intro j _
      apply Finset.prod_pos
      intro l hl
      obtain ⟨hl', hne⟩ := Finset.mem_filter.mp hl
      have hgap := lt_of_le_of_ne (occupied_le_first_empty he hmin i j (Finset.mem_range.mp hl')) (Ne.symm hne)
      apply Real.Gamma_pos_of_pos
      have hcast : (ν j : ℝ) + (l : ℝ) < (ν i : ℝ) + (e i : ℝ) := by exact_mod_cast hgap
      push_cast
      linarith
    · apply Finset.prod_pos
      intro j _
      apply Finset.prod_pos
      intro u hu
      have hu' := (Finset.mem_Icc.mp hu).1
      have hup : 0 < u := by omega
      apply Real.Gamma_pos_of_pos
      positivity

-- The following single-factor Laplace calculation is by perturbedmuffin, PR #142127.
private theorem one_factor_squaredFrobenius (d : Fin 2 → ℕ) (x : MatrixEntry d → ℝ) :
    squaredFrobenius x = ∑ k : MatrixEntry d, x k ^ 2 := by
  have h (i : Fin (d 1)) (k : Fin (d 0)) :
      prefixProduct x 1 le_rfl i k = x ⟨0, (i, k)⟩ := by
    change (∑ z : Fin (d 0), x ⟨0, (i, z)⟩ * (if z.val = k.val then 1 else 0)) = _
    simp [mul_ite, Fin.val_inj]
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fintype.sum_prod_type]
  unfold squaredFrobenius
  simp_rw [h]
  rfl

private theorem one_factor_constant (d : Fin 2 → ℕ) (m : Fin 2)
    (hd : ∀ i, 0 < d i) (hm : ∀ i, d m ≤ d i)
    (e : Fin 1 → ℕ) (he : ∑ j, e j = d m)
    (L : ℕ)
    (hL₁ : levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) L < d m)
    (hL₂ : d m ≤ levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) (L + 1)) :
    let n := d m
    let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    C = d 0 * d 1 ∧ q = 0 ∧
      shellVolume μ h * realParticleConstant n C ν e =
        (2 : ℝ) ^ (-(d 0 * d 1 : ℕ) / 2 : ℝ) /
          Real.Gamma ((d 0 * d 1 : ℕ) / 2 + 1 : ℝ) := by
  classical
  let n := d m
  let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
  let C := occupationCost n ν e
  let μ := shellSize ν L
  let h := n - levelsBelow ν L
  have hnp : 0 < n := hd m
  have he0 : e 0 = n := by simpa only [Fin.sum_univ_one] using he
  have hC₀ : C = n * (n + ν 0) := by
    dsimp [C, occupationCost]
    rw [Fin.sum_univ_one, he0, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_range_id]
    have hn : n * (n + 1) = n * (n - 1) + 2 * n := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hnp.ne'
      rw [hk, Nat.succ_sub_one]
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hn, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    have hdvd : 2 ∣ n * (n - 1) := Nat.two_dvd_mul_sub_one n
    have hdiv := Nat.div_mul_cancel hdvd
    have hh : n * (n - 1) + n = n * n := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hsum : n * (n - 1) / 2 + n * (n - 1) / 2 = n * (n - 1) := by omega
    calc
      _ = (n * (n - 1) / 2 + n * (n - 1) / 2) + n + n * ν 0 := by
        change n * (n - 1) / 2 + n + (n * ν 0 + n * (n - 1) / 2) = _
        ac_rfl
      _ = n * n + n * ν 0 := by rw [hsum, hh]
      _ = _ := by rw [Nat.mul_add]
  have hC : C = d 0 * d 1 := by
    rw [hC₀]
    have hν : n + ν 0 = d (m.succAbove 0) := Nat.add_sub_of_le (hm _)
    rw [hν]
    fin_cases m
    · rfl
    · exact Nat.mul_comm _ _
  have hl₁ : L - ν 0 < n := by simpa [levelsBelow, ν, n, Fin.sum_univ_one] using hL₁
  have hl₂ : n ≤ L + 1 - ν 0 := by simpa [levelsBelow, ν, n, Fin.sum_univ_one] using hL₂
  have hνL : ν 0 ≤ L := by omega
  have hμ : μ = 1 := by
    simp [μ, shellSize, Subsingleton.eq_zero (α := Fin 1), hνL]
  have hh : h = 1 := by
    change n - levelsBelow ν L = 1
    rw [levelsBelow, Fin.sum_univ_one]
    omega
  change C = _ ∧ h * (μ - h) = 0 ∧
    shellVolume μ h * realParticleConstant n C ν e = _
  refine ⟨hC, by simp [hh, hμ], ?_⟩
  have hGamma : gammaSuperfactorial n ≠ 0 := by
    unfold gammaSuperfactorial
    refine Finset.prod_ne_zero_iff.2 fun t ht ↦ (Real.Gamma_pos_of_pos ?_).ne'
    have ht' : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    positivity
  rw [hh, hμ, hC]
  simp [shellVolume, realParticleConstant, he0, hGamma]

private theorem scalar_gaussian_laplace (t : ℝ) (ht : 0 ≤ t) :
    (∫ x : ℝ, Real.exp (-t * x ^ 2) ∂gaussianReal 0 1) =
      Real.sqrt (2 * t + 1)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have hfun : (fun x : ℝ ↦ gaussianPDFReal 0 1 x • Real.exp (-t * x ^ 2)) =
      fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t + 1 / 2) * x ^ 2) := by
    funext x
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have ht' : t + 1 / 2 ≠ 0 := by positivity
  have ht'' : 2 * t + 1 ≠ 0 := by positivity
  field_simp [Real.pi_ne_zero, ht', ht'']

private theorem one_factor_laplace (d : Fin 2 → ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
      ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1))) =
      Real.sqrt (2 * t + 1)⁻¹ ^ (d 0 * d 1) := by
  have hExp : (fun x ↦ Real.exp (-t * squaredFrobenius (d := d) x)) =
      fun x ↦ ∏ k : MatrixEntry d, Real.exp (-t * x k ^ 2) := by
    funext x
    rw [one_factor_squaredFrobenius, ← Real.exp_sum, Finset.mul_sum]
  rw [hExp, integral_fintype_prod_eq_pow (ι := MatrixEntry d) (μ := gaussianReal 0 1)
    (fun x : ℝ ↦ Real.exp (-t * x ^ 2)), scalar_gaussian_laplace t ht]
  have hcard : Fintype.card (MatrixEntry d) = d 0 * d 1 := by
    simp [Fintype.card_sigma, Nat.mul_comm]
  rw [hcard]

private theorem one_factor_laplace_limit (d : Fin 2 → ℕ) :
    let α : ℝ := (d 0 * d 1 : ℕ) / 2
    Tendsto (fun t : ℝ ↦ t ^ α * ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
      ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1)))
      atTop (𝓝 ((2 : ℝ) ^ (-α))) := by
  let α : ℝ := (d 0 * d 1 : ℕ) / 2
  change Tendsto _ atTop (𝓝 ((2 : ℝ) ^ (-α)))
  have hbase : Tendsto (fun t : ℝ ↦ 2 + t⁻¹) atTop (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_inv_atTop_zero
  apply (hbase.rpow_const (p := -α) (Or.inl (by norm_num))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [one_factor_laplace d t ht.le]
  have heq : 2 + t⁻¹ = (2 * t + 1) / t := by field_simp
  rw [heq, Real.div_rpow (by linarith : 0 ≤ 2 * t + 1) ht.le,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
    ← Real.rpow_neg_eq_inv_rpow]
  have ha : -((1 / 2 : ℝ) * (↑(d 0 * d 1) : ℝ)) = -α := by dsimp [α]; ring
  rw [ha, Real.rpow_neg ht.le]
  field_simp [show t ^ α ≠ 0 by positivity]
  rfl

private theorem one_factor_normalized_laplace (d : Fin 2 → ℕ) (m : Fin 2)
    (hd : ∀ i, 0 < d i) (hm : ∀ i, d m ≤ d i)
    (e : Fin 1 → ℕ) (he : ∑ j, e j = d m)
    (L : ℕ)
    (hL₁ : levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) L < d m)
    (hL₂ : d m ≤ levelsBelow (fun j : Fin 1 ↦ d (m.succAbove j) - d m) (L + 1)) :
    let n := d m
    let ν : Fin 1 → ℕ := fun j ↦ d (m.succAbove j) - n
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let q := h * (μ - h)
    let α : ℝ := (C : ℝ) / 2
    Tendsto (fun t : ℝ ↦ t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-t * squaredFrobenius (d := d) x)
        ∂(Measure.pi (fun _ : MatrixEntry d => gaussianReal 0 1)))
      atTop (𝓝 (Real.Gamma (α + 1) * (shellVolume μ h * realParticleConstant n C ν e))) := by
  dsimp only
  obtain ⟨hC, hq, hconst⟩ := one_factor_constant d m hd hm e he L hL₁ hL₂
  rw [hconst, hC, hq]
  have hGamma : Real.Gamma ((d 0 * d 1 : ℕ) / 2 + 1 : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp only [pow_zero, div_one]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hGamma]
  simpa only [neg_div] using one_factor_laplace_limit d

/-- The reflection formula converts the Gamma interaction to the meromorphic tangent
formula. Mathlib's values on zero denominators agree as well. -/
private theorem pairWeight_eq (z : ℂ) :
    -z * Complex.tan (Real.pi * z) =
    (Complex.Gamma (z + 1/2) / Complex.Gamma z) *
    (Complex.Gamma (-z + 1/2) / Complex.Gamma (-z)) := by
  by_cases hz : z = 0
  · simp [hz, Complex.Gamma_zero]
  have hnum := Complex.Gamma_mul_Gamma_one_sub (z + 1/2)
  rw [show (1 : ℂ) - (z + 1/2) = -z + 1/2 by ring,
    show (Real.pi : ℂ) * (z + 1/2) = (Real.pi : ℂ)*z + (Real.pi : ℂ)/2 by ring,
    Complex.sin_add_pi_div_two] at hnum
  have hrec := Complex.Gamma_add_one (-z) (neg_ne_zero.mpr hz)
  have href := Complex.Gamma_mul_Gamma_one_sub z
  rw [show (1 : ℂ) - z = -z + 1 by ring, hrec] at href
  have hden : Complex.Gamma z * Complex.Gamma (-z) =
      ((Real.pi : ℂ) / Complex.sin (Real.pi * z)) / (-z) := by
    apply (eq_div_iff (neg_ne_zero.mpr hz)).mpr
    calc _ = Complex.Gamma z * (-z * Complex.Gamma (-z)) := by ring
         _ = _ := href
  rw [div_mul_div_comm, hnum, hden, Complex.tan_eq_sin_div_cos]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  by_cases hs : Complex.sin (Real.pi * z) = 0
  · simp [hs]
  by_cases hc : Complex.cos (Real.pi * z) = 0
  · simp [hc]
  field_simp [hc, hs, hpi, hz]

open Polynomial Matrix

/-- Translating all nodes preserves the determinant of the matrix of monic falling
factorials: its evaluation matrix is a Vandermonde times a fixed coefficient matrix. -/
private theorem translated_falling_det (h m : ℕ) :
    (Matrix.of (fun i j : Fin h => ((m + (i : ℕ)).descFactorial (j : ℕ) : ℝ))).det =
    ∏ i : Fin h, ((i : ℕ).factorial : ℝ) := by
  classical
  let C : Matrix (Fin h) (Fin h) ℝ := Matrix.of (fun k j => (descPochhammer ℝ (j:ℕ)).coeff (k:ℕ))
  let V (v : Fin h → ℝ) : Matrix (Fin h) (Fin h) ℝ :=
    Matrix.of (fun i j => (descPochhammer ℝ (j:ℕ)).eval (v i))
  have hv (v : Fin h → ℝ) : V v = Matrix.vandermonde v * C := by
    ext i j
    change (descPochhammer ℝ (j:ℕ)).eval (v i) = ∑ k : Fin h, v i ^ (k:ℕ) * (descPochhammer ℝ (j:ℕ)).coeff (k:ℕ)
    rw [Polynomial.eval_eq_sum_range' (n := h) (by simp [descPochhammer_natDegree])]
    rw [Fin.sum_univ_eq_sum_range (fun k => v i ^ k * (descPochhammer ℝ (j:ℕ)).coeff k)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let B (t : ℕ) : Matrix (Fin h) (Fin h) ℝ :=
    Matrix.of (fun i j => ((t + (i : ℕ)).descFactorial (j:ℕ) : ℝ))
  have hb (t : ℕ) : B t = V (fun i => (i:ℝ) + t) := by
    ext i j
    change ((t + (i:ℕ)).descFactorial (j:ℕ) : ℝ) = (descPochhammer ℝ (j:ℕ)).eval ((i:ℝ) + t)
    rw [show (i:ℝ) + t = ((t + (i : ℕ) : ℕ) : ℝ) by push_cast; ring, descPochhammer_eval_eq_descFactorial]
  have hd : (B m).det = (B 0).det := by
    rw [hb m, hb 0, hv, hv, Matrix.det_mul, Matrix.det_mul]
    simp
  have tri : (B 0).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change ((0 + (i:ℕ)).descFactorial (j:ℕ) : ℝ) = 0
    simp [Nat.descFactorial_of_lt hij]
  change (B m).det = _
  rw [hd, Matrix.det_of_isLowerTriangular _ tri]
  exact Finset.prod_congr rfl fun i _ => by simp [B, Nat.descFactorial_self]

/-- The confluent determinant in the coefficient of the top logarithm. A reciprocal
negative factorial is zero, including the upper-right corner when the shell is wide. -/
private theorem reciprocal_factorial_det (m h : ℕ) :
    (Matrix.of (fun i j : Fin h => if (j:ℕ) ≤ m + (i:ℕ) then
      (((m + (i:ℕ) - (j:ℕ)).factorial : ℝ))⁻¹ else 0)).det =
    shellVolume (m+h) h := by
  classical
  let B : Matrix (Fin h) (Fin h) ℝ := Matrix.of fun i j =>
    ((m + (i:ℕ)).descFactorial (j:ℕ) : ℝ)
  have hmat :
      Matrix.of (fun i j : Fin h => if (j:ℕ) ≤ m + (i:ℕ) then
        (((m+(i:ℕ)-(j:ℕ)).factorial : ℝ))⁻¹ else 0) =
      Matrix.of (fun i j : Fin h => (((m+(i:ℕ)).factorial : ℝ))⁻¹ * B i j) := by
    ext i j
    simp only [Matrix.of_apply, B]
    split_ifs with hj
    · have H := Nat.factorial_mul_descFactorial hj
      have HC : ((m+(i:ℕ)-(j:ℕ)).factorial : ℝ) *
          ((m+(i:ℕ)).descFactorial (j:ℕ) : ℝ) = ((m+(i:ℕ)).factorial : ℝ) := by exact_mod_cast H
      have p1 : ((m+(i:ℕ)).factorial : ℝ) ≠ 0 := by positivity
      have p2 : ((m+(i:ℕ)-(j:ℕ)).factorial : ℝ) ≠ 0 := by positivity
      field_simp [p1,p2]
      linarith
    · simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hj)]
  rw [hmat, Matrix.det_mul_column]
  change _ * (Matrix.of (fun i j : Fin h => ((m+(i:ℕ)).descFactorial (j:ℕ) : ℝ))).det = _
  rw [translated_falling_det, Fin.prod_univ_eq_prod_range (fun i => (((m+i).factorial:ℝ))⁻¹),
    Fin.prod_univ_eq_prod_range (fun i => (i.factorial:ℝ))]
  simp only [shellVolume, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  have hrev : (∏ s ∈ Finset.range h, ((m+h-1-s).factorial:ℝ)) =
      ∏ s ∈ Finset.range h, ((m+s).factorial:ℝ) := by
    rw [← Finset.prod_range_reflect (fun s => ((m+s).factorial:ℝ)) h]
    apply Finset.prod_congr rfl
    intro s hs
    have hh := Finset.mem_range.mp hs
    rw [show m+h-1-s = m+(h-1-s) by omega]
  rw [hrev]
  ring

/-- Within one ladder, reverse the half-integer Gamma factors. -/
private theorem own_ladder (e : ℕ) :
    (∏ k ∈ Finset.range e, Real.Gamma (((e:ℝ)-(k:ℝ))/2)) = gammaSuperfactorial e := by
  classical
  unfold gammaSuperfactorial
  apply Finset.prod_bij (fun k _ => e-k)
  · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro k hk l hl h; have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl; omega
  · intro v hv; obtain ⟨hv1,hv2⟩ := Finset.mem_Icc.mp hv
    exact ⟨e-v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk; rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hk))]

/-- Cancelling the filled Gamma factors in the spectral residue gives the constant
in Tian's original real Gaussian small-ball statement, including empty ladders. -/
private theorem particle_normalization {N n : ℕ} (ν e : Fin N → ℕ) (he : ∑ i, e i = n) (C : ℕ) :
    let scalar := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j:ℝ) + (1+k:ℕ))/2)
    let own := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j:ℝ)-(k:ℝ))/2)
    let cross := ∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)
    let Q := ∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j:ℝ) + v)/2)
    (2:ℝ) ^ (-(N:ℝ) * (C:ℝ) / 2) / Real.Gamma ((C:ℝ)/2 + 1) *
      ((scalar * own * cross) / (gammaSuperfactorial n * Q)) = realParticleConstant n C ν e := by
  classical
  dsimp only
  let F (j : Fin N) (v : ℕ) := Real.Gamma (((ν j:ℝ) + v)/2)
  have hsplit (j : Fin N) : (∏ v ∈ Finset.Icc 1 n, F j v) =
      (∏ k ∈ Finset.range (e j), F j (1+k)) * ∏ v ∈ Finset.Icc (e j+1) n, F j v := by
    have hej : e j ≤ n := by
      rw [← he]; exact Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)
    have hcut := (Finset.prod_Ico_consecutive (F j) (show 1 ≤ e j + 1 by omega)
      (show e j + 1 ≤ n+1 by omega)).symm
    rw [Finset.prod_Ico_eq_prod_range (F j) 1 (e j+1), Finset.Ico_add_one_right_eq_Icc,
      Finset.Ico_add_one_right_eq_Icc] at hcut
    simpa using hcut
  have hq : (∏ j, ∏ v ∈ Finset.Icc 1 n, F j v) =
      (∏ j, ∏ k ∈ Finset.range (e j), F j (1+k)) * ∏ j, ∏ v ∈ Finset.Icc (e j+1) n, F j v := by
    simp_rw [hsplit]; exact Finset.prod_mul_distrib
  have hs : (∏ j, ∏ k ∈ Finset.range (e j), F j (1+k)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro j _
    apply Finset.prod_ne_zero_iff.mpr; intro k _
    unfold F
    exact (Real.Gamma_pos_of_pos (by push_cast; positivity)).ne'
  dsimp only [F] at hq hs
  simp_rw [own_ladder]
  rw [hq]
  unfold realParticleConstant
  field_simp [hs]

/-- An entire ladder of pair interactions telescopes before the next residue.
The only exclusions are the explicitly cancelled Gamma factors. -/
theorem ladder_telescope (w : ℂ) (e : ℕ)
    (h : ∀ l < e, Complex.Gamma (w + (l:ℂ)/2) ≠ 0) :
    let pairWeight (z : ℂ) : ℂ := -z * Complex.tan (Real.pi*z)
    let gammaRatio (z : ℂ) : ℂ := Complex.Gamma (z+1/2) / Complex.Gamma z
    Complex.Gamma w * (∏ l ∈ Finset.range e, pairWeight (w + (l:ℂ)/2)) =
    Complex.Gamma (w + (e:ℂ)/2) * ∏ l ∈ Finset.range e, gammaRatio (-(w + (l:ℂ)/2)) := by
  let gammaRatio (z : ℂ) : ℂ := Complex.Gamma (z+1/2) / Complex.Gamma z
  let pairWeight (z : ℂ) : ℂ := -z * Complex.tan (Real.pi*z)
  change Complex.Gamma w * (∏ l ∈ Finset.range e, pairWeight (w + (l:ℂ)/2)) =
    Complex.Gamma (w + (e:ℂ)/2) * ∏ l ∈ Finset.range e, gammaRatio (-(w + (l:ℂ)/2))
  have hpair (z : ℂ) : pairWeight z = gammaRatio z * gammaRatio (-z) := pairWeight_eq z
  induction e with
  | zero => simp
  | succ e ih =>
    have hp := h e (by omega)
    have hind := ih (fun l hl => h l (by omega))
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc, hind, hpair]
    have shift : w + ((e+1 : ℕ):ℂ)/2 = w + (e:ℂ)/2 + 1/2 := by push_cast; ring
    rw [shift]
    have hc : Complex.Gamma (w + (e:ℂ)/2) * gammaRatio (w + (e:ℂ)/2) =
        Complex.Gamma (w + (e:ℂ)/2 + 1/2) := by
      unfold gammaRatio
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ hp)
    rw [← hc]
    ac_rfl

/-- The contribution of the previous particles of the same ladder at its next pole.
All arguments are positive half-integers. -/
theorem own_residue (e : ℕ) :
    (∏ k ∈ Finset.range e,
      Real.Gamma ((((e:ℝ)-(k:ℝ))/2) + 1/2) / Real.Gamma (((e:ℝ)-(k:ℝ))/2)) =
      Real.Gamma (((e:ℝ)+1)/2) / Real.Gamma (1/2) := by
  classical
  let F (v : ℕ) := Real.Gamma ((v:ℝ)/2)
  have hF {v : ℕ} (hv : 0 < v) : F v ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hrev :
      (∏ k ∈ Finset.range e,
        Real.Gamma ((((e:ℝ)-(k:ℝ))/2) + 1/2) / Real.Gamma (((e:ℝ)-(k:ℝ))/2)) =
        ∏ j ∈ Finset.range e, F (j+2) / F (j+1) := by
    apply Finset.prod_bij (fun k _ => e-1-k)
    · intro k hk; have := Finset.mem_range.mp hk; exact Finset.mem_range.mpr (by omega)
    · intro k hk l hl h; have := Finset.mem_range.mp hk; have := Finset.mem_range.mp hl; omega
    · intro j hj; have := Finset.mem_range.mp hj
      exact ⟨e-1-j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      have hh := Finset.mem_range.mp hk
      have hu : e - 1 - k + 2 = (e-k)+1 := by omega
      have hv : e - 1 - k + 1 = e-k := by omega
      rw [hu,hv]
      simp only [F, Nat.cast_add, Nat.cast_one, Nat.cast_sub hh.le]
      congr 2; ring
  have htel (m : ℕ) : (∏ j ∈ Finset.range m, F (j+2)/F (j+1)) = F (m+1)/F 1 := by
    induction m with
    | zero => simp [hF (show 0 < 1 by decide)]
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      have hp := hF (show 0 < m+1 by omega)
      field_simp [hp]
  rw [hrev,htel]
  simp [F]
/-- The leading coefficient of a Gamma factor when two distinct shape slopes meet. -/
theorem scaled_gamma_residue {b : ℂ} (hb : b ≠ 0) :
    Filter.Tendsto (fun u : ℂ => u * Complex.Gamma (u * b)) (𝓝[≠] 0) (𝓝 b⁻¹) := by
  have hscale : Filter.Tendsto (fun u : ℂ => u*b) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, eventually_of_mem self_mem_nhdsWithin (fun u hu => ?_)⟩
    · simpa using ((continuous_id.mul continuous_const).continuousAt (x := (0:ℂ))).tendsto.mono_left
        nhdsWithin_le_nhds (f := fun u : ℂ => u*b)
    · exact mul_ne_zero hu hb
  have h := (Complex.tendsto_self_mul_Gamma_nhds_zero.comp hscale).div_const b
  simp only [Function.comp_apply, one_div] at h
  apply h.congr'
  filter_upwards with u
  field_simp [hb]

/-- The meromorphic coefficient for a collision of any finite number of shapes. The
regular Gamma factors may move as well. A continuous prefactor includes the inverse
Wishart normalizations. The formula includes empty sets and the exponent zero. -/
theorem gamma_collision_coefficient {ι κ : Type*} (holes : Finset ι) (regular : Finset κ)
    (slope : ι → ℂ) (gap direction : κ → ℂ) (A : ℂ → ℂ)
    (hs : ∀ i ∈ holes, slope i ≠ 0)
    (hg : ∀ j ∈ regular, ∀ k : ℕ, gap j ≠ -(k:ℂ)) (hA : ContinuousAt A 0) :
    Filter.Tendsto (fun u : ℂ => u ^ holes.card *
      (A u * (∏ i ∈ holes, Complex.Gamma (u * slope i)) *
       ∏ j ∈ regular, Complex.Gamma (gap j + u * direction j)))
      (𝓝[≠] 0) (𝓝 (A 0 * (∏ i ∈ holes, (slope i)⁻¹) *
       ∏ j ∈ regular, Complex.Gamma (gap j))) := by
  have hsing := tendsto_finsetProd holes (fun i hi => scaled_gamma_residue (hs i hi))
  have hreg := tendsto_finsetProd regular (f := fun j (u : ℂ) => Complex.Gamma (gap j + u * direction j))
    (x := 𝓝[≠] 0) (a := fun j => Complex.Gamma (gap j)) (fun j hj => by
      have ha : ContinuousAt (fun u : ℂ => gap j + u * direction j) 0 := by fun_prop
      have hc := (Complex.continuousAt_Gamma (gap j) (hg j hj)).tendsto
      apply hc.comp
      simpa using ha.tendsto.mono_left nhdsWithin_le_nhds)
  apply (((hA.tendsto.mono_left nhdsWithin_le_nhds).mul hsing).mul hreg).congr'
  filter_upwards with u
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- The actual simple pole at the first unfilled site of an isolated ladder.
The limit is taken in the complex plane, in any punctured direction. -/
theorem next_ladder_residue (e : ℕ) :
    let gammaRatio (z : ℂ) : ℂ := Complex.Gamma (z+1/2) / Complex.Gamma z
    Tendsto (fun u : ℂ => u * (Complex.Gamma u * ∏ k ∈ Finset.range e,
       gammaRatio ((((e:ℝ)-(k:ℝ))/2 : ℝ) - u))) (𝓝[≠] 0)
      (𝓝 ((Real.Gamma (((e:ℝ)+1)/2) / Real.Gamma (1/2) : ℝ) : ℂ)) := by
  let gammaRatio (z : ℂ) : ℂ := Complex.Gamma (z+1/2) / Complex.Gamma z
  change Tendsto (fun u : ℂ => u * (Complex.Gamma u * ∏ k ∈ Finset.range e,
       gammaRatio ((((e:ℝ)-(k:ℝ))/2 : ℝ) - u))) (𝓝[≠] 0)
      (𝓝 ((Real.Gamma (((e:ℝ)+1)/2) / Real.Gamma (1/2) : ℝ) : ℂ))
  let g (k : ℕ) : ℝ := ((e:ℝ)-(k:ℝ))/2
  have hgamma (x : ℝ) (hx : 0 < x) : ContinuousAt Complex.Gamma (x:ℂ) := by
    apply Complex.continuousAt_Gamma
    intro m h
    have h' := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at h'
    have hm : 0 ≤ (m:ℝ) := by positivity
    linarith
  have hr (k : ℕ) (hk : k ∈ Finset.range e) :
      Tendsto (fun u : ℂ => gammaRatio ((g k : ℂ) - u)) (𝓝[≠] 0)
        (𝓝 ((Real.Gamma (g k + 1/2) / Real.Gamma (g k) : ℝ) : ℂ)) := by
    have hk' : (k:ℝ) < (e:ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    have hp : 0 < g k := by dsimp [g]; linarith
    have hn := (hgamma (g k + 1/2) (by linarith)).tendsto
    have hd := (hgamma (g k) hp).tendsto
    have ht : Tendsto (fun u : ℂ => (g k:ℂ)-u) (𝓝[≠] 0) (𝓝 (g k:ℂ)) := by
      have hh : ContinuousAt (fun u : ℂ => (g k:ℂ)-u) 0 := by fun_prop
      simpa using hh.tendsto.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun u : ℂ => Complex.Gamma ((g k : ℂ)-u+1/2)) (𝓝[≠] 0)
        (𝓝 (Complex.Gamma ((g k + 1/2 : ℝ) : ℂ))) :=
      hn.comp (by simpa using ht.add_const (1/2:ℂ))
    have hden := hd.comp ht
    have hNZ := Complex.Gamma_ne_zero_of_re_pos (s := (g k : ℂ)) (by simpa using hp)
    have hh := hnum.div hden hNZ
    rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal] at hh
    rw [← Complex.ofReal_div] at hh
    apply hh.congr'
    filter_upwards with u
    simp only [gammaRatio, Function.comp_apply, Pi.div_apply]
  have H := Complex.tendsto_self_mul_Gamma_nhds_zero.mul (tendsto_finsetProd (Finset.range e) hr)
  rw [← own_residue e]
  simpa only [g, mul_assoc, one_mul, Complex.ofReal_prod] using H

/-- Every translated Gamma factor is nonzero in a sufficiently small punctured disk.
Its totalized zeros can only be translates of the nonpositive integers. -/
private theorem gamma_shift_nonzero (z : ℂ) :
    ∀ᶠ u : ℂ in 𝓝[≠] 0, Complex.Gamma (u+z) ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_nat_gt (1-z.re)
  have havoid (v : ℂ) : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ v := by
    by_cases hv : v = 0
    · subst v; exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin (Ne.symm hv)
  have hsmall : ∀ᶠ u : ℂ in 𝓝[≠] 0, -1 < u.re := by
    have hr : Tendsto Complex.re (𝓝[≠] 0) (𝓝 (0:ℝ)) :=
      Complex.continuous_re.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact hr.eventually (lt_mem_nhds (by norm_num))
  have hfin : ∀ᶠ u : ℂ in 𝓝[≠] 0, ∀ k ∈ Finset.range M, u ≠ -(k:ℂ)-z :=
    (eventually_all_finset _).mpr (fun k _ => havoid (-(k:ℂ)-z))
  filter_upwards [hsmall,hfin] with u hu havoid'
  refine Complex.Gamma_ne_zero (fun k hk => ?_)
  have hR := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.neg_re, Complex.natCast_re] at hR
  have hk' : k < M := by
    exact_mod_cast (show (k:ℝ)<(M:ℝ) by linarith)
  exact havoid' k (Finset.mem_range.mpr hk') ((eq_sub_iff_add_eq).mpr hk)

/-- Residue of the original tangent interaction at the next half-integer site,
before Gamma telescoping. This applies for any number of previous sites. -/
theorem unshifted_ladder_residue (e : ℕ) :
    let pairWeight (z : ℂ) : ℂ := -z * Complex.tan (Real.pi*z)
    Tendsto (fun u : ℂ => u * (Complex.Gamma (u-(e:ℂ)/2) *
      ∏ k ∈ Finset.range e, pairWeight (u-(e:ℂ)/2+(k:ℂ)/2))) (𝓝[≠] 0)
      (𝓝 ((Real.Gamma (((e:ℝ)+1)/2) / Real.Gamma (1/2) : ℝ) : ℂ)) := by
  let pairWeight (z : ℂ) : ℂ := -z * Complex.tan (Real.pi*z)
  change Tendsto (fun u : ℂ => u * (Complex.Gamma (u-(e:ℂ)/2) *
      ∏ k ∈ Finset.range e, pairWeight (u-(e:ℂ)/2+(k:ℂ)/2))) (𝓝[≠] 0)
      (𝓝 ((Real.Gamma (((e:ℝ)+1)/2) / Real.Gamma (1/2) : ℝ) : ℂ))
  have hall : ∀ᶠ u : ℂ in 𝓝[≠] 0, ∀ k ∈ Finset.range e,
      Complex.Gamma (u + (-(e:ℂ)/2+(k:ℂ)/2)) ≠ 0 :=
    (eventually_all_finset _).mpr (fun k _ => gamma_shift_nonzero _)
  apply (next_ladder_residue e).congr'
  filter_upwards [hall] with u hu
  have hl := ladder_telescope (u-(e:ℂ)/2) e (fun k hk => by
    rw [show u-(e:ℂ)/2+(k:ℂ)/2 = u + (-(e:ℂ)/2+(k:ℂ)/2) by ring]
    exact hu k (Finset.mem_range.mpr hk))
  dsimp only at hl
  rw [show u - (e:ℂ)/2 + (e:ℂ)/2 = u by ring] at hl
  have hshift (k : ℕ) : -(u-(e:ℂ)/2+(k:ℂ)/2) = ((((e:ℝ)-(k:ℝ))/2 : ℝ) : ℂ) - u := by
    push_cast; ring
  conv_rhs at hl => simp only [hshift]
  exact congrArg (fun v : ℂ => u*v) hl.symm

section ShapePerturbation

open Complex Metric
open scoped Interval

/-- A contour error uniform on the perturbation circle has the same bound at the
unperturbed shape after taking the constant Laurent coefficient of the approximation. -/
theorem constant_coefficient_error {r C : ℝ} (hr : 0 < r) (F A : ℂ → ℂ)
    (hF : DiffContOnCl ℂ F (ball 0 r)) (hA : CircleIntegrable A 0 r)
    (he : ∀ z ∈ sphere (0:ℂ) r, ‖F z - A z‖ ≤ C) :
    ‖F 0 - Real.circleAverage A 0 r‖ ≤ C := by
  have hmean : Real.circleAverage F 0 r = F 0 :=
    (show DiffContOnCl ℂ F (ball 0 |r|) by rwa [abs_of_pos hr]).circleAverage
  have hi : CircleIntegrable F 0 r :=
    (hF.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable hr.le
  rw [← hmean, ← Real.circleAverage_sub hi hA, Real.circleAverage_def, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := fun θ => (F - A) (circleMap 0 r θ)) (C := C) (fun θ _ =>
      he _ (circleMap_mem_sphere _ hr.le _))
  rw [sub_zero, abs_of_pos Real.two_pi_pos] at hb
  calc _ ≤ (2*Real.pi)⁻¹ * (C*(2*Real.pi)) := mul_le_mul_of_nonneg_left hb (by positivity)
       _ = _ := by field_simp

/-- For any prescribed error tending to zero, the constant Laurent coefficients
and the unperturbed transforms have the same asymptotic limit. -/
theorem transfer_center_limit {r : ℝ} (hr : 0 < r) {F A : ℝ → ℂ → ℂ} {δ : ℝ → ℝ} {K : ℂ}
    (hd : Tendsto δ atTop (𝓝 0)) (hlim : Tendsto (fun t => Real.circleAverage (A t) 0 r) atTop (𝓝 K))
    (h : ∀ᶠ t in atTop, DiffContOnCl ℂ (F t) (ball 0 r) ∧ CircleIntegrable (A t) 0 r ∧
      ∀ z ∈ sphere (0:ℂ) r, ‖F t z - A t z‖ ≤ δ t) :
    Tendsto (fun t => F t 0) atTop (𝓝 K) := by
  have herr : Tendsto (fun t => F t 0 - Real.circleAverage (A t) 0 r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hd
    filter_upwards [h] with t ht
    exact constant_coefficient_error hr _ _ ht.1 ht.2.1 ht.2.2
  simpa using herr.add hlim

end ShapePerturbation

/-- Spherical inversion for the radial product of the Wishart factors.
The ordinate of each contour ranges over the entire real line. -/
def H1 : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (d : Fin (N+1) → ℕ) (_hd : ∀ i, 0 < d i)
    (m : Fin (N+1)) (_hm : ∀ i, d m ≤ d i) (t : ℝ) (_ht : 0 < t),
    let n := d m
    let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
    (∫ v, Real.exp (-t * squaredFrobenius (d := d) v)
      ∂(Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1))) =
    let x := (2 : ℝ)^N * t
    let z (w : Fin n → ℝ) (i : Fin n) : ℂ := 1/8 + Complex.I * (w i : ℂ)
    let integrand (w : Fin n → ℝ) : ℂ :=
      (∏ i, (x : ℂ) ^ z w i * Complex.Gamma (1/2-z w i) *
        ∏ j, Complex.Gamma ((ν j : ℂ)/2 + z w i)) *
      ∏ i, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
        (Complex.Gamma ((z w i - z w k) + 1/2) / Complex.Gamma (z w i - z w k)) *
        (Complex.Gamma (-(z w i - z w k) + 1/2) / Complex.Gamma (-(z w i - z w k)))
    Real.Gamma (1/2)^n / ((n.factorial : ℝ) * gammaSuperfactorial n) *
      x ^ (-((n : ℝ) * (n+1) / 4)) /
      ((∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j : ℝ) + v) / 2)) * (2*Real.pi)^n) *
      (∫ w, integrand w).re

/-- The leading term after the contours cross the lowest occupied shell.
Only occupations filling every site below the cutoff occur. -/
def H2 : Prop :=
  ∀ (N n : ℕ) (_hN : 2 ≤ N) (_hn : 0 < n) (ν e : Fin N → ℕ) (L : ℕ) (_he : ∑ j, e j = n)
    (_hlo : levelsBelow ν L < n) (_hhi : n ≤ levelsBelow ν (L+1))
    (_fill : ∀ j, L - ν j ≤ e j ∧ e j ≤ L+1 - ν j),
    let C := occupationCost n ν e
    let μ := shellSize ν L
    let h := n - levelsBelow ν L
    let m := μ-h
    let D := (Matrix.of (fun i j : Fin h => if (j:ℕ) ≤ m + (i:ℕ) then
      (((m + (i:ℕ) - (j:ℕ)).factorial : ℝ))⁻¹ else 0)).det
    let a : ℝ := (C : ℝ)/2
    let Z := ∑ i, ∑ j ∈ Finset.univ.erase i,
      ((Finset.range (e j)).filter (fun l => ν i + e i = ν j + l)).card
    let scalar := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j:ℝ) + (1+k:ℕ))/2)
    let own := ∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j:ℝ)-(k:ℝ))/2)
    let cross := ∏ i, ∏ j ∈ Finset.univ.erase i,
      ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
        Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)
    let Q := ∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j:ℝ) + v)/2)
    let B (x : ℝ) : ℝ :=
      let z (w : Fin n → ℝ) (i : Fin n) : ℂ := 1/8 + Complex.I * (w i : ℂ)
      let integrand (w : Fin n → ℝ) : ℂ :=
        (∏ i, (x : ℂ) ^ z w i * Complex.Gamma (1/2-z w i) *
          ∏ j, Complex.Gamma ((ν j : ℂ)/2 + z w i)) *
        ∏ i, ∏ k ∈ Finset.univ.filter (fun k : Fin n => i < k),
          -(z w i - z w k) * Complex.tan ((Real.pi : ℂ) * (z w i - z w k))
      Real.Gamma (1/2)^n / ((n.factorial : ℝ) * gammaSuperfactorial n) *
        x ^ (-((n : ℝ) * (n+1) / 4)) /
        ((∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j : ℝ) + v) / 2)) * (2*Real.pi)^n) *
        (∫ w, integrand w).re
    Tendsto (fun x : ℝ => x ^ a / (Real.log x) ^ Z * B x) atTop
      (𝓝 (D * ((scalar * own * cross) / (gammaSuperfactorial n * Q))))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_22414.main := by
  intro hidentity hasymp N hN d hd m hm e he hmin L hlo hhi
  let n := d m
  let ν : Fin N → ℕ := fun j => d (m.succAbove j) - n
  let C := occupationCost n ν e
  let a : ℝ := (C : ℝ)/2
  let P := Measure.pi (fun _ : MatrixEntry d => ProbabilityTheory.gaussianReal 0 1)
  have hpre (k : ℕ) (hk : k ≤ N) (i : Fin (d ⟨k, Nat.lt_succ_of_le hk⟩)) (l : Fin (d 0)) :
      Measurable (fun x : MatrixEntry d → ℝ => prefixProduct x k hk i l) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      simp only [prefixProduct]
      exact Finset.measurable_sum _ (fun j _ => (measurable_pi_apply _).mul (ih _ j))
  have hmeas : Measurable (squaredFrobenius (d := d)) := by
    unfold squaredFrobenius
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => (hpre N le_rfl i j).pow_const _
  have hnn (v : MatrixEntry d → ℝ) : 0 ≤ squaredFrobenius v := by
    unfold squaredFrobenius
    positivity
  have hpos : 0 < a := by
    have hn : 0 < n := hd m
    have hmul := Nat.mul_le_mul (show 1 ≤ n by omega) (show 2 ≤ n+1 by omega)
    have : 0 < C := by dsimp [C,occupationCost]; omega
    dsimp [a]
    positivity
  have hfill (j : Fin N) := cutoff_occupation (ν := ν) he hmin hlo hhi j
  apply karamata P hmeas hnn hpos
  by_cases hone : N = 1
  · subst N
    exact one_factor_normalized_laplace d m hd hm e he L hlo hhi
  have hN2 : 2 ≤ N := by omega
  have hb := hasymp N n hN2 (hd m) ν e L he hlo hhi hfill
  have hz := zero_gap_count (ν := ν) (L := L) he hfill
  have hlevel : levelsBelow ν (L+1) = levelsBelow ν L + shellSize ν L := by
    unfold levelsBelow
    have hpart (j : Fin N) : L+1-ν j = L-ν j + (if ν j ≤ L then 1 else 0) := by
      split <;> omega
    simp_rw [hpart]
    simp [Finset.sum_add_distrib, shellSize]
  have hh : n - levelsBelow ν L ≤ shellSize ν L := by
    change n ≤ levelsBelow ν (L+1) at hhi
    omega
  have hdet := reciprocal_factorial_det (shellSize ν L - (n - levelsBelow ν L)) (n - levelsBelow ν L)
  rw [Nat.sub_add_cancel hh] at hdet
  dsimp only at hb
  rw [hz, hdet] at hb
  let Dstar : ℝ := (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((ν j:ℝ) + (1+k:ℕ))/2)) *
    (∏ j, ∏ k ∈ Finset.range (e j), Real.Gamma (((e j:ℝ)-(k:ℝ))/2)) *
    (∏ i, ∏ j ∈ Finset.univ.erase i, ∏ l ∈ (Finset.range (e j)).filter (fun l => ν i + e i ≠ ν j + l),
      Real.Gamma (((ν i + e i : ℕ) - (ν j + l : ℝ)) / 2)) /
    (gammaSuperfactorial n * ∏ j, ∏ v ∈ Finset.Icc 1 n, Real.Gamma (((ν j:ℝ) + v)/2))
  have hnorm := particle_normalization ν e he C
  change 2 ^ (-(N:ℝ) * (C:ℝ)/2) / Real.Gamma (a+1) * Dstar = realParticleConstant n C ν e at hnorm
  have hpow : (2:ℝ) ^ (-(N:ℝ) * (C:ℝ)/2) = (((2:ℝ)^N)^a)⁻¹ := by
    rw [show -(N:ℝ)*(C:ℝ)/2 = -((N:ℝ)*a) by dsimp [a]; ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast_mul (by norm_num)]
  rw [hpow] at hnorm
  let D := shellVolume (shellSize ν L) (n-levelsBelow ν L)
  have hG : Real.Gamma (a+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hK : D * Dstar / (((2:ℝ)^N)^a) = Real.Gamma (a+1) * (D * realParticleConstant n C ν e) := by
    rw [← hnorm]; field_simp [hG]
  have hf := laplace_scale (c := (2:ℝ)^N) (by positivity) hb
  change Tendsto _ _ (𝓝 (D * Dstar / (((2:ℝ)^N)^a))) at hf
  rw [hK] at hf
  apply hf.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hid := hidentity N hN2 d hd m hm t ht
  dsimp only at hid
  simp_rw [← pairWeight_eq] at hid
  exact congrArg (fun z : ℝ => t ^ a / (Real.log t) ^
    ((n - levelsBelow ν L) * (shellSize ν L - (n - levelsBelow ν L))) * z)
    hid.symm

end OMA.R_arxiv_2611_22414_R2
