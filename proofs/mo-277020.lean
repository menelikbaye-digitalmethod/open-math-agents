import OMAStatements.S_mo_277020

/-!
Proof of MathOverflow #277020 (Expectation involving maximum of Gaussian variables).

We prove 1D Stein's lemma (`stein_1d`) for `gaussianReal 0 1` by integration by parts on `[-R, R]`
and taking `R → ∞`. Applying this coordinatewise via `map_pi_eq_stdGaussian` and
`measurePreserving_piFinSuccAbove` to the log-sum-exp approximation
`lse α W x = α⁻¹ * log (∑ i, exp (α * ⟪W i, x⟫))` gives
`E[lse α W X • X] = ∑ j, E[w_{α, j}(X)] • W j`.
Passing to the limit `α = n + 1 → ∞` via dominated convergence (`tendsto_integral_of_dominated_convergence`),
the left-hand side converges to `E[(max_i ⟪W i, X⟫) • X]` (since `0 ≤ lse α W x - Y x ≤ log k / α`),
while on the right-hand side each tie hyperplane `{x | ⟪W i - W j, x⟫ = 0}` (`i ≠ j`) has
`stdGaussian`-measure `0` (via `nullSingletonClass_gaussianReal`), so `w_{n+1, j}(x)` converges
almost everywhere to the indicator of `{x | ∀ i ≠ j, ⟪W i, x⟫ < ⟪W j, x⟫}`.
-/

namespace OMA.MO277020Proof

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

lemma abs_sub_le_of_deriv_le {g g' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hB : ∀ t, |g' t| ≤ B) (t : ℝ) :
    |g t - g 0| ≤ B * |t| := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hcont : ContinuousOn g (Set.Icc t 0) :=
      fun x _ => (hg x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' ht hcont (fun x _ => hg x)
    have hslope : g t - g 0 = g' c * (t - 0) := by
      have hne : (0 : ℝ) - t ≠ 0 := by linarith
      have h0 : g 0 - g t = g' c * (0 - t) := by rw [hc, div_mul_cancel₀ _ hne]
      linarith
    rw [hslope, abs_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (hB c) (abs_nonneg t)
  · simp
  · have hcont : ContinuousOn g (Set.Icc 0 t) :=
      fun x _ => (hg x).continuousAt.continuousWithinAt
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g g' ht hcont (fun x _ => hg x)
    have hslope : g t - g 0 = g' c * (t - 0) := by
      have hne : t - (0 : ℝ) ≠ 0 := by linarith
      rw [hc, div_mul_cancel₀ _ hne]
    rw [hslope, abs_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (hB c) (abs_nonneg t)

lemma tendsto_linear_mul_gaussianPDFReal (C B : ℝ) :
    Tendsto (fun t : ℝ => (C + B * |t|) * gaussianPDFReal 0 1 t) atTop (nhds 0) := by
  have hdef : (fun t : ℝ => (C + B * |t|) * gaussianPDFReal 0 1 t) =
      fun t => (Real.sqrt (2 * Real.pi))⁻¹ *
        (C * Real.exp (-(t ^ 2 / 2)) + B * (|t| * Real.exp (-(t ^ 2 / 2)))) := by
    ext t
    simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [hdef]
  have hhalf : Tendsto (fun t : ℝ => t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hexp0 : Tendsto (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0 |>.comp hhalf).congr (fun t => by simp)
  have h1 : Tendsto (fun t : ℝ => t * Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
    have hbd : ∀ᶠ t : ℝ in atTop,
        |t * Real.exp (-(t ^ 2 / 2))| ≤ 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have hpos : 0 ≤ Real.exp (-(t ^ 2 / 2)) := (Real.exp_pos _).le
      have hsq : t ≤ t ^ 2 := by nlinarith
      rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hpos]
      linarith [mul_le_mul_of_nonneg_right hsq hpos]
    have ht1 : Tendsto (fun t : ℝ => 2 * ((t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)))) atTop (nhds 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp hhalf).const_mul 2
    have h1abs0 : Tendsto (fun t : ℝ => |t * Real.exp (-(t ^ 2 / 2))|) atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
        (Eventually.of_forall fun _ => abs_nonneg _) hbd
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h1abs0)
  have h1abs : Tendsto (fun t : ℝ => |t| * Real.exp (-(t ^ 2 / 2))) atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [abs_of_nonneg ht]
  have hsum : Tendsto (fun t : ℝ =>
      (Real.sqrt (2 * Real.pi))⁻¹ *
        (C * Real.exp (-(t ^ 2 / 2)) + B * (|t| * Real.exp (-(t ^ 2 / 2))))) atTop
      (nhds ((Real.sqrt (2 * Real.pi))⁻¹ * (C * 0 + B * 0))) :=
    ((hexp0.const_mul C).add (h1abs.const_mul B)).const_mul _
  simpa using hsum

lemma stein_1d {g g' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hg'_cont : Continuous g')
    (hB : ∀ t, |g' t| ≤ B) :
    ∫ t, g t * t ∂(gaussianReal 0 1) = ∫ t, g' t ∂(gaussianReal 0 1) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  let phi : ℝ → ℝ := gaussianPDFReal 0 1
  have hphi_deriv : ∀ t, HasDerivAt phi (-t * phi t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      simpa [neg_div] using this
    have h2 : HasDerivAt (fun s : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2))
        ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * (-t))) t :=
      (h1.exp).const_mul _
    convert h2 using 1
    · ext s; simp only [phi, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]
    · simp only [phi, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one, neg_div]; ring
  have hprod_deriv : ∀ t, HasDerivAt (fun s => g s * phi s)
      (phi t * g' t - phi t * (g t * t)) t := fun t =>
    ((hg t).mul (hphi_deriv t)).congr_deriv (by ring)
  have hgrowth : ∀ t, |g t| ≤ |g 0| + B * |t| := fun t => by
    have := abs_sub_le_of_deriv_le hg hB t
    have htr := abs_add_le (g t - g 0) (g 0)
    rw [sub_add_cancel] at htr
    linarith
  have hint_g' : Integrable (fun t => phi t * g' t) volume := by
    refine Integrable.mono' ((integrable_gaussianPDFReal 0 1).const_mul B)
      (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hB t) (gaussianPDFReal_nonneg 0 1 t)
  have hint_gt : Integrable (fun t => phi t * (g t * t)) volume := by
    have hmem2 : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_id _ 2 (by norm_num)
    have hsq : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) := hmem2.integrable_sq
    have hid : Integrable (fun t : ℝ => |t|) (gaussianReal 0 1) :=
      (IsGaussian.integrable_id (μ := gaussianReal 0 1)).norm
    have hint_g : Integrable (fun t : ℝ => |g 0| * |t| + B * t ^ 2) (gaussianReal 0 1) :=
      (hid.const_mul _).add (hsq.const_mul _)
    have hint_vol : Integrable (fun t : ℝ => phi t * (|g 0| * |t| + B * t ^ 2)) volume := by
      have h := (integrable_withDensity_iff_integrable_smul₀'
        (measurable_gaussianPDF 0 1).aemeasurable
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp
        (by rwa [← gaussianReal_of_var_ne_zero 0 hv])
      simpa [phi, toReal_gaussianPDF, smul_eq_mul] using h
    refine Integrable.mono' hint_vol ?_ (ae_of_all _ fun t => ?_)
    · have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
      exact (Measurable.aestronglyMeasurable (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 t), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 t)
      calc |g t| * |t| ≤ (|g 0| + B * |t|) * |t| :=
            mul_le_mul_of_nonneg_right (hgrowth t) (abs_nonneg t)
        _ = |g 0| * |t| + B * t ^ 2 := by rw [add_mul, mul_assoc, ← sq, sq_abs]
  have hint_diff : Integrable (fun t => phi t * g' t - phi t * (g t * t)) volume :=
    hint_g'.sub hint_gt
  have hftc : ∀ R : ℕ,
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t)) =
        g R * phi R - g (-R) * phi (-R) := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hprod_deriv t) ?_
    exact hint_diff.intervalIntegrable
  have htend_lhs : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t))) atTop
      (nhds (∫ t, (phi t * g' t - phi t * (g t * t)))) :=
    intervalIntegral_tendsto_integral hint_diff
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
  have hlim_pos : Tendsto (fun R : ℕ => g R * phi R) atTop (nhds 0) := by
    have h0 := (tendsto_linear_mul_gaussianPDFReal |g 0| B).comp tendsto_natCast_atTop_atTop
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun R => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 R)]
    exact mul_le_mul_of_nonneg_right (hgrowth R) (gaussianPDFReal_nonneg 0 1 R)
  have hlim_neg : Tendsto (fun R : ℕ => g (-R) * phi (-R)) atTop (nhds 0) := by
    have h0 := (tendsto_linear_mul_gaussianPDFReal |g 0| B).comp tendsto_natCast_atTop_atTop
    refine (tendsto_zero_iff_norm_tendsto_zero).mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun R => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 (-R))]
    have hphi_even : phi (-R) = phi R := by
      simp [phi, gaussianPDFReal]
    change |g (-R)| * phi (-R) ≤ (|g 0| + B * |(R : ℝ)|) * phi R
    rw [hphi_even]
    have hg_bd := hgrowth (-R)
    rw [abs_neg] at hg_bd
    have hR : |(R : ℝ)| = R := abs_of_nonneg (Nat.cast_nonneg R)
    rw [hR] at hg_bd ⊢
    exact mul_le_mul_of_nonneg_right hg_bd (gaussianPDFReal_nonneg 0 1 R)
  have htend_rhs : Tendsto (fun R : ℕ =>
      ∫ t in (-(R : ℝ))..(R : ℝ), (phi t * g' t - phi t * (g t * t))) atTop (nhds 0) := by
    simp_rw [hftc]
    simpa using hlim_pos.sub hlim_neg
  have hzero : ∫ t, (phi t * g' t - phi t * (g t * t)) = 0 :=
    tendsto_nhds_unique htend_lhs htend_rhs
  rw [integral_sub hint_g' hint_gt, sub_eq_zero] at hzero
  simpa [phi, smul_eq_mul] using hzero.symm

noncomputable def lse {d k : ℕ} (α : ℝ) (W : Fin k → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α⁻¹ * Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x))

noncomputable def lseWeight {d k : ℕ} (α : ℝ) (W : Fin k → EuclideanSpace ℝ (Fin d))
    (j : Fin k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (α * inner ℝ (W j) x) / ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x)

lemma lse_bounds {d k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    (W : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    let Y := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => inner ℝ (W i) x)
    Y ≤ lse α W x ∧ lse α W x ≤ Y + Real.log k / α := by
  intro Y
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i => inner ℝ (W i) x)
  have hle_all : ∀ i : Fin k, inner ℝ (W i) x ≤ Y :=
    fun i => Finset.le_sup' (fun j => inner ℝ (W j) x) (Finset.mem_univ i)
  have hsum_ge : Real.exp (α * Y) ≤ ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x) := by
    rw [show Y = inner ℝ (W i₀) x from hi₀]
    exact Finset.single_le_sum (f := fun i => Real.exp (α * inner ℝ (W i) x))
      (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
  have hsum_le : ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x) ≤ (k : ℝ) * Real.exp (α * Y) := by
    calc ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x)
        ≤ ∑ _ : Fin k, Real.exp (α * Y) :=
          Finset.sum_le_sum (fun i _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_all i) hα.le))
      _ = (k : ℝ) * Real.exp (α * Y) := by simp
  have hexp_pos : 0 < Real.exp (α * Y) := Real.exp_pos _
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x) :=
    lt_of_lt_of_le hexp_pos hsum_ge
  have hlog1 : α * Y ≤ Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x)) := by
    rw [← Real.log_exp (α * Y)]
    exact Real.log_le_log hexp_pos hsum_ge
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog2 : Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x)) ≤
      Real.log k + α * Y := by
    calc Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x))
        ≤ Real.log ((k : ℝ) * Real.exp (α * Y)) := Real.log_le_log hsum_pos hsum_le
      _ = Real.log k + α * Y := by rw [Real.log_mul hkpos.ne' hexp_pos.ne', Real.log_exp]
  constructor
  · unfold lse
    calc Y = α⁻¹ * (α * Y) := by field_simp [hα.ne']
      _ ≤ α⁻¹ * Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x)) :=
          mul_le_mul_of_nonneg_left hlog1 (inv_nonneg.mpr hα.le)
  · unfold lse
    calc α⁻¹ * Real.log (∑ i : Fin k, Real.exp (α * inner ℝ (W i) x))
        ≤ α⁻¹ * (Real.log k + α * Y) :=
          mul_le_mul_of_nonneg_left hlog2 (inv_nonneg.mpr hα.le)
      _ = Y + Real.log k / α := by field_simp [hα.ne']; ring

lemma lseWeight_nonneg {d k : ℕ} (α : ℝ) (W : Fin k → EuclideanSpace ℝ (Fin d))
    (j : Fin k) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ lseWeight α W j x := by
  unfold lseWeight
  exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma lseWeight_le_one {d k : ℕ} (α : ℝ) (W : Fin k → EuclideanSpace ℝ (Fin d))
    (j : Fin k) (x : EuclideanSpace ℝ (Fin d)) : lseWeight α W j x ≤ 1 := by
  unfold lseWeight
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  rw [div_le_one hsum_pos]
  exact Finset.single_le_sum (f := fun i => Real.exp (α * inner ℝ (W i) x))
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ j)

lemma lseWeight_sum_eq_one {d k : ℕ} (hk : 1 ≤ k) (α : ℝ)
    (W : Fin k → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin k, lseWeight α W j x = 1 := by
  unfold lseWeight
  rw [← Finset.sum_div]
  have hsum_pos : 0 < ∑ i : Fin k, Real.exp (α * inner ℝ (W i) x) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact div_self hsum_pos.ne'

lemma lse_stein_coord {d k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : 0 < α)
    (W : Fin k → EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    ∫ x, lse α W x * x m ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) =
      ∑ j : Fin k,
        (∫ x, lseWeight α W j x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))) * (W j m) := by
  cases d with
  | zero => exact m.elim0
  | succ d' =>
    let μ := stdGaussian (EuclideanSpace ℝ (Fin (d' + 1)))
    have hlse_cont : Continuous (lse α W) := by
      unfold lse
      refine continuous_const.mul (Continuous.log ?_ fun x => ?_)
      · exact continuous_finsetSum _ fun i _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id))
      · exact (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne'
    have hmap : μ = (Measure.pi (fun _ : Fin (d' + 1) => gaussianReal 0 1)).map (WithLp.toLp 2) :=
      map_pi_eq_stdGaussian.symm
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d' + 1) => gaussianReal 0 1) m).symm
    have hpi : Measure.pi (fun _ : Fin (d' + 1) => gaussianReal 0 1) =
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1)).map
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) m).symm :=
      hmp.map_eq.symm
    have hlse_int : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) => lse α W x * x m) μ := by
      let M : ℝ := (Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => ‖W i‖))
      have hM : ∀ i : Fin k, ‖W i‖ ≤ M := fun i => Finset.le_sup' (fun j => ‖W j‖) (Finset.mem_univ i)
      have hmem2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
      have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) => ‖x‖ ^ 2) μ :=
        hmem2.norm.integrable_sq
      have hid : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) => ‖x‖) μ :=
        (IsGaussian.integrable_id (μ := μ)).norm
      have hM0 : 0 ≤ M := (norm_nonneg (W ⟨0, hk⟩)).trans (hM ⟨0, hk⟩)
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) =>
          (M * ‖x‖ + Real.log k / α) * ‖x‖) μ :=
        ((hsq.const_mul M).add (hid.const_mul (Real.log k / α))).congr
          (ae_of_all _ fun x => by dsimp; ring)
      refine Integrable.mono' hdom (hlse_cont.mul (EuclideanSpace.proj m).continuous).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      have hbd := lse_bounds hk hα W x
      have hY_le : |Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => inner ℝ (W i) x)| ≤
          M * ‖x‖ := by
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
          (fun i => inner ℝ (W i) x)
        rw [hi₀]
        calc |inner ℝ (W i₀) x| ≤ ‖W i₀‖ * ‖x‖ := abs_real_inner_le_norm (W i₀) x
          _ ≤ M * ‖x‖ := mul_le_mul_of_nonneg_right (hM i₀) (norm_nonneg x)
      have hlse_abs : |lse α W x| ≤ M * ‖x‖ + Real.log k / α := by
        rw [abs_le]
        constructor
        · linarith [hbd.1, (abs_le.mp hY_le).1,
            div_nonneg (Real.log_natCast_nonneg k) hα.le]
        · linarith [hbd.2, (abs_le.mp hY_le).2]
      have hxm : |x m| ≤ ‖x‖ := PiLp.norm_apply_le x m
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hlse_abs hxm (abs_nonneg _) (by
        have := div_nonneg (Real.log_natCast_nonneg k) hα.le
        positivity)
    change ∫ x, lse α W x * x m ∂μ = _
    have hlhs_meas_map : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin (d' + 1)) => lse α W x * x m)
        (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1)) :=
      (hlse_cont.mul (EuclideanSpace.proj m).continuous).aestronglyMeasurable
    have hlhs_pi : Integrable (fun y : Fin (d' + 1) → ℝ => lse α W (WithLp.toLp 2 y) * y m)
        (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1) := by
      change Integrable ((fun x : EuclideanSpace ℝ (Fin (d' + 1)) => lse α W x * x m) ∘
        WithLp.toLp 2) (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1)
      rw [← integrable_map_measure hlhs_meas_map (by fun_prop), ← hmap]
      exact hlse_int
    have hlhs_pi_meas : AEStronglyMeasurable
        (fun y : Fin (d' + 1) → ℝ => lse α W (WithLp.toLp 2 y) * y m)
        (Measure.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) m).symm)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1))) :=
      ((hlse_cont.mul (EuclideanSpace.proj m).continuous).comp
        (PiLp.continuous_toLp 2 (fun _ : Fin (d' + 1) => ℝ))).aestronglyMeasurable
    rw [hmap, integral_map (by fun_prop) hlhs_meas_map, hpi, integral_map (by fun_prop) hlhs_pi_meas]
    have hlhs_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) =>
        lse α W (WithLp.toLp 2 (Fin.insertNth m p.1 p.2)) * p.1)
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1)) := by
      refine ((hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) m).symm.measurableEmbedding).mpr
        hlhs_pi).congr (ae_of_all _ fun p => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_apply]
      congr 1
      exact Fin.insertNth_apply_same (α := fun _ => ℝ) m p.1 p.2
    have hprod_eq : (∫ p : ℝ × (Fin d' → ℝ),
        lse α W (WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm p)) *
          ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m).symm p m)
        ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1))) =
        ∫ y : Fin d' → ℝ, (∫ t : ℝ, lse α W (WithLp.toLp 2 (Fin.insertNth m t y)) * t
          ∂(gaussianReal 0 1)) ∂(Measure.pi fun _ : Fin d' => gaussianReal 0 1) := by
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
        Fin.insertNth_apply_same]
      exact integral_prod_symm _ hlhs_prod
    rw [hprod_eq]
    have h1d : ∀ y : Fin d' → ℝ,
        ∫ t : ℝ, lse α W (WithLp.toLp 2 (Fin.insertNth m t y)) * t ∂(gaussianReal 0 1) =
          ∫ t : ℝ, ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * (W j m)
            ∂(gaussianReal 0 1) := by
      intro y
      let B : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun j => |W j m|)
      have hB_le : ∀ j : Fin k, |W j m| ≤ B :=
        fun j => Finset.le_sup' (fun i => |W i m|) (Finset.mem_univ j)
      have hderiv_inner : ∀ (i : Fin k) (t : ℝ),
          HasDerivAt (fun s : ℝ => inner ℝ (W i) (WithLp.toLp 2 (Fin.insertNth m s y)))
            (W i m) t := by
        intro i t
        have heq : (fun s : ℝ => inner ℝ (W i) (WithLp.toLp 2 (Fin.insertNth m s y))) =
            fun s => (W i m) * s + ∑ q : Fin d', W i (m.succAbove q) * y q := by
          ext s
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          dsimp only [dotProduct]
          simp only [star_trivial, Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same,
            Fin.insertNth_apply_succAbove]
          simp_rw [mul_comm]
        rw [heq]
        simpa using ((hasDerivAt_id t).const_mul (W i m)).add_const
          (∑ q : Fin d', W i (m.succAbove q) * y q)
      have hderiv_lse : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => lse α W (WithLp.toLp 2 (Fin.insertNth m s y)))
            (∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * (W j m)) t := by
        intro t
        have hsum_pos : 0 < ∑ i : Fin k, Real.exp (α * inner ℝ (W i) (WithLp.toLp 2 (Fin.insertNth m t y))) :=
          Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        have hsum_deriv : HasDerivAt
            (fun s : ℝ => ∑ i : Fin k, Real.exp (α * inner ℝ (W i) (WithLp.toLp 2 (Fin.insertNth m s y))))
            (∑ j : Fin k, Real.exp (α * inner ℝ (W j) (WithLp.toLp 2 (Fin.insertNth m t y))) * (α * (W j m))) t :=
          HasDerivAt.fun_sum (fun j _ => ((hderiv_inner j t).const_mul α).exp)
        have hlog_deriv := (hsum_deriv.log hsum_pos.ne').const_mul α⁻¹
        refine hlog_deriv.congr_deriv ?_
        simp only [lseWeight]
        rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp [hα.ne', hsum_pos.ne']
      have hcont_g' : Continuous (fun t : ℝ =>
          ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * (W j m)) := by
        refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
        unfold lseWeight
        refine Continuous.div ?_ ?_ (fun t => (Finset.sum_pos (fun _ _ => Real.exp_pos _)
          ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne')
        · exact Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner (by fun_prop)))
        · exact continuous_finsetSum _ fun i _ =>
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner (by fun_prop)))
      refine stein_1d (B := B) hderiv_lse hcont_g' (fun t => ?_)
      calc |∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * (W j m)|
          ≤ ∑ j : Fin k, |lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * (W j m)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y)) * B := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_of_nonneg (lseWeight_nonneg α W j _)]
            exact mul_le_mul_of_nonneg_left (hB_le j) (lseWeight_nonneg α W j _)
        _ = (∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m t y))) * B :=
            (Finset.sum_mul _ _ _).symm
        _ = B := by rw [lseWeight_sum_eq_one hk, one_mul]
    simp_rw [h1d]
    have hrhs_cont : Continuous (fun x : EuclideanSpace ℝ (Fin (d' + 1)) =>
        ∑ j : Fin k, lseWeight α W j x * (W j m)) := by
      refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
      unfold lseWeight
      exact Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
        (continuous_finsetSum _ fun _ _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
        (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne')
    have hrhs_int : Integrable (fun x : EuclideanSpace ℝ (Fin (d' + 1)) =>
        ∑ j : Fin k, lseWeight α W j x * (W j m)) μ := by
      refine integrable_finsetSum _ fun j _ => ?_
      refine Integrable.mono' (integrable_const |W j m|) ?_ (ae_of_all _ fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        unfold lseWeight
        exact (Continuous.div
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
          (continuous_finsetSum _ fun _ _ =>
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
          (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne')).mul
          continuous_const
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lseWeight_nonneg α W j x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (lseWeight_le_one α W j x)
    have hrhs_meas_map : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin (d' + 1)) => ∑ j : Fin k, lseWeight α W j x * (W j m))
        (Measure.map (WithLp.toLp 2) (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1)) :=
      hrhs_cont.aestronglyMeasurable
    have hrhs_pi : Integrable (fun y : Fin (d' + 1) → ℝ =>
        ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 y) * (W j m))
        (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1) := by
      change Integrable ((fun x : EuclideanSpace ℝ (Fin (d' + 1)) =>
          ∑ j : Fin k, lseWeight α W j x * (W j m)) ∘ WithLp.toLp 2)
          (Measure.pi fun _ : Fin (d' + 1) => gaussianReal 0 1)
      rw [← integrable_map_measure hrhs_meas_map (by fun_prop), ← hmap]
      exact hrhs_int
    have hrhs_pi_meas : AEStronglyMeasurable
        (fun y : Fin (d' + 1) → ℝ => ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 y) * (W j m))
        (Measure.map (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) m).symm)
          ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1))) :=
      (hrhs_cont.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable
    have hrhs_prod : Integrable (fun p : ℝ × (Fin d' → ℝ) =>
        ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m p.1 p.2)) * (W j m))
        ((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1)) := by
      refine ((hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) => ℝ) m).symm.measurableEmbedding).mpr
        hrhs_pi).congr (ae_of_all _ fun p => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_apply]
      rfl
    rw [← integral_prod_symm _ hrhs_prod]
    have hrhs_back : (∫ p : ℝ × (Fin d' → ℝ),
        ∑ j : Fin k, lseWeight α W j (WithLp.toLp 2 (Fin.insertNth m p.1 p.2)) * (W j m)
        ∂((gaussianReal 0 1).prod (Measure.pi fun _ : Fin d' => gaussianReal 0 1))) =
        ∫ x, ∑ j : Fin k, lseWeight α W j x * (W j m) ∂μ := by
      rw [hmap, integral_map (by fun_prop) hrhs_meas_map, hpi, integral_map (by fun_prop) hrhs_pi_meas]
      refine integral_congr_ae (ae_of_all _ fun ⟨t, y⟩ => ?_)
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply]
      rfl
    rw [hrhs_back, integral_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact integral_mul_const (W j m) _
    · refine Integrable.mono' (integrable_const |W j m|) ?_ (ae_of_all _ fun x => ?_)
      · refine Continuous.aestronglyMeasurable ?_
        unfold lseWeight
        exact (Continuous.div
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
          (continuous_finsetSum _ fun _ _ =>
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
          (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne')).mul
          continuous_const
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lseWeight_nonneg α W j x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (lseWeight_le_one α W j x)

lemma null_hyperplane {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : u ≠ 0) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | inner ℝ u x = 0} = 0 := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  have hnorm : ‖L‖ = ‖u‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun x => ?_
      simpa [L, Real.norm_eq_abs] using abs_real_inner_le_norm u x
    · have hle := L.le_opNorm u
      have hL : ‖L u‖ = ‖u‖ * ‖u‖ := by
        change ‖inner ℝ u u‖ = ‖u‖ * ‖u‖
        rw [real_inner_self_eq_norm_mul_norm, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
      rw [hL] at hle
      exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hu)
  have hv : (‖L‖ ^ 2).toNNReal ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero]
    push Not
    rw [hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hns : NullSingletonClass ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) := by
    rw [hmap]
    exact nullSingletonClass_gaussianReal hv
  have h0 : ((stdGaussian (EuclideanSpace ℝ (Fin d))).map L) {0} = 0 := measure_singleton 0
  rw [Measure.map_apply L.continuous.measurable (MeasurableSet.singleton 0)] at h0
  change (stdGaussian (EuclideanSpace ℝ (Fin d))) {x | inner ℝ u x = 0} = 0
  rwa [show ({x | inner ℝ u x = 0} : Set (EuclideanSpace ℝ (Fin d))) = L ⁻¹' {0} by
    ext x; simp [L]]

end OMA.MO277020Proof

section Solution
open OMA.MO277020Proof MeasureTheory ProbabilityTheory Filter

theorem OMA.solution : type_of% @OMA.S_mo_277020.main := by
  classical
  intro d k hk W hW
  let μ := stdGaussian (EuclideanSpace ℝ (Fin d))
  let Y : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => inner ℝ (W i) x)
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => ‖W i‖)
  have hM : ∀ i : Fin k, ‖W i‖ ≤ M := fun i => Finset.le_sup' (fun j => ‖W j‖) (Finset.mem_univ i)
  have hY_bd : ∀ x, |Y x| ≤ M * ‖x‖ := fun x => by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      (fun i => inner ℝ (W i) x)
    change |Finset.univ.sup' _ _| ≤ M * ‖x‖
    rw [hi₀]
    exact (abs_real_inner_le_norm (W i₀) x).trans
      (mul_le_mul_of_nonneg_right (hM i₀) (norm_nonneg x))
  have hmem2 : MemLp id 2 μ := IsGaussian.memLp_id μ 2 (by norm_num)
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) μ := hmem2.norm.integrable_sq
  have hid : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) μ :=
    (IsGaussian.integrable_id (μ := μ)).norm
  have hdom_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (M * ‖x‖ + Real.log k) * ‖x‖) μ :=
    ((hsq.const_mul M).add (hid.const_mul (Real.log k))).congr
      (ae_of_all _ fun x => by dsimp; ring)
  have hlim_lhs : Tendsto (fun n : ℕ => ∫ x, lse ((n : ℝ) + 1) W x • x ∂μ) atTop
      (nhds (∫ x, Y x • x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => (M * ‖x‖ + Real.log k) * ‖x‖) ?_ hdom_lhs ?_ ?_
    · intro n
      have hlse_cont : Continuous (fun x => lse ((n : ℝ) + 1) W x) := by
        unfold lse
        exact continuous_const.mul (Continuous.log
          (continuous_finsetSum _ fun _ _ =>
            Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
          (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne'))
      exact (hlse_cont.smul continuous_id).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun x => ?_
      have hα : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hbd := lse_bounds hk hα W x
      have hlog_le : Real.log k / ((n : ℝ) + 1) ≤ Real.log k :=
        div_le_self (Real.log_natCast_nonneg k) (by linarith)
      have hlse_abs : |lse ((n : ℝ) + 1) W x| ≤ M * ‖x‖ + Real.log k := by
        rw [abs_le]
        constructor
        · linarith [hbd.1, (abs_le.mp (hY_bd x)).1, Real.log_natCast_nonneg k]
        · linarith [hbd.2, (abs_le.mp (hY_bd x)).2, hlog_le]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hlse_abs (norm_nonneg x)
    · refine ae_of_all _ fun x => ?_
      refine Tendsto.smul ?_ tendsto_const_nhds
      have h1 : Tendsto (fun n : ℕ => Y x + Real.log k / ((n : ℝ) + 1)) atTop (nhds (Y x)) := by
        simpa using (tendsto_const_nhds (x := Y x)).add
          ((tendsto_const_nhds (x := Real.log k)).div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
        (fun n => (lse_bounds hk (by positivity) W x).1)
        (fun n => (lse_bounds hk (by positivity) W x).2)
  have hlim_rhs : Tendsto (fun n : ℕ =>
      ∑ j : Fin k, (∫ x, lseWeight ((n : ℝ) + 1) W j x ∂μ) • W j) atTop
      (nhds (∑ j : Fin k, (μ.real {x | ∀ i : Fin k, i ≠ j → inner ℝ (W i) x < inner ℝ (W j) x}) • W j)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.smul ?_ tendsto_const_nhds
    let S_j : Set (EuclideanSpace ℝ (Fin d)) :=
      {x | ∀ i : Fin k, i ≠ j → inner ℝ (W i) x < inner ℝ (W j) x}
    have hS_meas : MeasurableSet S_j := by
      have hS_eq : S_j = ⋂ i : Fin k, ⋂ (_ : i ≠ j),
          {x : EuclideanSpace ℝ (Fin d) | inner ℝ (W i) x < inner ℝ (W j) x} := by
        ext x
        simp [S_j]
      rw [hS_eq]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
      exact measurableSet_lt (continuous_const.inner continuous_id).measurable
        (continuous_const.inner continuous_id).measurable
    have hnull_ties : ∀ᵐ x ∂μ, ∀ i : Fin k, i ≠ j → inner ℝ (W i) x ≠ inner ℝ (W j) x := by
      rw [ae_all_iff]
      intro i
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h => absurd hij h
      · have hzero : μ {x | ¬ (inner ℝ (W i - W j) x ≠ 0)} = 0 := by
          simpa using null_hyperplane (sub_ne_zero.mpr (hW hij))
        rw [← ae_iff] at hzero
        filter_upwards [hzero] with x hx _ hEq
        apply hx
        rw [inner_sub_left, hEq, sub_self]
    have hind_eq : ∫ x, S_j.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S_j := by
      rw [integral_indicator hS_meas]
      simp [Measure.real]
    rw [← hind_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1)
      (fun n => ae_of_all _ fun x => ?_) ?_
    · intro n
      unfold lseWeight
      refine Continuous.aestronglyMeasurable ?_
      exact Continuous.div
        (Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
        (continuous_finsetSum _ fun _ _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
        (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne')
    · rw [Real.norm_eq_abs, abs_of_nonneg (lseWeight_nonneg _ W j x)]
      exact lseWeight_le_one _ W j x
    · filter_upwards [hnull_ties] with x hx_ties
      by_cases hxS : x ∈ S_j
      · rw [Set.indicator_of_mem hxS]
        have hpos : ∀ i : Fin k, i ≠ j → inner ℝ (W i) x - inner ℝ (W j) x < 0 := fun i hi =>
          sub_neg.mpr (hxS i hi)
        have heq_w : ∀ n : ℕ, lseWeight ((n : ℝ) + 1) W j x =
            (1 + ∑ i ∈ Finset.univ.erase j,
              Real.exp (((n : ℝ) + 1) * (inner ℝ (W i) x - inner ℝ (W j) x)))⁻¹ := by
          intro n
          unfold lseWeight
          have hpos_j : 0 < Real.exp (((n : ℝ) + 1) * inner ℝ (W j) x) := Real.exp_pos _
          have hsum_split : ∑ i : Fin k, Real.exp (((n : ℝ) + 1) * inner ℝ (W i) x) =
              Real.exp (((n : ℝ) + 1) * inner ℝ (W j) x) +
              ∑ i ∈ Finset.univ.erase j, Real.exp (((n : ℝ) + 1) * inner ℝ (W i) x) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          rw [hsum_split, ← inv_div, add_div, div_self hpos_j.ne', Finset.sum_div]
          congr 2
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Real.exp_sub]
          congr 1
          ring
        simp_rw [heq_w]
        have htend_sum : Tendsto (fun n : ℕ =>
            1 + ∑ i ∈ Finset.univ.erase j,
              Real.exp (((n : ℝ) + 1) * (inner ℝ (W i) x - inner ℝ (W j) x))) atTop (nhds 1) := by
          have ht0 : Tendsto (fun n : ℕ =>
              ∑ i ∈ Finset.univ.erase j,
                Real.exp (((n : ℝ) + 1) * (inner ℝ (W i) x - inner ℝ (W j) x))) atTop (nhds 0) := by
            have ht_each : ∀ i ∈ Finset.univ.erase j,
                Tendsto (fun n : ℕ =>
                  Real.exp (((n : ℝ) + 1) * (inner ℝ (W i) x - inner ℝ (W j) x))) atTop (nhds 0) := by
              intro i hi
              have hneg := hpos i (Finset.ne_of_mem_erase hi)
              have hlin : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (inner ℝ (W i) x - inner ℝ (W j) x))
                  atTop atBot :=
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const_of_neg hneg
              exact Real.tendsto_exp_atBot.comp hlin
            simpa using tendsto_finsetSum (Finset.univ.erase j) ht_each
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add ht0
        simpa using htend_sum.inv₀ one_ne_zero
      · rw [Set.indicator_of_notMem hxS]
        dsimp [S_j] at hxS
        push Not at hxS
        obtain ⟨i₀, hi₀_ne, hi₀_le⟩ := hxS
        have hi₀_lt : inner ℝ (W j) x < inner ℝ (W i₀) x :=
          lt_of_le_of_ne hi₀_le (hx_ties i₀ hi₀_ne).symm
        have hbd_w : ∀ n : ℕ,
            lseWeight ((n : ℝ) + 1) W j x ≤
              Real.exp (((n : ℝ) + 1) * (inner ℝ (W j) x - inner ℝ (W i₀) x)) := by
          intro n
          unfold lseWeight
          have hle_sum : Real.exp (((n : ℝ) + 1) * inner ℝ (W i₀) x) ≤
              ∑ i : Fin k, Real.exp (((n : ℝ) + 1) * inner ℝ (W i) x) :=
            Finset.single_le_sum (f := fun i => Real.exp (((n : ℝ) + 1) * inner ℝ (W i) x))
              (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
          have hpos_i : 0 < Real.exp (((n : ℝ) + 1) * inner ℝ (W i₀) x) := Real.exp_pos _
          calc Real.exp (((n : ℝ) + 1) * inner ℝ (W j) x) /
                ∑ i : Fin k, Real.exp (((n : ℝ) + 1) * inner ℝ (W i) x)
              ≤ Real.exp (((n : ℝ) + 1) * inner ℝ (W j) x) /
                  Real.exp (((n : ℝ) + 1) * inner ℝ (W i₀) x) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le hpos_i hle_sum
            _ = Real.exp (((n : ℝ) + 1) * (inner ℝ (W j) x - inner ℝ (W i₀) x)) := by
                rw [← Real.exp_sub]; congr 1; ring
        have ht0 : Tendsto (fun n : ℕ =>
            Real.exp (((n : ℝ) + 1) * (inner ℝ (W j) x - inner ℝ (W i₀) x))) atTop (nhds 0) := by
          have hneg : inner ℝ (W j) x - inner ℝ (W i₀) x < 0 := sub_neg.mpr hi₀_lt
          exact Real.tendsto_exp_atBot.comp
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const_of_neg hneg)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
          (fun n => lseWeight_nonneg _ W j x) hbd_w
  have heq_n : ∀ n : ℕ,
      ∫ x, lse ((n : ℝ) + 1) W x • x ∂μ =
        ∑ j : Fin k, (∫ x, lseWeight ((n : ℝ) + 1) W j x ∂μ) • W j := by
    intro n
    ext m
    have hint_n : Integrable (fun x : EuclideanSpace ℝ (Fin d) => lse ((n : ℝ) + 1) W x • x) μ := by
      refine Integrable.mono' hdom_lhs ?_ (ae_of_all _ fun x => ?_)
      · have hlse_cont : Continuous (fun x => lse ((n : ℝ) + 1) W x) := by
          unfold lse
          exact continuous_const.mul (Continuous.log
            (continuous_finsetSum _ fun _ _ =>
              Real.continuous_exp.comp (continuous_const.mul (continuous_const.inner continuous_id)))
            (fun x => (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hk⟩, Finset.mem_univ _⟩).ne'))
        exact (hlse_cont.smul continuous_id).aestronglyMeasurable
      · have hα : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hbd := lse_bounds hk hα W x
        have hlog_le : Real.log k / ((n : ℝ) + 1) ≤ Real.log k :=
          div_le_self (Real.log_natCast_nonneg k) (by linarith)
        have hlse_abs : |lse ((n : ℝ) + 1) W x| ≤ M * ‖x‖ + Real.log k := by
          rw [abs_le]
          constructor
          · linarith [hbd.1, (abs_le.mp (hY_bd x)).1, Real.log_natCast_nonneg k]
          · linarith [hbd.2, (abs_le.mp (hY_bd x)).2, hlog_le]
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hlse_abs (norm_nonneg x)
    have hproj_lhs := (EuclideanSpace.proj m).integral_comp_comm hint_n
    change (EuclideanSpace.proj m) (∫ x, lse ((n : ℝ) + 1) W x • x ∂μ) = _
    rw [← hproj_lhs]
    have hL : (fun x => (EuclideanSpace.proj m) (lse ((n : ℝ) + 1) W x • x)) =
        fun x => lse ((n : ℝ) + 1) W x * x m := funext fun _ => rfl
    have hR : (∑ j, (∫ x, lseWeight ((n : ℝ) + 1) W j x ∂μ) • W j).ofLp m =
        ∑ j, (∫ x, lseWeight ((n : ℝ) + 1) W j x ∂μ) * W j m := by
      simp [Finset.sum_apply]
    change ∫ x, (EuclideanSpace.proj m) (lse ((n : ℝ) + 1) W x • x) ∂μ =
      (∑ j, (∫ x, lseWeight ((n : ℝ) + 1) W j x ∂μ) • W j).ofLp m
    rw [hL, hR]
    exact lse_stein_coord hk (by positivity) W m
  simp_rw [heq_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end Solution
