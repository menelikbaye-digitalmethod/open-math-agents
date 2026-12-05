import OMAStatements.S_mo_179951
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped Topology
open OMA.S_mo_179951

private theorem amplitude_pos (n : ℕ) : 0 < amplitude n := by
  unfold amplitude
  positivity

private theorem amplitude_hasSum : HasSum amplitude (1 / 2) := by
  have h := hasSum_geometric_two.mul_left (1 / 4 : ℝ)
  have hv : (1 / 4 : ℝ) * 2 = 1 / 2 := by norm_num
  rw [hv] at h
  exact h

private theorem amplitude_sq (n : ℕ) :
    amplitude n ^ 2 = (1 / 16) * (1 / 4) ^ n := by
  unfold amplitude
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num

private theorem amplitude_sq_hasSum : HasSum (fun n => amplitude n ^ 2) (1 / 12) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
    (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 16 : ℝ)
  have hv : (1 / 16 : ℝ) * (1 - (1 / 4 : ℝ))⁻¹ = 1 / 12 := by norm_num
  rw [hv] at h
  simpa only [amplitude_sq] using h

private theorem exp_term_bound (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n) (r : ℝ) (n : ℕ) :
    ‖amplitude n ^ 2 * Real.exp (-rate n * |r|)‖ ≤ amplitude n ^ 2 := by
  have hE : Real.exp (-rate n * |r|) ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [hrate n]) (abs_nonneg r))
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg _) hE

private theorem correlation_terms_summable (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n) (r : ℝ) :
    Summable fun n : ℕ => amplitude n ^ 2 * Real.exp (-rate n * |r|) :=
  amplitude_sq_hasSum.summable.of_norm_bounded (exp_term_bound rate hrate r)

private theorem correlation_tendsto_zero (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n) :
    Tendsto (correlation rate) atTop (𝓝 0) := by
  have hTerm (n : ℕ) : Tendsto (fun r : ℝ => amplitude n ^ 2 * Real.exp (-rate n * |r|))
      atTop (𝓝 0) := by
    have hArg : Tendsto (fun r : ℝ => -rate n * |r|) atTop atBot := by
      apply tendsto_atBot.2
      intro b
      apply eventually_atTop.2
      refine ⟨max 0 (-b / rate n), ?_⟩
      intro r hr
      have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr
      have hrb := (div_le_iff₀ (hrate n)).1 (le_trans (le_max_right _ _) hr)
      rw [abs_of_nonneg hr0]
      linarith
    have hExp := Real.tendsto_exp_atBot.comp hArg
    have hA : Tendsto (fun _ : ℝ => amplitude n ^ 2) atTop (𝓝 (amplitude n ^ 2)) :=
      tendsto_const_nhds
    simpa only [mul_zero, Function.comp_apply] using hA.mul hExp
  have h := tendsto_tsum_of_dominated_convergence amplitude_sq_hasSum.summable hTerm
    (Eventually.of_forall (exp_term_bound rate hrate))
  change Tendsto (fun r : ℝ => ∑' n : ℕ, amplitude n ^ 2 * Real.exp (-rate n * |r|)) atTop (𝓝 0)
  simpa only [tsum_zero] using h

private theorem correlation_continuous (rate : ℕ → ℝ) (hrate : ∀ n, 0 < rate n) :
    Continuous (correlation rate) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hTerm (n : ℕ) : Continuous (fun t : ℝ => amplitude n ^ 2 * Real.exp (-rate n * |t|)) := by
    fun_prop
  exact tendsto_tsum_of_dominated_convergence amplitude_sq_hasSum.summable
    (fun n => (hTerm n).continuousAt) (Eventually.of_forall (exp_term_bound rate hrate))

private theorem correlation_at_zero (rate : ℕ → ℝ) : correlation rate 0 = 1 / 12 := by
  simp only [correlation, abs_zero, mul_zero, Real.exp_zero, mul_one]
  exact amplitude_sq_hasSum.tsum_eq

private theorem correlation_nonneg (rate : ℕ → ℝ) (r : ℝ) : 0 ≤ correlation rate r := by
  exact tsum_nonneg fun n => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

private theorem threshold_lower (cut : ℕ → ℝ) (n : ℕ) : cut n ≤ threshold cut n := by
  cases n <;> exact le_max_right _ _

private theorem threshold_step (cut : ℕ → ℝ) (n : ℕ) : threshold cut n + 1 ≤ threshold cut (n + 1) :=
  le_max_left _ _

private theorem threshold_positive (cut : ℕ → ℝ) (n : ℕ) : (n : ℝ) + 1 ≤ threshold cut n := by
  induction n with
  | zero =>
    rw [threshold, Nat.cast_zero, zero_add]
    exact le_max_left 1 (cut 0)
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (show (n : ℝ) + 1 + 1 ≤ threshold cut n + 1 by linarith).trans (threshold_step cut n)

private theorem threshold_cover (cut : ℕ → ℝ) (r : ℝ) (hr : threshold cut 0 ≤ r) :
    ∃ n : ℕ, threshold cut n ≤ r ∧ r < threshold cut (n + 1) := by
  have hex : ∃ n : ℕ, r < threshold cut n := by
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact ⟨n, hn.trans_le ((le_add_of_nonneg_right zero_le_one).trans (threshold_positive cut n))⟩
  have hFind := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by intro h; rw [h] at hFind; exact (not_lt_of_ge hr) hFind
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hmin := Nat.find_min hex (m := n) (by omega)
  refine ⟨n, le_of_not_gt hmin, ?_⟩
  simpa only [hn] using hFind

private theorem arbitrarily_slow (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0)) :
    ∃ (rate : ℕ → ℝ) (r₀ : ℝ), (∀ n, 0 < rate n) ∧ 0 < r₀ ∧
      Continuous (correlation rate) ∧ Tendsto (correlation rate) atTop (𝓝 0) ∧
      ∀ r ≥ r₀, g r ≤ correlation rate r := by
  have hCut (n : ℕ) :
      ∃ v : ℝ, ∀ r ≥ v, g r < amplitude n ^ 2 * Real.exp (-1) := by
    apply eventually_atTop.1
    have hPos : 0 < amplitude n ^ 2 * Real.exp (-1) := by
      exact mul_pos (pow_pos (amplitude_pos n) _) (Real.exp_pos _)
    exact hg.eventually (Iio_mem_nhds hPos)
  choose cut hcut using hCut
  let rate (n : ℕ) := 1 / threshold cut (n + 1)
  have hTh (n : ℕ) : 0 < threshold cut n := by
    exact (by positivity : (0 : ℝ) < (n : ℝ) + 1).trans_le (threshold_positive cut n)
  have hRate (n : ℕ) : 0 < rate n := one_div_pos.mpr (hTh (n + 1))
  refine ⟨rate, threshold cut 0, hRate, hTh 0,
    correlation_continuous rate hRate, correlation_tendsto_zero rate hRate, ?_⟩
  intro r hr
  obtain ⟨n, hn0, hn1⟩ := threshold_cover cut r hr
  have hr0 : 0 ≤ r := ((hTh 0).trans_le hr).le
  have hgBound := hcut n r ((threshold_lower cut n).trans hn0)
  have hArg : -1 ≤ -rate n * |r| := by
    rw [abs_of_nonneg hr0]
    change -1 ≤ -(1 / threshold cut (n + 1)) * r
    have hRat : r / threshold cut (n + 1) ≤ 1 := (div_le_one (hTh (n + 1))).2 hn1.le
    rw [one_div, neg_mul, inv_mul_eq_div]
    linarith
  calc
    g r ≤ amplitude n ^ 2 * Real.exp (-1) := hgBound.le
    _ ≤ amplitude n ^ 2 * Real.exp (-rate n * |r|) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hArg) (sq_nonneg _)
    _ ≤ correlation rate r := (correlation_terms_summable rate hRate r).le_tsum n
      (fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)

private theorem norm_series_bound (f b : ℕ → ℝ) (hb : Summable b) (h : ∀ n, ‖f n‖ ≤ b n) :
    ‖∑' n, f n‖ ≤ ∑' n, b n := by
  have habs : Summable fun n => ‖f n‖ := Summable.of_nonneg_of_le (fun n => norm_nonneg _) h hb
  exact (norm_tsum_le_tsum_norm habs).trans (Summable.tsum_le_tsum h habs hb)

private theorem measurable_bounded_series {Ω : Type*} [MeasurableSpace Ω] (f : ℕ → Ω → ℝ)
    (b : ℕ → ℝ) (hb : Summable b) (hm : ∀ n, Measurable (f n)) (h : ∀ n ω, ‖f n ω‖ ≤ b n) :
    Measurable (fun ω => ∑' n, f n ω) := by
  apply measurable_of_tendsto_metrizable (f := fun m ω => ∑ n ∈ Finset.range m, f n ω)
  · intro m
    exact Finset.measurable_sum _ fun n _ => hm n
  · apply tendsto_pi_nhds.2
    intro ω
    exact (hb.of_norm_bounded (fun n => h n ω)).hasSum.tendsto_sum_nat

private theorem integrate_bounded_series {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : ℕ → Ω → ℝ) (b : ℕ → ℝ) (hb : Summable b)
    (hm : ∀ n, Measurable (f n)) (h : ∀ n ω, ‖f n ω‖ ≤ b n) :
    Integrable (fun ω => ∑' n, f n ω) μ ∧
      (∑' n, ∫ ω, f n ω ∂μ) = ∫ ω, (∑' n, f n ω) ∂μ := by
  have hInt (n : ℕ) : Integrable (f n) μ :=
    Integrable.of_bound (hm n).aestronglyMeasurable (b n) (ae_of_all _ (h n))
  have hIntegralBound (n : ℕ) : (∫ ω, ‖f n ω‖ ∂μ) ≤ b n := by
    have hh := integral_mono (hInt n).norm (integrable_const (b n)) (h n)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using hh
  have hSum : Summable fun n => ∫ ω, ‖f n ω‖ ∂μ :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hIntegralBound hb
  refine ⟨?_, integral_tsum_of_summable_integral_norm hInt hSum⟩
  apply Integrable.of_bound (measurable_bounded_series f b hb hm h).aestronglyMeasurable (∑' n, b n)
  exact ae_of_all _ fun ω => norm_series_bound (fun n => f n ω) b hb (fun n => h n ω)

private theorem weighted_bound {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ)
    (hSize : ∀ n t ω, |X n t ω| ≤ 1) (n : ℕ) (t : ℝ) (ω : Ω) :
    ‖amplitude n * X n t ω‖ ≤ amplitude n := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (amplitude_pos n)]
  exact mul_le_of_le_one_right (amplitude_pos n).le (hSize n t ω)

private theorem fluctuation_bound {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ)
    (hSize : ∀ n t ω, |X n t ω| ≤ 1) (t : ℝ) (ω : Ω) :
    ‖fluctuation X t ω‖ ≤ 1 / 2 := by
  rw [← amplitude_hasSum.tsum_eq]
  exact norm_series_bound _ amplitude amplitude_hasSum.summable (fun n => weighted_bound X hSize n t ω)

private theorem intensity_bounds {Ω : Type*} (X : ℕ → ℝ → Ω → ℝ)
    (hSize : ∀ n t ω, |X n t ω| ≤ 1) (t : ℝ) (ω : Ω) :
    1 / 2 ≤ mixedIntensity X t ω ∧ mixedIntensity X t ω ≤ 3 / 2 := by
  have h := abs_le.mp (by simpa only [Real.norm_eq_abs] using fluctuation_bound X hSize t ω)
  unfold mixedIntensity
  constructor <;> linarith [h.1, h.2]

private theorem fluctuation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → ℝ → Ω → ℝ) (hMeas : ∀ n t, Measurable (X n t))
    (hSize : ∀ n t ω, |X n t ω| ≤ 1) (t : ℝ) :
    Measurable (fluctuation X t) :=
  measurable_bounded_series (fun n ω => amplitude n * X n t ω) amplitude amplitude_hasSum.summable
    (fun n => measurable_const.mul (hMeas n t)) (fun n ω => weighted_bound X hSize n t ω)

private theorem fluctuation_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℝ → Ω → ℝ)
    (hMeas : ∀ n t, Measurable (X n t)) (hSize : ∀ n t ω, |X n t ω| ≤ 1)
    (hMean : ∀ n t, (∫ ω, X n t ω ∂μ) = 0) (t : ℝ) :
    Integrable (fluctuation X t) μ ∧ (∫ ω, fluctuation X t ω ∂μ) = 0 := by
  have h := integrate_bounded_series μ (fun n ω => amplitude n * X n t ω) amplitude
    amplitude_hasSum.summable (fun n => measurable_const.mul (hMeas n t))
    (fun n ω => weighted_bound X hSize n t ω)
  refine ⟨h.1, ?_⟩
  change (∫ ω, (∑' n, amplitude n * X n t ω) ∂μ) = 0
  rw [← h.2]
  simp_rw [integral_const_mul, hMean, mul_zero, tsum_zero]

private theorem pair_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℝ → Ω → ℝ) (rate : ℕ → ℝ)
    (hMeas : ∀ n t, Measurable (X n t)) (hSize : ∀ n t ω, |X n t ω| ≤ 1)
    (hCorr : ∀ i j s t, (∫ ω, X i s ω * X j t ω ∂μ) =
      if j = i then Real.exp (-rate i * |s - t|) else 0) (s t : ℝ) :
    Integrable (fun ω => fluctuation X s ω * fluctuation X t ω) μ ∧
      (∫ ω, fluctuation X s ω * fluctuation X t ω ∂μ) = correlation rate (s - t) := by
  let f (i : ℕ) (ω : Ω) := (amplitude i * X i s ω) * fluctuation X t ω
  have hFMeas (i : ℕ) : Measurable (f i) :=
    (measurable_const.mul (hMeas i s)).mul (fluctuation_measurable X hMeas hSize t)
  have hFBound (i : ℕ) (ω : Ω) : ‖f i ω‖ ≤ amplitude i * (1 / 2) := by
    unfold f
    rw [norm_mul]
    exact mul_le_mul (weighted_bound X hSize i s ω) (fluctuation_bound X hSize t ω)
      (norm_nonneg _) (amplitude_pos i).le
  have hFS :=
    integrate_bounded_series μ f (fun i => amplitude i * (1 / 2))
      (amplitude_hasSum.summable.mul_right _) hFMeas hFBound
  have hFPoint : (fun ω => ∑' i, f i ω) = fun ω => fluctuation X s ω * fluctuation X t ω := by
    funext ω
    simp only [f, tsum_mul_right, fluctuation]
  rw [hFPoint] at hFS
  refine ⟨hFS.1, ?_⟩
  rw [← hFS.2]
  have hFIntegral (i : ℕ) :
      (∫ ω, f i ω ∂μ) = amplitude i ^ 2 * Real.exp (-rate i * |s - t|) := by
    let g (j : ℕ) (ω : Ω) := (amplitude i * X i s ω) * (amplitude j * X j t ω)
    have hGMeas (j : ℕ) : Measurable (g j) :=
      (measurable_const.mul (hMeas i s)).mul (measurable_const.mul (hMeas j t))
    have hGBound (j : ℕ) (ω : Ω) : ‖g j ω‖ ≤ amplitude i * amplitude j := by
      unfold g
      rw [norm_mul]
      exact mul_le_mul (weighted_bound X hSize i s ω) (weighted_bound X hSize j t ω)
        (norm_nonneg _) (amplitude_pos i).le
    have hGS := integrate_bounded_series μ g (fun j => amplitude i * amplitude j)
      (amplitude_hasSum.summable.mul_left _) hGMeas hGBound
    have hGPoint : (fun ω => ∑' j, g j ω) = f i := by
      funext ω
      simp only [g, tsum_mul_left, f, fluctuation]
    rw [hGPoint] at hGS
    rw [← hGS.2]
    have hInner (j : ℕ) :
        (∫ ω, g j ω ∂μ) = if j = i then amplitude i ^ 2 * Real.exp (-rate i * |s - t|) else 0 := by
      have hFactor : g j = fun ω => (amplitude i * amplitude j) * (X i s ω * X j t ω) := by
        funext ω
        unfold g
        ring
      rw [hFactor, integral_const_mul, hCorr]
      split
      · rename_i hEq
        subst j
        rw [pow_two]
      · rw [mul_zero]
    simp_rw [hInner]
    exact (hasSum_ite_eq i _).tsum_eq
  simp only [hFIntegral, correlation]

private theorem intensity_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → ℝ → Ω → ℝ) (rate : ℕ → ℝ)
    (hMeas : ∀ n t, Measurable (X n t)) (hSize : ∀ n t ω, |X n t ω| ≤ 1)
    (hMean : ∀ n t, (∫ ω, X n t ω ∂μ) = 0)
    (hCorr : ∀ i j s t, (∫ ω, X i s ω * X j t ω ∂μ) =
      if j = i then Real.exp (-rate i * |s - t|) else 0)
    (s t : ℝ) :
    (∫ ω, mixedIntensity X s ω ∂μ) = 1 ∧
      (∫ ω, mixedIntensity X s ω * mixedIntensity X t ω ∂μ) = 1 + correlation rate (s - t) := by
  have hc : Integrable (fun _ : Ω => (1 : ℝ)) μ := integrable_const 1
  obtain ⟨hS, hmS⟩ := fluctuation_expectation μ X hMeas hSize hMean s
  obtain ⟨hT, hmT⟩ := fluctuation_expectation μ X hMeas hSize hMean t
  obtain ⟨hP, hPvalue⟩ := pair_moments μ X rate hMeas hSize hCorr s t
  have hM : (∫ ω, mixedIntensity X s ω ∂μ) = 1 := by
    simp only [mixedIntensity, integral_add hc hS, integral_const, probReal_univ, smul_eq_mul, mul_one,
      hmS, add_zero]
  refine ⟨hM, ?_⟩
  have hFactor : (fun ω => mixedIntensity X s ω * mixedIntensity X t ω) =
      ((fun _ : Ω => (1 : ℝ)) + fluctuation X s + fluctuation X t) +
        (fun ω => fluctuation X s ω * fluctuation X t ω) := by
    funext ω
    simp only [Pi.add_apply, mixedIntensity]
    ring
  have hFirst : (∫ ω, 1 + fluctuation X s ω + fluctuation X t ω ∂μ) = 1 := by
    calc
      _ = (∫ ω, mixedIntensity X s ω ∂μ) + (∫ ω, fluctuation X t ω ∂μ) :=
        integral_add (hc.add hS) hT
      _ = 1 := by rw [hM, hmT, add_zero]
  rw [hFactor]
  calc
    _ = (∫ ω, 1 + fluctuation X s ω + fluctuation X t ω ∂μ) +
        (∫ ω, fluctuation X s ω * fluctuation X t ω ∂μ) :=
      integral_add ((hc.add hS).add hT) hP
    _ = _ := by rw [hFirst, hPvalue]

private theorem poisson_weight_hasSum (m a : ℝ) :
    HasSum (fun n : ℕ => Real.exp (-m) * (a ^ n / (n.factorial : ℝ)))
      (Real.exp (-m) * Real.exp a) := by
  simpa only [← Real.exp_eq_exp_ℝ] using
    (NormedSpace.expSeries_div_hasSum_exp a).mul_left (Real.exp (-m))

private theorem poisson_signed_expectation (m : ℝ) :
    HasSum (fun n => (-1 : ℝ) ^ n * poissonWeight m n) (Real.exp (-2 * m)) := by
  have h := poisson_weight_hasSum m (-m)
  rw [← Real.exp_add, show -m + -m = -2 * m by ring] at h
  convert h using 1
  funext n
  rw [poissonWeight, ← neg_one_mul m, mul_pow]
  ring

private theorem symbol_bounds (u : ℝ) : 0 ≤ oneSidedSymbol u ∧ oneSidedSymbol u ≤ 1 := by
  by_cases hu : 0 < u
  · have h : u ∈ Ioi (0 : ℝ) := hu
    rw [oneSidedSymbol, indicator_of_mem h]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.mpr hu.le)⟩
  · have h : u ∉ Ioi (0 : ℝ) := hu
    simp [oneSidedSymbol, indicator_of_notMem h]

private theorem symbol_mass : (∫ u, oneSidedSymbol u) = 1 := by
  change (∫ u : ℝ, (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x)) u) = 1
  rw [integral_indicator measurableSet_Ioi]
  exact integral_exp_neg_Ioi_zero

private theorem complex_rate_re (r : ℝ) : (complexRate r).re = -1 := by
  simp [complexRate, Complex.mul_re]

private theorem complex_rate_im (r : ℝ) : (complexRate r).im = 2 * Real.pi * r := by
  simp [complexRate, Complex.mul_im]

private theorem kernel_transform (r : ℝ) :
    (∫ u : ℝ in Ioi 0, Complex.exp (complexRate r * (u : ℂ))) = lagKernel r := by
  have hp : (complexRate r).re < 0 := by rw [complex_rate_re]; norm_num
  rw [integral_exp_mul_complex_Ioi hp]
  simp [lagKernel, div_eq_mul_inv]

private theorem one_sided_fourier (r : ℝ) :
    (∫ u : ℝ, (oneSidedSymbol u : ℂ) *
      Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ))) = lagKernel r := by
  have hEq (u : ℝ) :
      (oneSidedSymbol u : ℂ) * Complex.exp (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I * (u : ℂ)) =
        (Ioi (0 : ℝ)).indicator (fun v => Complex.exp (complexRate r * (v : ℂ))) u := by
    by_cases h : u ∈ Ioi (0 : ℝ)
    · rw [oneSidedSymbol, indicator_of_mem h, Complex.ofReal_exp, ← Complex.exp_add, indicator_of_mem h]
      congr 1
      unfold complexRate
      push_cast
      ring
    · rw [oneSidedSymbol, indicator_of_notMem h, Complex.ofReal_zero, zero_mul, indicator_of_notMem h]
  simp_rw [hEq]
  rw [integral_indicator measurableSet_Ioi, kernel_transform]

private theorem repulsion_formula (r : ℝ) :
    repulsion r = 1 / (1 + (2 * Real.pi) ^ 2 * r ^ 2) := by
  unfold repulsion lagKernel
  rw [norm_neg, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, one_div]
  congr 1
  rw [Complex.normSq_apply, complex_rate_re, complex_rate_im]
  ring

private theorem repulsion_bounds (r : ℝ) (hr : 1 ≤ r) :
    (1 / (1 + (2 * Real.pi) ^ 2)) / r ^ 2 ≤ repulsion r ∧
      repulsion r ≤ (1 / (2 * Real.pi) ^ 2) / r ^ 2 := by
  have hR : 1 ≤ r ^ 2 := one_le_pow₀ hr
  have hPi : 0 < (2 * Real.pi) ^ 2 := pow_pos (by linarith [Real.pi_pos]) _
  have hRpos : 0 < r ^ 2 := zero_lt_one.trans_le hR
  rw [repulsion_formula, div_div, div_div]
  constructor
  · apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  · apply one_div_le_one_div_of_le (by positivity)
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_179951.main := by
  exact ⟨arbitrarily_slow, fun rate => ⟨correlation_at_zero rate, correlation_nonneg rate⟩,
    @intensity_bounds, @intensity_moments, poisson_signed_expectation, ⟨symbol_bounds, symbol_mass⟩,
    one_sided_fourier, repulsion_formula, repulsion_bounds⟩
