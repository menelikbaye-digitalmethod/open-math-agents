import OMAStatements.S_mo_104900

/-!
# Proof for MathOverflow #104900 (Large deviations for sums of exponential random variables)

Computes the MGF and mean of `expMeasure r`, establishes a.s. summability and integrability of
`S = sum_{k >= 0} X_{R + k}`, bounds `E[exp(lambda * S)] <= exp((lambda / (1 - lambda / pi_R)) * E[S])`
via finite partial-sum MGFs and Fatou's lemma (`lintegral_liminf_le`), optimizes `lambda` in
Markov's inequality to prove `P(S > t) <= exp(-pi_R * (sqrt t - sqrt E[S])^2)` (with `eps = alpha`,
`C = 1`), and derives the matching single-term lower bound and exact large-deviation rate `-R^(1 + alpha)`.
-/

namespace OMA.P104900

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped ENNReal

-- Step 1: Integrals and tail probabilities of expMeasure

lemma expMeasure_Iio_zero {r : ℝ} (_hr : 0 < r) :
    expMeasure r (Set.Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio,
    lintegral_gammaPDF_of_nonpos le_rfl]

lemma expMeasure_Ioi {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real (Set.Ioi t) = Real.exp (-(r * t)) := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  rw [show Set.Ioi t = (Set.Iic t)ᶜ from Set.compl_Iic.symm,
    measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hr t, if_pos ht]
  ring

lemma integral_exp_mul_expMeasure {r u : ℝ} (hr : 0 < r) (hu : u < r) :
    Integrable (fun x : ℝ => Real.exp (u * x)) (expMeasure r) ∧
      ∫ x : ℝ, Real.exp (u * x) ∂(expMeasure r) = r / (r - u) := by
  have hru : 0 < r - u := sub_pos.mpr hu
  have hint_pos := integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hru
  simp only [sub_self, rpow_zero, one_mul, rpow_one, Gamma_one, mul_one] at hint_pos
  have hintOn : IntegrableOn (fun x : ℝ => Real.exp (-((r - u) * x))) (Set.Ioi 0) :=
    .of_integral_ne_zero (by rw [hint_pos]; positivity)
  have hintOn_Ici : IntegrableOn (fun x : ℝ => r * Real.exp (-((r - u) * x))) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hintOn.const_mul r
  have hint_Ici : ∫ x in Set.Ici (0 : ℝ), r * Real.exp (-((r - u) * x)) = r / (r - u) := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, hint_pos, mul_one_div]
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (u * x)) ∂(expMeasure r) =
      ENNReal.ofReal (r / (r - u)) := by
    rw [expMeasure, gammaMeasure,
      show gammaPDF 1 r = fun x => ENNReal.ofReal (gammaPDFReal 1 r x) from rfl,
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gammaPDFReal 1 r).ennreal_ofReal.aemeasurable
        ((measurable_const_mul u).exp.ennreal_ofReal).aemeasurable]
    have hfun : ∀ x : ℝ,
        ((fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 r x)) *
          fun x : ℝ => ENNReal.ofReal (Real.exp (u * x))) x =
        ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-((r - u) * x)) else 0) := by
      intro x
      change gammaPDF 1 r x * ENNReal.ofReal (Real.exp (u * x)) = _
      by_cases hx : 0 ≤ x
      · rw [gammaPDF_of_nonneg hx, if_pos hx, rpow_one, Gamma_one, div_one, sub_self,
          rpow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity),
          mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · rw [gammaPDF_of_neg (not_le.mp hx), if_neg hx, ENNReal.ofReal_zero, zero_mul]
    rw [lintegral_congr hfun, ← lintegral_add_compl _ measurableSet_Ici]
    have hleft : ∫⁻ x in (Set.Ici (0 : ℝ))ᶜ,
        ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-((r - u) * x)) else 0) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici.compl (g := fun _ => (0 : ℝ≥0∞))]
      · simp
      · intro x hx
        have hnot : ¬ 0 ≤ x := by simpa [Set.mem_compl_iff, Set.mem_Ici] using hx
        simp [hnot]
    have hright : ∫⁻ x in Set.Ici (0 : ℝ),
        ENNReal.ofReal (if 0 ≤ x then r * Real.exp (-((r - u) * x)) else 0) =
        ENNReal.ofReal (r / (r - u)) := by
      rw [setLIntegral_congr_fun measurableSet_Ici (g := fun x => ENNReal.ofReal (r * Real.exp (-((r - u) * x))))
        (fun x hx => by simp [Set.mem_Ici.mp hx])]
      rw [← ofReal_integral_eq_lintegral_ofReal hintOn_Ici
        (ae_of_all _ fun x => by positivity), hint_Ici]
    rw [hright, hleft, add_zero]
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (u * x)) (expMeasure r) :=
    (measurable_const_mul u).exp.aestronglyMeasurable
  have hfin : HasFiniteIntegral (fun x : ℝ => Real.exp (u * x)) (expMeasure r) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (Real.exp_pos _).le), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hmeas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le) hmeas,
    hlint, ENNReal.toReal_ofReal (by positivity)]

lemma integral_id_expMeasure {r : ℝ} (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (expMeasure r) ∧
      ∫ x : ℝ, x ∂(expMeasure r) = 1 / r := by
  have hint_pos := integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := r) (by norm_num) hr
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one] at hint_pos
  have hG2 : Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Gamma_add_one one_ne_zero, Gamma_one, one_mul]
  rw [hG2, mul_one, show (1 / r) ^ (2 : ℝ) = (1 / r) ^ (2 : ℕ) by exact rpow_two (1 / r)] at hint_pos
  have hintOn : IntegrableOn (fun x : ℝ => x * Real.exp (-(r * x))) (Set.Ioi 0) :=
    .of_integral_ne_zero (by rw [hint_pos]; positivity)
  have hintOn_Ici : IntegrableOn (fun x : ℝ => r * (x * Real.exp (-(r * x)))) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hintOn.const_mul r
  have hint_Ici : ∫ x in Set.Ici (0 : ℝ), r * (x * Real.exp (-(r * x))) = 1 / r := by
    rw [integral_Ici_eq_integral_Ioi, integral_const_mul, hint_pos]
    field_simp
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (max x 0) ∂(expMeasure r) = ENNReal.ofReal (1 / r) := by
    rw [expMeasure, gammaMeasure,
      show gammaPDF 1 r = fun x => ENNReal.ofReal (gammaPDFReal 1 r x) from rfl,
      lintegral_withDensity_eq_lintegral_mul₀
        (measurable_gammaPDFReal 1 r).ennreal_ofReal.aemeasurable
        ((measurable_id'.max (measurable_const (a := (0 : ℝ)))).ennreal_ofReal).aemeasurable]
    have hfun : ∀ x : ℝ,
        ((fun x : ℝ => ENNReal.ofReal (gammaPDFReal 1 r x)) *
          fun x : ℝ => ENNReal.ofReal (max x (0 : ℝ))) x =
        ENNReal.ofReal (if 0 ≤ x then r * (x * Real.exp (-(r * x))) else 0) := by
      intro x
      change gammaPDF 1 r x * ENNReal.ofReal (max x 0) = _
      by_cases hx : 0 ≤ x
      · rw [gammaPDF_of_nonneg hx, if_pos hx, max_eq_left hx, rpow_one, Gamma_one, div_one,
          sub_self, rpow_zero, mul_one, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      · rw [gammaPDF_of_neg (not_le.mp hx), if_neg hx, ENNReal.ofReal_zero, zero_mul]
    rw [lintegral_congr hfun, ← lintegral_add_compl _ measurableSet_Ici]
    have hleft : ∫⁻ x in (Set.Ici (0 : ℝ))ᶜ,
        ENNReal.ofReal (if 0 ≤ x then r * (x * Real.exp (-(r * x))) else 0) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici.compl (g := fun _ => (0 : ℝ≥0∞))]
      · simp
      · intro x hx
        have hnot : ¬ 0 ≤ x := by simpa [Set.mem_compl_iff, Set.mem_Ici] using hx
        simp [hnot]
    have hright : ∫⁻ x in Set.Ici (0 : ℝ),
        ENNReal.ofReal (if 0 ≤ x then r * (x * Real.exp (-(r * x))) else 0) =
        ENNReal.ofReal (1 / r) := by
      rw [setLIntegral_congr_fun measurableSet_Ici
        (g := fun x => ENNReal.ofReal (r * (x * Real.exp (-(r * x)))))
        (fun x hx => by simp [Set.mem_Ici.mp hx])]
      have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ici (0 : ℝ))), 0 ≤ r * (x * Real.exp (-(r * x))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
        exact mul_nonneg hr.le (mul_nonneg (Set.mem_Ici.mp hx) (Real.exp_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal hintOn_Ici hnn, hint_Ici]
    rw [hright, hleft, add_zero]
  have hae_nonneg : ∀ᵐ x ∂(expMeasure r), 0 ≤ x := by
    have h_eq : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Set.Iio 0 := by ext a; simp
    rw [ae_iff, h_eq]
    exact expMeasure_Iio_zero hr
  have hae_max : (fun x : ℝ => x) =ᵐ[expMeasure r] fun x : ℝ => max x (0 : ℝ) := by
    filter_upwards [hae_nonneg] with x hx
    exact (max_eq_left hx).symm
  have hmeas_max : AEStronglyMeasurable (fun x : ℝ => max x (0 : ℝ)) (expMeasure r) :=
    (measurable_id'.max (measurable_const (a := (0 : ℝ)))).aestronglyMeasurable
  have hnn : ∀ x : ℝ, 0 ≤ max x (0 : ℝ) := fun x => le_max_right x 0
  have hfin_max : HasFiniteIntegral (fun x : ℝ => max x (0 : ℝ)) (expMeasure r) := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn), hlint]
    exact ENNReal.ofReal_lt_top
  have hint_max : Integrable (fun x : ℝ => max x (0 : ℝ)) (expMeasure r) := ⟨hmeas_max, hfin_max⟩
  refine ⟨hint_max.congr hae_max.symm, ?_⟩
  rw [integral_congr_ae hae_max,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) hmeas_max,
    hlint, ENNReal.toReal_ofReal (by positivity)]

-- Step 2: Transfer via HasLaw to random variables on (Ω, μ)

lemma ae_nonneg_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} {r : ℝ} (hr : 0 < r) (hY : HasLaw Y (expMeasure r) μ) :
    ∀ᵐ ω ∂μ, 0 ≤ Y ω := by
  have hp : MeasurableSet {x : ℝ | ¬ (0 : ℝ) ≤ x} := by
    rw [show {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio (0 : ℝ) from by ext x; simp]
    exact measurableSet_Iio
  have h_eq : {x : ℝ | ¬ (0 : ℝ) ≤ x} = Set.Iio (0 : ℝ) := by ext x; simp
  rw [ae_iff, hY.measure_eq hp, h_eq]
  exact expMeasure_Iio_zero hr

lemma integrable_and_integral_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hYm : Measurable Y) {r : ℝ} (hr : 0 < r) (hY : HasLaw Y (expMeasure r) μ) :
    Integrable Y μ ∧ ∫ ω, Y ω ∂μ = 1 / r := by
  obtain ⟨hint, heq⟩ := integral_id_expMeasure hr
  have hmap : Integrable (fun x : ℝ => x) (μ.map Y) := by rwa [hY.map_eq]
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hYm.aemeasurable).mp hmap, ?_⟩
  have hid : ∫ ω, id (Y ω) ∂μ = 1 / r := by
    rw [← integral_map hYm.aemeasurable aestronglyMeasurable_id, hY.map_eq]
    exact heq
  exact hid

lemma integrable_and_mgf_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y : Ω → ℝ} (hYm : Measurable Y) {r u : ℝ} (hr : 0 < r) (hu : u < r)
    (hY : HasLaw Y (expMeasure r) μ) :
    Integrable (fun ω => Real.exp (u * Y ω)) μ ∧ mgf Y μ u = r / (r - u) := by
  obtain ⟨hint, heq⟩ := integral_exp_mul_expMeasure hr hu
  have hmap : Integrable (fun x : ℝ => Real.exp (u * x)) (μ.map Y) := by rwa [hY.map_eq]
  have hcomp : Integrable (fun ω => Real.exp (u * Y ω)) μ :=
    (integrable_map_measure ((measurable_const_mul u).exp.aestronglyMeasurable)
      hYm.aemeasurable).mp hmap
  refine ⟨hcomp, ?_⟩
  dsimp [mgf]
  rw [← integral_map hYm.aemeasurable ((measurable_const_mul u).exp.aestronglyMeasurable),
    hY.map_eq, heq]

-- Step 3: Infinite series S, summability, integrability, mean, MGF, and Chernoff bound

lemma summable_inv_rpow {α : ℝ} (hα : 0 < α) (R : ℕ) :
    Summable (fun k : ℕ => (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + α))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  have h2 := (summable_nat_add_iff R).mpr h1
  simpa [one_div, Nat.add_comm] using h2

lemma tail_mean_pos {α : ℝ} (hα : 0 < α) {R : ℕ} (hR : 1 ≤ R) :
    0 < ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α) := by
  have hs := summable_inv_rpow hα R
  have h0 : 0 < (1 : ℝ) / ((R + 0 : ℕ) : ℝ) ^ (1 + α) := by
    have hRp : (0 : ℝ) < ((R + 0 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R + 0)
    positivity
  exact lt_of_lt_of_le h0 (hs.le_tsum 0 fun k _ => by positivity)

lemma tail_sum_integrable_and_mean
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    {X : ℕ → Ω → ℝ} (h_meas : ∀ j, Measurable (X j))
    (h_law : ∀ j : ℕ, R ≤ j → HasLaw (X j) (expMeasure ((j : ℝ) ^ (1 + α))) μ) :
    let S : Ω → ℝ := fun ω => ∑' k : ℕ, X (R + k) ω
    (∀ᵐ ω ∂μ, ∀ k : ℕ, 0 ≤ X (R + k) ω) ∧
    (∀ᵐ ω ∂μ, Summable (fun k : ℕ => X (R + k) ω)) ∧
    Integrable S μ ∧
    ∫ ω, S ω ∂μ = ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α) := by
  intro S
  have hπ_pos : ∀ k : ℕ, 0 < ((R + k : ℕ) : ℝ) ^ (1 + α) := fun k => by
    have : (0 : ℝ) < ((R + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < R + k)
    positivity
  have h_nn_k : ∀ k : ℕ, ∀ᵐ ω ∂μ, 0 ≤ X (R + k) ω := fun k =>
    ae_nonneg_of_hasLaw (hπ_pos k) (h_law (R + k) (by omega))
  have h_nn : ∀ᵐ ω ∂μ, ∀ k : ℕ, 0 ≤ X (R + k) ω := ae_all_iff.mpr h_nn_k
  have h_int_k : ∀ k : ℕ, Integrable (X (R + k)) μ ∧
      ∫ ω, X (R + k) ω ∂μ = 1 / ((R + k : ℕ) : ℝ) ^ (1 + α) := fun k =>
    integrable_and_integral_of_hasLaw (h_meas (R + k)) (hπ_pos k) (h_law (R + k) (by omega))
  have h_sum_means : Summable (fun k : ℕ => (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) :=
    summable_inv_rpow hα R
  have h_enorm_k : ∀ k : ℕ, ∫⁻ ω, ‖X (R + k) ω‖ₑ ∂μ =
      ENNReal.ofReal ((1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) := by
    intro k
    have hnorm : ∫ ω, ‖X (R + k) ω‖ ∂μ = ∫ ω, X (R + k) ω ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h_nn_k k] with ω hω
      exact Real.norm_of_nonneg hω
    rw [← ofReal_integral_norm_eq_lintegral_enorm (h_int_k k).1, hnorm, (h_int_k k).2]
  have h_tsum_enorm : (∑' k : ℕ, ∫⁻ ω, ‖X (R + k) ω‖ₑ ∂μ) =
      ENNReal.ofReal (∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) := by
    simp_rw [h_enorm_k]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) h_sum_means).symm
  have h_tsum_lt_top : (∑' k : ℕ, ∫⁻ ω, ‖X (R + k) ω‖ₑ ∂μ) ≠ ⊤ := by
    rw [h_tsum_enorm]
    exact ENNReal.ofReal_ne_top
  have h_lint_tsum : ∫⁻ ω, (∑' k : ℕ, ‖X (R + k) ω‖ₑ) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun k => (h_meas (R + k)).enorm.aemeasurable)]
    exact lt_top_iff_ne_top.mpr h_tsum_lt_top
  have h_ae_enorm_lt : ∀ᵐ ω ∂μ, (∑' k : ℕ, ‖X (R + k) ω‖ₑ) < ⊤ := ae_lt_top'
    (Measurable.tsum fun k => (h_meas (R + k)).enorm).aemeasurable h_lint_tsum.ne
  have h_summable : ∀ᵐ ω ∂μ, Summable (fun k : ℕ => X (R + k) ω) := by
    filter_upwards [h_ae_enorm_lt] with ω hω
    simp_rw [enorm_eq_nnnorm] at hω
    have hs_nn : Summable (fun k : ℕ => (‖X (R + k) ω‖₊ : ℝ)) :=
      NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hω.ne)
    exact Summable.of_norm (by simpa using hs_nn)
  have h_S_meas : AEStronglyMeasurable S μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (Finset.measurable_sum (Finset.range N) fun k _ => h_meas (R + k)).aestronglyMeasurable) ?_
    filter_upwards [h_summable] with ω hω
    exact hω.hasSum.tendsto_sum_nat
  have h_S_fin : HasFiniteIntegral S μ := by
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h_lint_tsum
    filter_upwards [h_summable] with ω _
    exact enorm_tsum_le_tsum_enorm
  have h_int_eq : ∫ ω, S ω ∂μ = ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α) := by
    change ∫ ω, (∑' k : ℕ, X (R + k) ω) ∂μ = _
    rw [integral_tsum (fun k => (h_meas (R + k)).aestronglyMeasurable) h_tsum_lt_top]
    refine tsum_congr fun k => (h_int_k k).2
  exact ⟨h_nn, h_summable, ⟨h_S_meas, h_S_fin⟩, h_int_eq⟩

lemma exp_mgf_bound_of_sum
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {R : ℕ} (hR : 1 ≤ R)
    {X : ℕ → Ω → ℝ} (h_meas : ∀ j, Measurable (X j)) (h_indep : iIndepFun X μ)
    (h_law : ∀ j : ℕ, R ≤ j → HasLaw (X j) (expMeasure ((j : ℝ) ^ (1 + α))) μ)
    {t : ℝ} (ht : ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α) < t) :
    let S : Ω → ℝ := fun ω => ∑' k : ℕ, X (R + k) ω
    let m : ℝ := ∑' k : ℕ, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)
    μ.real {ω | t < S ω} ≤ Real.exp (-((R : ℝ) ^ (1 + α)) * (Real.sqrt t - Real.sqrt m) ^ 2) := by
  intro S m
  have hm_pos : 0 < m := tail_mean_pos hα hR
  have ht_pos : 0 < t := lt_trans hm_pos ht
  set πR : ℝ := (R : ℝ) ^ (1 + α)
  have hπR_pos : 0 < πR := by
    have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
    positivity
  set lam : ℝ := πR * (1 - Real.sqrt (m / t))
  have hmt_lt : m / t < 1 := (div_lt_one ht_pos).mpr ht
  have hsqrt_lt : Real.sqrt (m / t) < 1 := by
    calc Real.sqrt (m / t) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hmt_lt
      _ = 1 := Real.sqrt_one
  have hsqrt_pos : 0 < Real.sqrt (m / t) := Real.sqrt_pos.mpr (div_pos hm_pos ht_pos)
  have hlam_nonneg : 0 ≤ lam := mul_nonneg hπR_pos.le (sub_nonneg.mpr hsqrt_lt.le)
  have hlam_lt : lam < πR := by
    dsimp [lam]
    nlinarith
  have hπ_ge : ∀ k : ℕ, πR ≤ ((R + k : ℕ) : ℝ) ^ (1 + α) := fun k => by
    dsimp [πR]
    gcongr
    exact_mod_cast (by omega : R ≤ R + k)
  obtain ⟨h_nn, h_summable, _, _⟩ := tail_sum_integrable_and_mean μ hα hR h_meas h_law
  have h_sum_means : Summable (fun k : ℕ => (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) :=
    summable_inv_rpow hα R
  let SN : ℕ → Ω → ℝ := fun N ω => ∑ k ∈ Finset.range N, X (R + k) ω
  have h_mgf_SN : ∀ N : ℕ,
      mgf (SN N) μ lam ≤ Real.exp ((lam / (1 - lam / πR)) * m) := by
    intro N
    have h_eq_Ico : SN N = ∑ j ∈ Finset.Ico R (R + N), X j := by
      ext ω
      dsimp [SN]
      rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range]
      simp
    rw [h_eq_Ico, h_indep.mgf_sum h_meas]
    have h_factor_le : ∀ j ∈ Finset.Ico R (R + N),
        mgf (X j) μ lam ≤ Real.exp ((lam / (1 - lam / πR)) * (1 / (j : ℝ) ^ (1 + α))) := by
      intro j hj
      have hjR : R ≤ j := (Finset.mem_Ico.mp hj).1
      have hπj_pos : 0 < (j : ℝ) ^ (1 + α) := by
        have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
        positivity
      have hπj_ge : πR ≤ (j : ℝ) ^ (1 + α) := by
        have hk := hπ_ge (j - R)
        rwa [Nat.add_sub_cancel' hjR] at hk
      have hlam_j : lam < (j : ℝ) ^ (1 + α) := lt_of_lt_of_le hlam_lt hπj_ge
      rw [(integrable_and_mgf_of_hasLaw (h_meas j) hπj_pos hlam_j (h_law j hjR)).2]
      set πj : ℝ := (j : ℝ) ^ (1 + α)
      set u : ℝ := lam / πj
      have hu_nonneg : 0 ≤ u := div_nonneg hlam_nonneg hπj_pos.le
      have hu_le : u ≤ lam / πR := by
        exact div_le_div_of_nonneg_left hlam_nonneg hπR_pos hπj_ge
      have h1u_pos : 0 < 1 - u := by
        rw [sub_pos, div_lt_one hπj_pos]
        exact hlam_j
      have h1R_pos : 0 < 1 - lam / πR := by
        rw [sub_pos, div_lt_one hπR_pos]
        exact hlam_lt
      have h_eq_inv : πj / (πj - lam) = 1 + u / (1 - u) := by
        dsimp [u]
        have : πj - lam ≠ 0 := sub_ne_zero.mpr hlam_j.ne'
        field_simp
        ring
      have h_le_exp : 1 + u / (1 - u) ≤ Real.exp (u / (1 - u)) := by
        simpa [add_comm] using Real.add_one_le_exp (u / (1 - u))
      have h_exp_mono : u / (1 - u) ≤ (lam / (1 - lam / πR)) * (1 / πj) := by
        have h_eq_rhs : (lam / (1 - lam / πR)) * (1 / πj) = u / (1 - lam / πR) := by
          dsimp [u]; ring
        rw [h_eq_rhs]
        exact div_le_div_of_nonneg_left hu_nonneg h1R_pos (sub_le_sub_left hu_le 1)
      exact le_trans (le_trans h_eq_inv.le h_le_exp) (Real.exp_le_exp.mpr h_exp_mono)
    calc ∏ j ∈ Finset.Ico R (R + N), mgf (X j) μ lam
        ≤ ∏ j ∈ Finset.Ico R (R + N),
            Real.exp ((lam / (1 - lam / πR)) * (1 / (j : ℝ) ^ (1 + α))) := by
          refine Finset.prod_le_prod (fun j _ => mgf_nonneg) h_factor_le
      _ = Real.exp (∑ j ∈ Finset.Ico R (R + N),
            (lam / (1 - lam / πR)) * (1 / (j : ℝ) ^ (1 + α))) := by
          rw [← Real.exp_sum]
      _ = Real.exp ((lam / (1 - lam / πR)) *
            ∑ k ∈ Finset.range N, (1 : ℝ) / ((R + k : ℕ) : ℝ) ^ (1 + α)) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ Real.exp ((lam / (1 - lam / πR)) * m) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (div_nonneg hlam_nonneg ?_))
          · exact h_sum_means.sum_le_tsum _ fun k _ => by positivity
          · rw [sub_nonneg, div_le_one hπR_pos]; exact hlam_lt.le
  have h_SN_meas : ∀ N : ℕ, Measurable (SN N) := fun N =>
    Finset.measurable_sum (Finset.range N) fun k _ => h_meas (R + k)
  have h_lint_SN : ∀ N : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * SN N ω)) ∂μ ≤
        ENNReal.ofReal (Real.exp ((lam / (1 - lam / πR)) * m)) := by
    intro N
    have h_int_SN : Integrable (fun ω => Real.exp (lam * SN N ω)) μ := by
      have h_eq : (fun ω => Real.exp (lam * SN N ω)) =
          fun ω => Real.exp (lam * (∑ j ∈ Finset.Ico R (R + N), X j) ω) := by
        ext ω; dsimp [SN]; rw [Finset.sum_apply, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      rw [h_eq]
      refine h_indep.integrable_exp_mul_sum h_meas fun j hj => ?_
      have hjR : R ≤ j := (Finset.mem_Ico.mp hj).1
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
      have hπj_pos : 0 < (j : ℝ) ^ (1 + α) := rpow_pos_of_pos hjpos (1 + α)
      have hlam_j : lam < (j : ℝ) ^ (1 + α) := by
        refine lt_of_lt_of_le hlam_lt ?_
        have := hπ_ge (j - R)
        rwa [Nat.add_sub_cancel' hjR] at this
      exact (integrable_and_mgf_of_hasLaw (h_meas j) hπj_pos hlam_j (h_law j hjR)).1
    rw [← ofReal_integral_eq_lintegral_ofReal h_int_SN (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (h_mgf_SN N)
  have h_lim_exp : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (lam * SN N ω)))
      atTop (nhds (ENNReal.ofReal (Real.exp (lam * S ω)))) := by
    filter_upwards [h_summable] with ω hω
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const_mul lam))).continuousAt.tendsto.comp
      hω.hasSum.tendsto_sum_nat
  have h_lint_S : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * S ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((lam / (1 - lam / πR)) * m)) := by
    have h_liminf_eq : (fun ω => ENNReal.ofReal (Real.exp (lam * S ω))) =ᵐ[μ]
        fun ω => Filter.liminf (fun N : ℕ => ENNReal.ofReal (Real.exp (lam * SN N ω))) atTop := by
      filter_upwards [h_lim_exp] with ω hω
      exact hω.liminf_eq.symm
    rw [lintegral_congr_ae h_liminf_eq]
    calc ∫⁻ ω, Filter.liminf (fun N : ℕ => ENNReal.ofReal (Real.exp (lam * SN N ω))) atTop ∂μ
        ≤ Filter.liminf (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * SN N ω)) ∂μ) atTop :=
          lintegral_liminf_le fun N => (measurable_const_mul lam |>.comp (h_SN_meas N)).exp.ennreal_ofReal
      _ ≤ ENNReal.ofReal (Real.exp ((lam / (1 - lam / πR)) * m)) := by
          refine liminf_le_of_le ?_ fun b hb => ?_
          · exact ⟨0, Eventually.of_forall fun _ => by simp⟩
          · obtain ⟨N, hN⟩ := hb.exists
            exact hN.trans (h_lint_SN N)
  have h_S_meas : AEStronglyMeasurable (fun ω => Real.exp (lam * S ω)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N => (Real.continuous_exp.comp (continuous_const_mul lam)).measurable.comp
        (h_SN_meas N) |>.aestronglyMeasurable) ?_
    filter_upwards [h_summable] with ω hω
    exact (Real.continuous_exp.comp (continuous_const_mul lam)).continuousAt.tendsto.comp
      hω.hasSum.tendsto_sum_nat
  have h_S_int : Integrable (fun ω => Real.exp (lam * S ω)) μ := by
    refine ⟨h_S_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact lt_of_le_of_lt h_lint_S ENNReal.ofReal_lt_top
  have h_mgf_S : mgf S μ lam ≤ Real.exp ((lam / (1 - lam / πR)) * m) := by
    dsimp [mgf]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) h_S_meas,
      ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ENNReal.ofReal_toReal (lt_of_le_of_lt h_lint_S ENNReal.ofReal_lt_top).ne]
    exact h_lint_S
  have h_chernoff : μ.real {ω | t ≤ S ω} ≤
      Real.exp (-lam * t) * Real.exp ((lam / (1 - lam / πR)) * m) :=
    (measure_ge_le_exp_mul_mgf t hlam_nonneg h_S_int).trans
      (mul_le_mul_of_nonneg_left h_mgf_S (Real.exp_pos _).le)
  have h_sub : μ.real {ω | t < S ω} ≤ μ.real {ω | t ≤ S ω} :=
    measureReal_mono (fun ω (hω : t < S ω) => (le_of_lt hω : t ≤ S ω))
  refine h_sub.trans (h_chernoff.trans ?_)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h_alg : -lam * t + (lam / (1 - lam / πR)) * m =
      -πR * (Real.sqrt t - Real.sqrt m) ^ 2 := by
    have hsqrt_div : Real.sqrt (m / t) = Real.sqrt m / Real.sqrt t :=
      Real.sqrt_div hm_pos.le t
    have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hm_sq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm_pos.le
    have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hsm0 : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
    have h1_sub : 1 - lam / πR = Real.sqrt m / Real.sqrt t := by
      dsimp [lam]
      rw [mul_div_cancel_left₀ _ hπR_pos.ne', hsqrt_div]
      ring
    rw [h1_sub]
    dsimp [lam]
    rw [hsqrt_div]
    field_simp
    nlinarith [ht_sq, hm_sq]
  exact h_alg.le

end OMA.P104900

theorem OMA.solution : type_of% @OMA.S_mo_104900.main := by
  intro Ω _ μ _ α hα R hR X h_meas h_indep h_law S
  obtain ⟨h_nn, h_summable, hS_int, hS_mean⟩ :=
    OMA.P104900.tail_sum_integrable_and_mean μ hα hR h_meas h_law
  have hm_pos : 0 < ∫ ω, S ω ∂μ := by
    rw [hS_mean]
    exact OMA.P104900.tail_mean_pos hα hR
  have h_sharp : ∀ t : ℝ, ∫ ω, S ω ∂μ < t →
      μ.real {ω | t < S ω} ≤
        Real.exp (-((R : ℝ) ^ (1 + α)) * (Real.sqrt t - Real.sqrt (∫ ω, S ω ∂μ)) ^ 2) := by
    intro t ht
    rw [hS_mean] at ht ⊢
    exact OMA.P104900.exp_mgf_bound_of_sum μ hα hR h_meas h_indep h_law ht
  have h_delta : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℝ, 4 * (∫ ω, S ω ∂μ) ≤ δ ^ 2 * t →
      μ.real {ω | t < S ω} ≤ Real.exp (-(1 - δ) * ((R : ℝ) ^ (1 + α)) * t) := by
    intro δ hδ t ht
    have hδ0 : 0 < δ := hδ.1
    have hδ1 : δ < 1 := hδ.2
    have h_m_lt_t : ∫ ω, S ω ∂μ < t := by
      have hδ2 : δ ^ 2 < 1 := by nlinarith
      nlinarith
    refine (h_sharp t h_m_lt_t).trans (Real.exp_le_exp.mpr ?_)
    have hπR_nn : 0 ≤ (R : ℝ) ^ (1 + α) := by positivity
    have ht_nn : 0 ≤ t := by linarith
    have hm_nn : 0 ≤ ∫ ω, S ω ∂μ := hm_pos.le
    have h_sqrt_le : 2 * Real.sqrt (∫ ω, S ω ∂μ) ≤ δ * Real.sqrt t := by
      have h1 : Real.sqrt (4 * ∫ ω, S ω ∂μ) ≤ Real.sqrt (δ ^ 2 * t) :=
        Real.sqrt_le_sqrt ht
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg δ),
        show Real.sqrt 4 = 2 by norm_num, Real.sqrt_sq hδ0.le] at h1
      exact h1
    have h_diff_ge : (1 - δ / 2) * Real.sqrt t ≤
        Real.sqrt t - Real.sqrt (∫ ω, S ω ∂μ) := by linarith
    have h_sq_ge : (1 - δ) * t ≤ (Real.sqrt t - Real.sqrt (∫ ω, S ω ∂μ)) ^ 2 := by
      have h12 : 0 ≤ (1 - δ / 2) * Real.sqrt t :=
        mul_nonneg (by linarith) (Real.sqrt_nonneg t)
      have hsq1 := pow_le_pow_left₀ h12 h_diff_ge 2
      rw [mul_pow, Real.sq_sqrt ht_nn] at hsq1
      have hsq2 : (1 - δ) * t ≤ (1 - δ / 2) ^ 2 * t := by
        nlinarith [sq_nonneg δ]
      exact hsq2.trans hsq1
    nlinarith
  have h_lower : ∀ t : ℝ, 0 ≤ t →
      Real.exp (-((R : ℝ) ^ (1 + α)) * t) ≤ μ.real {ω | t < S ω} := by
    intro t ht
    have hπR_pos : 0 < (R : ℝ) ^ (1 + α) := by
      have : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
      positivity
    have h_law_R := (h_law R le_rfl).measureReal_eq measurableSet_Ioi (p := fun x => t < x)
    have h_exp_R : μ.real {ω | t < X R ω} = Real.exp (-((R : ℝ) ^ (1 + α)) * t) := by
      have heq : {ω | t < X R ω} = {ω | X R ω ∈ Set.Ioi t} := rfl
      rw [h_law_R]
      exact (OMA.P104900.expMeasure_Ioi hπR_pos ht).trans (by ring_nf)
    rw [← h_exp_R, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
    refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ _) (MeasureTheory.measure_mono_ae ?_)
    filter_upwards [h_nn, h_summable] with ω hnn hsum hlt
    have hle : X R ω ≤ S ω := by
      have := hsum.le_tsum 0 fun k _ => hnn k
      simpa [Nat.add_zero] using this
    exact lt_of_lt_of_le hlt hle
  have h_tendsto : Filter.Tendsto
      (fun t : ℝ => (1 / t) * Real.log (μ.real {ω | t < S ω}))
      Filter.atTop (nhds (-((R : ℝ) ^ (1 + α)))) := by
    set πR : ℝ := (R : ℝ) ^ (1 + α)
    set m : ℝ := ∫ ω, S ω ∂μ
    have h_ub : Filter.Tendsto (fun t : ℝ => -πR * (1 - Real.sqrt (m / t)) ^ 2)
        Filter.atTop (nhds (-πR)) := by
      have hmt : Filter.Tendsto (fun t : ℝ => m / t) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop Filter.tendsto_id
      have hsq : Filter.Tendsto (fun t : ℝ => Real.sqrt (m / t)) Filter.atTop (nhds (Real.sqrt 0)) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp hmt
      rw [Real.sqrt_zero] at hsq
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsq).pow 2
      have h3 := (tendsto_const_nhds (x := -πR)).mul h2
      simpa using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht1
      have ht0 : 0 < t := by linarith
      have h_low := h_lower t ht0.le
      have h_pos_prob : 0 < μ.real {ω | t < S ω} :=
        lt_of_lt_of_le (Real.exp_pos _) h_low
      have h_log : -πR * t ≤ Real.log (μ.real {ω | t < S ω}) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h_low
      have h_mul := mul_le_mul_of_nonneg_left h_log (one_div_nonneg.mpr ht0.le)
      calc -πR = (1 / t) * (-πR * t) := by field_simp
        _ ≤ (1 / t) * Real.log (μ.real {ω | t < S ω}) := h_mul
    · filter_upwards [Filter.eventually_gt_atTop (max m 1)] with t ht
      have hmt : m < t := lt_of_le_of_lt (le_max_left _ _) ht
      have ht1 : 1 < t := lt_of_le_of_lt (le_max_right _ _) ht
      have ht0 : 0 < t := by linarith
      have h_up := h_sharp t hmt
      have h_pos_prob : 0 < μ.real {ω | t < S ω} :=
        lt_of_lt_of_le (Real.exp_pos _) (h_lower t ht0.le)
      have h_log : Real.log (μ.real {ω | t < S ω}) ≤
          -πR * (Real.sqrt t - Real.sqrt m) ^ 2 := by
        simpa [Real.log_exp] using Real.log_le_log h_pos_prob h_up
      have h_mul := mul_le_mul_of_nonneg_left h_log (one_div_nonneg.mpr ht0.le)
      refine h_mul.trans_eq ?_
      have hsqrt_div : Real.sqrt (m / t) = Real.sqrt m / Real.sqrt t :=
        Real.sqrt_div hm_pos.le t
      have ht_sq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
      have hst0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      rw [hsqrt_div]
      field_simp
      rw [ht_sq]
      ring
  exact ⟨hS_int, hS_mean, hm_pos, h_sharp, h_delta, h_lower, h_tendsto⟩
