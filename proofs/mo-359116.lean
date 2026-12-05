import OMAStatements.S_mo_359116

/-!
# Proof that the Littlewood-Paley vertical square function is unbounded on L^infinity

Uses the lacunary indicator function
  f = (⋃ k : ℕ, [1000 ^ (k + 1), 100 * 1000 ^ (k + 1)]).indicator 1.
For every x ∈ [0, 1] and every k : ℕ, on the scale interval t ∈ (2 * 1000 ^ (k + 1), 3 * 1000 ^ (k + 1))
we obtain t * ∂_t W_t f(x) ≥ 1 / 20 via differentiation under the integral sign and explicit
antiderivative bounds, yielding a constant contribution ≥ 1 / 1200 per dyadic band to
∫₀^∞ t (∂_t W_t f(x))² dt and hence verticalSquare f x = ⊤ on [0, 1].
-/

namespace OMA.S_mo_359116.Proof

open OMA.S_mo_359116 MeasureTheory Set Real Filter
open scoped Topology ENNReal

private def band (k : ℕ) : Set ℝ :=
  Set.Icc ((1000 : ℝ) ^ (k + 1)) (100 * (1000 : ℝ) ^ (k + 1))

private def supportS : Set ℝ :=
  ⋃ k : ℕ, band k

private noncomputable def counterexF : ℝ → ℝ :=
  supportS.indicator (fun _ => 1)

private lemma measurableSet_supportS : MeasurableSet supportS :=
  MeasurableSet.iUnion (fun _ => measurableSet_Icc)

private lemma measurable_counterexF : Measurable counterexF :=
  measurable_const.indicator measurableSet_supportS

private lemma norm_counterexF_le (y : ℝ) : ‖counterexF y‖ ≤ 1 := by
  by_cases hy : y ∈ supportS <;> simp [counterexF, hy]

private lemma memLp_counterexF : MemLp counterexF ⊤ volume :=
  memLp_top_of_bound measurable_counterexF.aestronglyMeasurable 1
    (Eventually.of_forall norm_counterexF_le)

private lemma counterexF_eq_one_of_mem_band {k : ℕ} {y : ℝ} (hy : y ∈ band k) :
    counterexF y = 1 :=
  Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨k, hy⟩) _

private lemma counterexF_ne_zero_of_not_mem_band {k : ℕ} {y : ℝ} (hyk : y ∉ band k)
    (hfy : counterexF y ≠ 0) :
    (0 ≤ y ∧ y ≤ (1 / 10 : ℝ) * (1000 : ℝ) ^ (k + 1)) ∨ (1000 : ℝ) ^ (k + 2) ≤ y := by
  have hyS : y ∈ supportS := by
    by_contra hnot
    exact hfy (Set.indicator_of_notMem hnot _)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyS
  have hne : j ≠ k := fun h => hyk (h ▸ hj)
  rcases Nat.lt_or_gt_of_ne hne with hjk | hkj
  · left
    have hpow1 : (1000 : ℝ) ≤ (1000 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by omega : 1 ≤ j + 1)
    have hpow2 : (1000 : ℝ) ^ (j + 1) ≤ (1000 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by omega : j + 1 ≤ k)
    have hpow3 : 100 * (1000 : ℝ) ^ k = (1 / 10 : ℝ) * (1000 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · right
    have hpow : (1000 : ℝ) ^ (k + 2) ≤ (1000 : ℝ) ^ (j + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by omega : k + 2 ≤ j + 1)
    exact le_trans hpow hj.1

private noncomputable def psi (u : ℝ) : ℝ :=
  (2 * Real.pi * u ^ 2 - 1) * Real.exp (-Real.pi * u ^ 2)

private noncomputable def anti (t x y : ℝ) : ℝ :=
  ((y - x) / t) * Real.exp (-Real.pi * ((y - x) / t) ^ 2)

private lemma continuous_psi : Continuous psi := by
  unfold psi; fun_prop

private lemma integrable_comp_sub_left {g : ℝ → ℝ} (hg : Integrable g volume) (x : ℝ) :
    Integrable (fun y => g (x - y)) volume := by
  let e : ℝ ≃ₜ ℝ :=
    { toFun := fun y => x - y
      invFun := fun y => x - y
      left_inv := fun y => sub_sub_cancel x y
      right_inv := fun y => sub_sub_cancel x y
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    e.measurableEmbedding |>.mpr hg

private lemma integrable_gaussian_sub {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable (fun y => Real.exp (-b * (x - y) ^ 2)) volume :=
  integrable_comp_sub_left (integrable_exp_neg_mul_sq hb) x

private lemma integrable_sq_gaussian_sub {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable (fun y => (x - y) ^ 2 * Real.exp (-b * (x - y) ^ 2)) volume := by
  have hg := integrable_rpow_mul_exp_neg_mul_sq hb (by norm_num : (-1 : ℝ) < 2)
  have hg' : Integrable (fun u : ℝ => u ^ 2 * Real.exp (-b * u ^ 2)) volume := by
    simpa [Real.rpow_natCast] using hg
  exact integrable_comp_sub_left hg' x

private lemma integrable_psi_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun y => t⁻¹ * psi ((x - y) / t)) volume := by
  have h1 : Integrable (fun y => (2 * Real.pi / t ^ 3) *
      ((x - y) ^ 2 * Real.exp (-(Real.pi / t ^ 2) * (x - y) ^ 2))) volume :=
    (integrable_sq_gaussian_sub (by positivity) x).const_mul _
  have h2 : Integrable (fun y => t⁻¹ * Real.exp (-(Real.pi / t ^ 2) * (x - y) ^ 2)) volume :=
    (integrable_gaussian_sub (by positivity) x).const_mul _
  refine (h1.sub h2).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.sub_apply, psi]
  have ht0 : t ≠ 0 := ht.ne'
  have heq : -(Real.pi / t ^ 2) * (x - y) ^ 2 = -Real.pi * ((x - y) / t) ^ 2 := by
    field_simp
  simp_rw [heq]
  field_simp

private lemma hasDerivAt_anti {t : ℝ} (ht : t ≠ 0) (x y : ℝ) :
    HasDerivAt (fun z => anti t x z) (-(t⁻¹ * psi ((x - y) / t))) y := by
  have hu : HasDerivAt (fun z => (z - x) / t) t⁻¹ y := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id y).sub_const x).mul_const t⁻¹
  have hu2 : HasDerivAt (fun z => -Real.pi * ((z - x) / t) ^ 2)
      (-Real.pi * (2 * ((y - x) / t) * t⁻¹)) y :=
    ((hu.pow 2).const_mul (-Real.pi)).congr_deriv (by simp)
  have hexp := hu2.exp
  have hmul := hu.mul hexp
  refine hmul.congr_deriv ?_
  simp only [psi]
  have hsq : ((x - y) / t) ^ 2 = ((y - x) / t) ^ 2 := by ring
  rw [hsq]
  field_simp
  ring

private lemma integral_psi_Icc {t x a b : ℝ} (ht : t ≠ 0) :
    ∫ y in a..b, t⁻¹ * psi ((x - y) / t) = anti t x a - anti t x b := by
  have hcont : Continuous (fun y => t⁻¹ * psi ((x - y) / t)) :=
    continuous_const.mul (continuous_psi.comp ((continuous_const.sub continuous_id').div_const t))
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => (hasDerivAt_anti ht x y).neg.congr_deriv (neg_neg _)) (hcont.intervalIntegrable a b)
  rw [hsub]
  simp only [Pi.neg_apply, neg_sub_neg]

private lemma anti_upper_of_pos {t x y : ℝ} (ht : 0 < t) (hy : x < y) :
    0 ≤ anti t x y ∧ anti t x y ≤ t / (Real.pi * (y - x)) := by
  set u := (y - x) / t
  have hu : 0 < u := div_pos (sub_pos.mpr hy) ht
  have hexp_pos : 0 < Real.exp (-Real.pi * u ^ 2) := Real.exp_pos _
  have hpiu : Real.pi * u ^ 2 ≤ Real.exp (Real.pi * u ^ 2) := by
    linarith [Real.add_one_le_exp (Real.pi * u ^ 2)]
  have hpiu_pos : 0 < Real.pi * u ^ 2 := by positivity [Real.pi_pos]
  refine ⟨by unfold anti; positivity, ?_⟩
  unfold anti
  have hinv : Real.exp (-Real.pi * u ^ 2) ≤ (Real.pi * u ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact inv_anti₀ hpiu_pos hpiu
  calc u * Real.exp (-Real.pi * u ^ 2)
      ≤ u * (Real.pi * u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv hu.le
    _ = t / (Real.pi * (y - x)) := by
        dsimp [u]
        have hne1 : t ≠ 0 := ht.ne'
        have hne2 : y - x ≠ 0 := (sub_pos.mpr hy).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp

private lemma tendsto_anti_atTop {t x : ℝ} (ht : 0 < t) :
    Tendsto (fun y => anti t x y) atTop (𝓝 0) := by
  have hlim : Tendsto (fun y => t / (Real.pi * (y - x))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_id.atTop_add (tendsto_const_nhds (x := -x))).const_mul_atTop Real.pi_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioi_mem_atTop x] with y hy
    exact (anti_upper_of_pos ht hy).1
  · filter_upwards [Ioi_mem_atTop x] with y hy
    exact (anti_upper_of_pos ht hy).2

private lemma integral_psi_Ioi {t x a : ℝ} (ht : 0 < t) :
    ∫ y in Set.Ioi a, t⁻¹ * psi ((x - y) / t) = anti t x a := by
  have hint := (integrable_psi_sub ht x).integrableOn (s := Set.Ioi a)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun y _ => hasDerivAt_anti ht.ne' x y) hint.neg (tendsto_anti_atTop ht)
  rw [integral_neg, zero_sub] at hI
  linarith

private lemma hasDerivAt_heatSemigroup {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ y, ‖f y‖ ≤ 1) {t₀ x : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t => heatSemigroup f t x)
      (t₀⁻¹ ^ 2 * ∫ y : ℝ, psi ((x - y) / t₀) * f y) t₀ := by
  let F : ℝ → ℝ → ℝ := fun t y => Real.exp (-Real.pi * ((x - y) / t) ^ 2) * f y
  let F' : ℝ → ℝ → ℝ := fun t y =>
    (2 * Real.pi * (x - y) ^ 2 / t ^ 3 * Real.exp (-Real.pi * ((x - y) / t) ^ 2)) * f y
  let bound : ℝ → ℝ := fun y =>
    (2 * Real.pi / (t₀ / 2) ^ 3) * ((x - y) ^ 2 * Real.exp (-(Real.pi / (2 * t₀) ^ 2) * (x - y) ^ 2))
  have hs : Set.Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    refine Eventually.of_forall fun t => ?_
    refine (Continuous.measurable ?_).mul hf_meas |>.aestronglyMeasurable
    fun_prop
  have hF_int : Integrable (F t₀) volume := by
    refine (integrable_gaussian_sub (b := Real.pi / t₀ ^ 2) (by positivity) x).mono' ?_ ?_
    · exact ((Continuous.measurable (by fun_prop)).mul hf_meas).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      have heq : -(Real.pi / t₀ ^ 2) * (x - y) ^ 2 = -Real.pi * ((x - y) / t₀) ^ 2 := by
        field_simp
      rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (by simpa [Real.norm_eq_abs] using hf_bd y)
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    refine ((Continuous.measurable ?_).mul hf_meas).aestronglyMeasurable
    fun_prop
  have hbound_int : Integrable bound volume :=
    (integrable_sq_gaussian_sub (b := Real.pi / (2 * t₀) ^ 2) (by positivity) x).const_mul _
  have hbound : ∀ᵐ y ∂volume, ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), ‖F' t y‖ ≤ bound y := by
    refine Eventually.of_forall fun y t ht => ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have ht_low : t₀ / 2 < t := ht.1
    have ht_high : t < 2 * t₀ := ht.2
    have hpow3 : (t₀ / 2) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) ht_low.le 3
    have hdiv3 : 1 / t ^ 3 ≤ 1 / (t₀ / 2) ^ 3 := one_div_le_one_div_of_le (by positivity) hpow3
    have hsq : ((x - y) / (2 * t₀)) ^ 2 ≤ ((x - y) / t) ^ 2 := by
      rw [div_pow, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ ht_pos.le ht_high.le 2)
    have hexp : Real.exp (-Real.pi * ((x - y) / t) ^ 2) ≤
        Real.exp (-(Real.pi / (2 * t₀) ^ 2) * (x - y) ^ 2) := by
      rw [Real.exp_le_exp]
      have h1 : -(Real.pi / (2 * t₀) ^ 2) * (x - y) ^ 2 = -Real.pi * ((x - y) / (2 * t₀)) ^ 2 := by
        field_simp
      rw [h1]
      nlinarith [Real.pi_pos]
    have hnorm_fy : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using hf_bd y
    simp only [F', bound, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 * Real.pi * (x - y) ^ 2 / t ^ 3| * Real.exp (-Real.pi * ((x - y) / t) ^ 2) * |f y|
        ≤ (2 * Real.pi * (x - y) ^ 2 / t ^ 3 * Real.exp (-Real.pi * ((x - y) / t) ^ 2)) * 1 := by
          rw [abs_of_nonneg (by positivity [Real.pi_pos])]
          exact mul_le_mul_of_nonneg_left hnorm_fy (by positivity [Real.pi_pos])
      _ = (2 * Real.pi * (1 / t ^ 3)) * ((x - y) ^ 2 * Real.exp (-Real.pi * ((x - y) / t) ^ 2)) := by
          ring
      _ ≤ (2 * Real.pi * (1 / (t₀ / 2) ^ 3)) * ((x - y) ^ 2 * Real.exp (-(Real.pi / (2 * t₀) ^ 2) * (x - y) ^ 2)) := by
          gcongr
      _ = bound y := by
          dsimp [bound]; ring
  have hdiff : ∀ᵐ y ∂volume, ∀ t ∈ Set.Ioo (t₀ / 2) (2 * t₀), HasDerivAt (F · y) (F' t y) t := by
    refine Eventually.of_forall fun y t ht => ?_
    have ht_pos : 0 < t := by linarith [ht.1]
    have hinv : HasDerivAt (fun s => (x - y) * s⁻¹) ((x - y) * -(t ^ 2)⁻¹) t :=
      (hasDerivAt_inv ht_pos.ne').const_mul (x - y)
    have hexp : HasDerivAt (fun s => Real.exp (-Real.pi * ((x - y) / s) ^ 2))
        (Real.exp (-Real.pi * ((x - y) / t) ^ 2) * (-Real.pi * (2 * ((x - y) * t⁻¹) * ((x - y) * -(t ^ 2)⁻¹)))) t := by
      simpa [div_eq_mul_inv] using ((hinv.pow 2).const_mul (-Real.pi)).exp
    refine (hexp.mul_const (f y)).congr_deriv ?_
    simp only [F']
    have ht0 : t ≠ 0 := ht_pos.ne'
    field_simp
  obtain ⟨hF'_int, hI⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas hbound hbound_int hdiff
  have hprod := (hasDerivAt_inv ht₀.ne').mul hI
  change HasDerivAt (fun t => t⁻¹ * ∫ y, F t y) _ t₀ at hprod
  have hheat : (fun t => t⁻¹ * ∫ y, F t y) = (fun t => heatSemigroup f t x) := rfl
  rw [hheat] at hprod
  refine hprod.congr_deriv ?_
  have ht₀_ne : t₀ ≠ 0 := ht₀.ne'
  have hA : -(t₀ ^ 2)⁻¹ * (∫ y, F t₀ y) = t₀⁻¹ ^ 2 * (∫ y, (-F t₀ y)) := by
    rw [integral_neg]; field_simp
  have hB : t₀⁻¹ * (∫ y, F' t₀ y) = t₀⁻¹ ^ 2 * (∫ y, (t₀ * F' t₀ y)) := by
    rw [integral_const_mul]; field_simp
  have hC : (t₀⁻¹ ^ 2 * (∫ y, (-F t₀ y))) + (t₀⁻¹ ^ 2 * (∫ y, (t₀ * F' t₀ y))) =
      t₀⁻¹ ^ 2 * (∫ y, (-F t₀ y + t₀ * F' t₀ y)) := by
    have hneg : Integrable (fun y => -F t₀ y) volume := hF_int.neg
    rw [← mul_add, ← integral_add hneg (hF'_int.const_mul t₀)]
  rw [hA, hB, hC]
  congr 1; apply integral_congr_ae; refine Eventually.of_forall fun y => ?_
  simp only [F, F', psi]
  field_simp
  ring

private lemma psi_norm_le_one {u : ℝ} (hu : |u| ≤ 1 / 20) : |psi u| ≤ 1 := by
  have hu2 : u ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith [abs_le.mp hu]
  have hpi : 2 * Real.pi * u ^ 2 ≤ 1 := by
    have h4 : Real.pi < 4 := Real.pi_lt_four
    nlinarith [sq_nonneg u]
  have h1 : |2 * Real.pi * u ^ 2 - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos, sq_nonneg u]
  have h2 : Real.exp (-Real.pi * u ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [Real.pi_pos, sq_nonneg u]
  rw [psi, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_one₀ h1 (Real.exp_pos _).le h2

private lemma psi_nonneg_of_one_le {u : ℝ} (hu : 1 ≤ u) : 0 ≤ psi u := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h1 : 0 ≤ 2 * Real.pi * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  exact mul_nonneg h1 (Real.exp_pos _).le

private lemma anti_lower_band {u : ℝ} (hu1 : 33 / 100 ≤ u) (hu2 : u ≤ 1 / 2) :
    (12 : ℝ) / 100 ≤ u * Real.exp (-Real.pi * u ^ 2) := by
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hexp1 : Real.exp 1 < 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hpu : Real.pi * u ^ 2 ≤ 1 := by nlinarith [Real.pi_pos]
  have hexp_inv : (100 : ℝ) / 272 ≤ Real.exp (-Real.pi * u ^ 2) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-Real.pi * u ^ 2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : (100 : ℝ) / 272 ≤ (Real.exp 1)⁻¹ := by
      rw [← one_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    linarith [Real.exp_neg (1 : ℝ)]
  nlinarith

private lemma anti_upper_tail {u : ℝ} (hu : 33 ≤ u) :
    u * Real.exp (-Real.pi * u ^ 2) ≤ (11 : ℝ) / 1000 := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpiu : Real.pi * u ^ 2 ≤ Real.exp (Real.pi * u ^ 2) := by
    linarith [Real.add_one_le_exp (Real.pi * u ^ 2)]
  have hpos : 0 < Real.pi * u ^ 2 := by positivity [Real.pi_pos]
  have hinv : Real.exp (-Real.pi * u ^ 2) ≤ (Real.pi * u ^ 2)⁻¹ := by
    rw [neg_mul, Real.exp_neg]; exact inv_anti₀ hpos hpiu
  calc u * Real.exp (-Real.pi * u ^ 2)
      ≤ u * (Real.pi * u ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hinv (by linarith)
    _ = (Real.pi * u)⁻¹ := by
        have hne : u ≠ 0 := by linarith
        field_simp
    _ ≤ (3 * 33 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
    _ ≤ (11 : ℝ) / 1000 := by norm_num

private lemma psi_nonneg_of_tail {x y t a : ℝ} (ht : 0 < t) (hx : x ≤ 1)
    (ht_ub : t < 3 * a) (ha_ge : 1 ≤ a) (hy : 1000 * a ≤ y) :
    0 ≤ psi ((x - y) / t) := by
  have h1 : 1 ≤ (y - x) / t := by rw [le_div_iff₀ ht]; nlinarith
  have hsq : ((x - y) / t) ^ 2 = ((y - x) / t) ^ 2 := by ring
  simp only [psi, hsq]
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact mul_nonneg (by nlinarith [sq_nonneg ((y - x) / t)]) (Real.exp_pos _).le

private lemma t_mul_deriv_lower {k : ℕ} {x t : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Ioo (2 * (1000 : ℝ) ^ (k + 1)) (3 * (1000 : ℝ) ^ (k + 1))) :
    (1 : ℝ) / 20 ≤ t * deriv (fun s => heatSemigroup counterexF s x) t := by
  set a : ℝ := (1000 : ℝ) ^ (k + 1)
  set b : ℝ := 100 * (1000 : ℝ) ^ (k + 1)
  set aNext : ℝ := (1000 : ℝ) ^ (k + 2)
  have ha_ge : (1000 : ℝ) ≤ a := by
    simpa [a] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by omega : 1 ≤ k + 1)
  have haNext_eq : aNext = 1000 * a := by dsimp [a, aNext]; rw [pow_succ]; ring
  have ht_pos : 0 < t := by linarith [ht.1]
  have hderiv := hasDerivAt_heatSemigroup measurable_counterexF norm_counterexF_le (x := x) ht_pos
  have htd : t * deriv (fun s => heatSemigroup counterexF s x) t =
      ∫ y : ℝ, t⁻¹ * psi ((x - y) / t) * counterexF y := by
    rw [hderiv.deriv, ← integral_const_mul, ← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    have ht0 : t ≠ 0 := ht_pos.ne'
    field_simp
  rw [htd]
  have hint_main : Integrable (fun y => t⁻¹ * psi ((x - y) / t) * counterexF y) volume := by
    refine (integrable_psi_sub ht_pos x).norm.mono' ?_ ?_
    · exact ((continuous_const.mul (continuous_psi.comp
        ((continuous_const.sub continuous_id').div_const t))).measurable.mul
        measurable_counterexF).aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using norm_counterexF_le y)
  rw [← integral_add_compl (measurableSet_Icc : MeasurableSet (Set.Icc a b)) hint_main]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hIcc : ∫ y in Set.Icc a b, t⁻¹ * psi ((x - y) / t) * counterexF y =
      anti t x a - anti t x b := by
    have hcon : Set.EqOn (fun y => t⁻¹ * psi ((x - y) / t) * counterexF y)
        (fun y => t⁻¹ * psi ((x - y) / t)) (Set.Icc a b) := fun y hy => by
      dsimp only
      rw [counterexF_eq_one_of_mem_band hy, mul_one]
    rw [setIntegral_congr_fun measurableSet_Icc hcon]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    exact integral_psi_Icc ht_pos.ne'
  have hanti_a : (12 : ℝ) / 100 ≤ anti t x a := by
    have h1 : 33 / 100 ≤ (a - x) / t := by
      rw [le_div_iff₀ ht_pos]
      have hx1 : x ≤ 1 := hx.2
      nlinarith [ht.2, ha_ge]
    have h2 : (a - x) / t ≤ 1 / 2 := by
      rw [div_le_iff₀ ht_pos]
      have hx0 : 0 ≤ x := hx.1
      linarith [ht.1]
    exact anti_lower_band h1 h2
  have hanti_b : anti t x b ≤ (11 : ℝ) / 1000 := by
    have h1 : 33 ≤ (b - x) / t := by
      rw [le_div_iff₀ ht_pos]
      have hx1 : x ≤ 1 := hx.2
      have hba : b = 100 * a := rfl
      nlinarith [ht.2]
    exact anti_upper_tail h1
  let B : ℝ → ℝ := fun y =>
    (Set.Icc (0 : ℝ) ((1 / 10 : ℝ) * a)).indicator (fun _ => t⁻¹) y +
    (Set.Ici aNext).indicator (fun y => t⁻¹ * psi ((x - y) / t)) y
  have hB1 : Integrable ((Set.Icc (0 : ℝ) ((1 / 10 : ℝ) * a)).indicator (fun _ => t⁻¹)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hB2 : Integrable ((Set.Ici aNext).indicator (fun y => t⁻¹ * psi ((x - y) / t))) volume :=
    (integrable_indicator_iff measurableSet_Ici).mpr (integrable_psi_sub ht_pos x).integrableOn
  have hB_int : Integrable B volume := hB1.add hB2
  have hB_eq : ∫ y : ℝ, B y =
      ((1 / 10 : ℝ) * a) * t⁻¹ + anti t x aNext := by
    rw [integral_add hB1 hB2]
    rw [integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ici]
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
    have hnonneg : 0 ≤ (1 / 10 : ℝ) * a := by positivity
    rw [sub_zero, ENNReal.toReal_ofReal hnonneg]
    rw [integral_Ici_eq_integral_Ioi, integral_psi_Ioi ht_pos]
  have hB2_nonneg : ∀ y, 0 ≤ (Set.Ici aNext).indicator (fun z => t⁻¹ * psi ((x - z) / t)) y :=
    fun y => Set.indicator_apply_nonneg fun hyN => mul_nonneg (by positivity)
      (psi_nonneg_of_tail ht_pos hx.2 ht.2 (by linarith [ha_ge])
        (by linarith [haNext_eq, show aNext ≤ y from hyN]))
  have hcompl_bd : ‖∫ y in (Set.Icc a b)ᶜ, t⁻¹ * psi ((x - y) / t) * counterexF y‖ ≤
      (52 : ℝ) / 1000 := by
    have hle1 : ‖∫ y in (Set.Icc a b)ᶜ, t⁻¹ * psi ((x - y) / t) * counterexF y‖ ≤
        ∫ y in (Set.Icc a b)ᶜ, B y := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (hint_main.norm.integrableOn) hB_int.integrableOn
        measurableSet_Icc.compl fun y hy => ?_
      rw [Real.norm_eq_abs]
      by_cases hfy : counterexF y = 0
      · rw [hfy, mul_zero, abs_zero]
        dsimp [B]
        exact add_nonneg (Set.indicator_apply_nonneg fun _ => by positivity) (hB2_nonneg y)
      · rcases counterexF_ne_zero_of_not_mem_band hy hfy with ⟨hy0, hyle⟩ | hyaNext
        · have hyIcc : y ∈ Set.Icc (0 : ℝ) ((1 / 10 : ℝ) * a) := ⟨hy0, hyle⟩
          have hu : |(x - y) / t| ≤ 1 / 20 := by
            rw [abs_div, abs_of_pos ht_pos, div_le_iff₀ ht_pos, abs_le]
            constructor <;> nlinarith [hx.1, hx.2, ht.1]
          have hpsi_bd : |psi ((x - y) / t)| ≤ 1 := psi_norm_le_one hu
          have hcf : |counterexF y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_counterexF_le y
          calc |t⁻¹ * psi ((x - y) / t) * counterexF y|
              = t⁻¹ * |psi ((x - y) / t)| * |counterexF y| := by
                rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
            _ ≤ t⁻¹ * 1 * 1 := by gcongr
            _ = t⁻¹ := by ring
            _ ≤ (Set.Icc (0 : ℝ) ((1 / 10 : ℝ) * a)).indicator (fun _ => t⁻¹) y +
                (Set.Ici aNext).indicator (fun z => t⁻¹ * psi ((x - z) / t)) y := by
              rw [Set.indicator_of_mem hyIcc]
              exact le_add_of_nonneg_right (hB2_nonneg y)
        · have hyIci : y ∈ Set.Ici aNext := hyaNext
          have hpsi : 0 ≤ psi ((x - y) / t) :=
            psi_nonneg_of_tail ht_pos hx.2 ht.2 (by linarith [ha_ge]) (by linarith [haNext_eq])
          have hcf : |counterexF y| ≤ 1 := by simpa [Real.norm_eq_abs] using norm_counterexF_le y
          calc |t⁻¹ * psi ((x - y) / t) * counterexF y|
              = (t⁻¹ * psi ((x - y) / t)) * |counterexF y| := by
                rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hpsi)]
            _ ≤ (t⁻¹ * psi ((x - y) / t)) * 1 := by
                exact mul_le_mul_of_nonneg_left hcf (mul_nonneg (by positivity) hpsi)
            _ = (Set.Ici aNext).indicator (fun z => t⁻¹ * psi ((x - z) / t)) y := by
                rw [mul_one, Set.indicator_of_mem hyIci]
            _ ≤ B y := by
                dsimp [B]
                exact le_add_of_nonneg_left (Set.indicator_apply_nonneg fun _ => by positivity)
    have hle2 : ∫ y in (Set.Icc a b)ᶜ, B y ≤ ∫ y : ℝ, B y := by
      refine setIntegral_le_integral hB_int (Eventually.of_forall fun y => ?_)
      dsimp [B]
      exact add_nonneg (Set.indicator_apply_nonneg fun _ => by positivity) (hB2_nonneg y)
    have hanti_next : anti t x aNext ≤ (2 : ℝ) / 1000 := by
      have hy : x < aNext := by linarith [hx.2, haNext_eq, ha_ge]
      have hup := (anti_upper_of_pos ht_pos hy).2
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hdenom : 900 * t ≤ Real.pi * (aNext - x) := by
        nlinarith [hx.2, ht.2, haNext_eq, ha_ge]
      calc anti t x aNext ≤ t / (Real.pi * (aNext - x)) := hup
        _ ≤ t / (900 * t) := div_le_div_of_nonneg_left ht_pos.le (by positivity) hdenom
        _ = (1 : ℝ) / 900 := by field_simp
        _ ≤ (2 : ℝ) / 1000 := by norm_num
    have hterm1 : ((1 / 10 : ℝ) * a) * t⁻¹ ≤ (1 : ℝ) / 20 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ht_pos]
      linarith [ht.1]
    linarith [hle1, hle2, hB_eq]
  have hcompl_lower : -((52 : ℝ) / 1000) ≤
      ∫ y in (Set.Icc a b)ᶜ, t⁻¹ * psi ((x - y) / t) * counterexF y := by
    linarith [(abs_le.mp hcompl_bd).1]
  linarith [hIcc, hanti_a, hanti_b, hcompl_lower]

private lemma verticalSquare_eq_top {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    verticalSquare counterexF x = ⊤ := by
  let J : ℕ → Set ℝ := fun k =>
    Set.Ioo (2 * (1000 : ℝ) ^ (k + 1)) (3 * (1000 : ℝ) ^ (k + 1))
  have hJ_sub : ∀ k, J k ⊆ Set.Ioi (0 : ℝ) := fun k t ht => by
    have : (0 : ℝ) < (1000 : ℝ) ^ (k + 1) := by positivity
    rw [Set.mem_Ioi]
    linarith [ht.1]
  have hJ_meas : ∀ k, MeasurableSet (J k) := fun _ => measurableSet_Ioo
  have hJ_disj : ∀ j k, j ≠ k → Disjoint (J j) (J k) := by
    intro j k hne
    wlog hjk : j < k generalizing j k
    · exact (this k j hne.symm (lt_of_le_of_ne (not_lt.mp hjk) hne.symm)).symm
    rw [Set.disjoint_left]
    intro t ht1 ht2
    have hj_pos : (0 : ℝ) < (1000 : ℝ) ^ (j + 1) := by positivity
    have hpow : (1000 : ℝ) ^ (j + 2) ≤ (1000 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1000) (by omega)
    have hpow' : (1000 : ℝ) ^ (j + 2) = 1000 * (1000 : ℝ) ^ (j + 1) := by
      rw [pow_succ]; ring
    linarith [ht1.2, ht2.1]
  have hJ_band : ∀ k : ℕ,
      (1 / 1200 : ℝ≥0∞) ≤ ∫⁻ t in J k,
        ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) := by
    intro k
    have ha_pos : (0 : ℝ) < (1000 : ℝ) ^ (k + 1) := by positivity
    have hconst : ∫⁻ _ in J k, ENNReal.ofReal ((1 / 400 : ℝ) / (3 * (1000 : ℝ) ^ (k + 1))) =
        (1 / 1200 : ℝ≥0∞) := by
      rw [setLIntegral_const, Real.volume_Ioo]
      have hlen : 3 * (1000 : ℝ) ^ (k + 1) - 2 * (1000 : ℝ) ^ (k + 1) = (1000 : ℝ) ^ (k + 1) := by ring
      rw [hlen, ← ENNReal.ofReal_mul (by positivity)]
      have heq : (1 / 400 : ℝ) / (3 * (1000 : ℝ) ^ (k + 1)) * (1000 : ℝ) ^ (k + 1) = (1200 : ℝ)⁻¹ := by
        field_simp; norm_num
      rw [heq, ENNReal.ofReal_inv_of_pos (by norm_num), one_div]
      simp
    rw [← hconst]
    refine setLIntegral_mono' (hJ_meas k) fun t ht => ?_
    apply ENNReal.ofReal_le_ofReal
    have ht_pos : 0 < t := hJ_sub k ht
    have htd := t_mul_deriv_lower hx ht
    have hsq : (1 / 400 : ℝ) ≤ (t * deriv (fun s => heatSemigroup counterexF s x) t) ^ 2 := by
      nlinarith
    have h1 : t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2 =
        (t * deriv (fun s => heatSemigroup counterexF s x) t) ^ 2 / t := by
      field_simp
    rw [h1]
    exact div_le_div₀ (by positivity) hsq ht_pos ht.2.le
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * (1 / 1200 : ℝ≥0∞) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) := by
    intro N
    have hU : ⋃ k ∈ Finset.range N, J k ⊆ Set.Ioi (0 : ℝ) := by
      intro t ht
      rw [Set.mem_iUnion₂] at ht
      rcases ht with ⟨k, _, htk⟩
      exact hJ_sub k htk
    calc (N : ℝ≥0∞) * (1 / 1200 : ℝ≥0∞)
        = ∑ _ ∈ Finset.range N, (1 / 1200 : ℝ≥0∞) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ t in J k,
            ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) :=
          Finset.sum_le_sum fun k _ => hJ_band k
      _ = ∫⁻ t in ⋃ k ∈ Finset.range N, J k,
            ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) := by
          rw [← lintegral_biUnion_finset (fun j _ k _ hne => hJ_disj j k hne)
            (fun k _ => hJ_meas k)]
      _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) :=
          lintegral_mono_set hU
  have htop : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t * (deriv (fun s => heatSemigroup counterexF s x) t) ^ 2) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨N, hN_gt⟩ := ENNReal.exists_nat_mul_gt (by norm_num : (1 / 1200 : ℝ≥0∞) ≠ 0) hb.ne
    exact lt_of_lt_of_le hN_gt (hN N)
  unfold verticalSquare
  rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]

end OMA.S_mo_359116.Proof

theorem OMA.solution : type_of% @OMA.S_mo_359116.main := by
  rintro ⟨C, hC⟩
  have hae := hC OMA.S_mo_359116.Proof.counterexF OMA.S_mo_359116.Proof.memLp_counterexF
  have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by
    simp
  have hnonempty : ∃ x ∈ Set.Icc (0 : ℝ) 1,
      OMA.S_mo_359116.verticalSquare OMA.S_mo_359116.Proof.counterexF x ≤
        ENNReal.ofReal C * MeasureTheory.eLpNorm OMA.S_mo_359116.Proof.counterexF ⊤
          MeasureTheory.volume := by
    have hae_inter : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        OMA.S_mo_359116.verticalSquare OMA.S_mo_359116.Proof.counterexF x ≤
          ENNReal.ofReal C * MeasureTheory.eLpNorm OMA.S_mo_359116.Proof.counterexF ⊤
            MeasureTheory.volume :=
      MeasureTheory.ae_restrict_of_ae hae
    have : NeZero (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      ⟨by simp [MeasureTheory.Measure.restrict_eq_zero]⟩
    obtain ⟨x, hx⟩ := (hae_inter.and (MeasureTheory.ae_restrict_mem measurableSet_Icc)).exists
    exact ⟨x, hx.2, hx.1⟩
  rcases hnonempty with ⟨x, hx, hle⟩
  rw [OMA.S_mo_359116.Proof.verticalSquare_eq_top hx] at hle
  have hlt : ENNReal.ofReal C * MeasureTheory.eLpNorm OMA.S_mo_359116.Proof.counterexF ⊤
      MeasureTheory.volume < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      OMA.S_mo_359116.Proof.memLp_counterexF.eLpNorm_lt_top
  exact absurd hle (not_le_of_gt hlt)
