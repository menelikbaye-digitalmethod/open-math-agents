import OMAStatements.S_mo_392197

namespace OMA.P_mo_392197

open MeasureTheory

/-- The n-th term of the Weierstrass function with a = 1/10 and b = 1000. -/
noncomputable def weierTerm (n : ℕ) (t : ℝ) : ℝ :=
  ((1 : ℝ) / 10) ^ n * Real.cos (2 * Real.pi * (1000 : ℝ) ^ n * t)

/-- A continuous nowhere-Lipschitz Weierstrass function on ℝ. -/
noncomputable def weier (t : ℝ) : ℝ :=
  ∑' n : ℕ, weierTerm n t

open Classical in
/-- Bounded lower-semicontinuous integrand vanishing precisely when p = weier t. -/
noncomputable def integrand (t _x p : ℝ) : ℝ :=
  if p = weier t then 0 else 1

/-- C¹ primitive of the Weierstrass function, achieving zero energy. -/
noncomputable def y0 (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, weier s

private lemma norm_weierTerm_le (n : ℕ) (t : ℝ) :
    ‖weierTerm n t‖ ≤ ((1 : ℝ) / 10) ^ n := by
  rw [weierTerm, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma summable_geom_tenth :
    Summable (fun n : ℕ => ((1 : ℝ) / 10) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma summable_weierTerm (t : ℝ) :
    Summable (fun n : ℕ => weierTerm n t) :=
  Summable.of_norm_bounded summable_geom_tenth (fun n => norm_weierTerm_le n t)

private lemma continuous_weier : Continuous weier :=
  continuous_tsum
    (fun n => by
      unfold weierTerm
      fun_prop)
    summable_geom_tenth
    norm_weierTerm_le

private lemma integrand_nonneg (t x p : ℝ) : 0 ≤ integrand t x p := by
  unfold integrand
  split_ifs <;> norm_num

private lemma neg_lintegral_integrand_eq_zero (y : ℝ → ℝ) :
    ∫⁻ t in Set.Icc (0 : ℝ) 1,
      ENNReal.ofReal (-integrand t (y t) (derivWithin y (Set.Icc 0 1) t)) = 0 := by
  have h0 : ∀ t, ENNReal.ofReal (-integrand t (y t) (derivWithin y (Set.Icc 0 1) t)) = 0 := by
    intro t
    exact ENNReal.ofReal_of_nonpos (neg_nonpos.mpr (integrand_nonneg _ _ _))
  simp [h0]

private lemma functional_integrand_eq (y : ℝ → ℝ) :
    OMA.S_mo_392197.functional 0 1 integrand y =
      ((∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (integrand t (y t) (derivWithin y (Set.Icc 0 1) t))) : EReal) := by
  unfold OMA.S_mo_392197.functional OMA.S_mo_392197.extIntegral
  rw [neg_lintegral_integrand_eq_zero]
  simp

private lemma hasDerivAt_y0 (t : ℝ) : HasDerivAt y0 (weier t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (continuous_weier.intervalIntegrable 0 t)
    (continuous_weier.stronglyMeasurable.stronglyMeasurableAtFilter)
    continuous_weier.continuousAt

private lemma contDiffOn_one_y0 : ContDiffOn ℝ 1 y0 (Set.Icc 0 1) := by
  have hdiff : ContDiff ℝ 1 y0 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hasDerivAt_y0 t).differentiableAt, ?_⟩
    have hd : deriv y0 = weier := funext fun t => (hasDerivAt_y0 t).deriv
    rw [hd]
    exact continuous_weier
  exact hdiff.contDiffOn

private lemma derivWithin_y0 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin y0 (Set.Icc 0 1) t = weier t :=
  (hasDerivAt_y0 t).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)

private lemma functional_y0 : OMA.S_mo_392197.functional 0 1 integrand y0 = 0 := by
  rw [functional_integrand_eq]
  have hcongr :
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (integrand t (y0 t) (derivWithin y0 (Set.Icc 0 1) t)) =
      ∫⁻ _t in Set.Icc (0 : ℝ) 1, (0 : ENNReal) := by
    refine setLIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
    rw [derivWithin_y0 ht]
    unfold integrand
    simp
  rw [hcongr]
  simp

private lemma hasExtIntegral_integrand {y : ℝ → ℝ} (hy : ContDiffOn ℝ 1 y (Set.Icc 0 1)) :
    OMA.S_mo_392197.HasExtIntegral 0 1
      (fun t => integrand t (y t) (derivWithin y (Set.Icc 0 1) t)) := by
  refine ⟨?_, Or.inr ?_⟩
  · have hg_cont : ContinuousOn (derivWithin y (Set.Icc 0 1)) (Set.Icc 0 1) :=
      hy.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)) le_rfl
    let S : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (fun t => derivWithin y (Set.Icc 0 1) t - weier t) ⁻¹' {0}
    have hS_closed : IsClosed S :=
      (hg_cont.sub continuous_weier.continuousOn).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    classical
    let h : ℝ → ℝ := fun t => if t ∈ S then 0 else 1
    have hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Measurable.ite hS_closed.measurableSet measurable_const measurable_const).aestronglyMeasurable
    refine hh_meas.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    show h t = integrand t (y t) (derivWithin y (Set.Icc 0 1) t)
    dsimp [h, integrand, S]
    by_cases heq : derivWithin y (Set.Icc 0 1) t = weier t
    · simp [heq, ht]
    · simp [heq, sub_ne_zero.mpr heq]
  · rw [neg_lintegral_integrand_eq_zero]
    exact ENNReal.zero_ne_top

private lemma exists_lipschitz_bound_of_contDiffOn_two {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc (0 : ℝ) 1)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin y (Set.Icc 0 1) t₁ - derivWithin y (Set.Icc 0 1) t₂| ≤ K * |t₁ - t₂| := by
  let g : ℝ → ℝ := derivWithin y (Set.Icc 0 1)
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1)
  have hg_c1 : ContDiffOn ℝ 1 g (Set.Icc 0 1) :=
    hy.derivWithin hu (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hg_diff : DifferentiableOn ℝ g (Set.Icc 0 1) := hg_c1.differentiableOn (by decide)
  have hg'_cont : ContinuousOn (derivWithin g (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hg_c1.continuousOn_derivWithin hu le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  refine ⟨max C 0, le_max_right C 0, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  have hbound : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖derivWithin g (Set.Icc 0 1) x‖ ≤ max C 0 :=
    fun x hx => le_trans (hC x hx) (le_max_left C 0)
  have hmv := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
    hg_diff hbound ht₂ ht₁
  simpa [Real.norm_eq_abs] using hmv

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma weier_tail_bound (m : ℕ) (t : ℝ) :
    |∑' n : ℕ, weierTerm (n + (m + 1)) t| ≤ (1 / 9 : ℝ) * ((1 : ℝ) / 10) ^ m := by
  have hsum_norm : Summable (fun n : ℕ => ‖weierTerm (n + (m + 1)) t‖) :=
    (summable_weierTerm t).norm.comp_injective (add_left_injective (m + 1))
  have hsum_geom : Summable (fun n : ℕ => ((1 : ℝ) / 10) ^ (n + (m + 1))) :=
    summable_geom_tenth.comp_injective (add_left_injective (m + 1))
  have h1 : |∑' n : ℕ, weierTerm (n + (m + 1)) t| ≤ ∑' n : ℕ, ‖weierTerm (n + (m + 1)) t‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_tsum_le_tsum_norm hsum_norm
  have h2 : ∑' n : ℕ, ‖weierTerm (n + (m + 1)) t‖ ≤ ∑' n : ℕ, ((1 : ℝ) / 10) ^ (n + (m + 1)) :=
    hsum_norm.tsum_le_tsum (fun n => norm_weierTerm_le (n + (m + 1)) t) hsum_geom
  have h3 : ∑' n : ℕ, ((1 : ℝ) / 10) ^ (n + (m + 1)) = (1 / 9 : ℝ) * ((1 : ℝ) / 10) ^ m := by
    have hpow : (fun n : ℕ => ((1 : ℝ) / 10) ^ (n + (m + 1))) =
        (fun n : ℕ => ((1 : ℝ) / 10) ^ n * ((1 : ℝ) / 10) ^ (m + 1)) := by
      ext n
      rw [pow_add]
    rw [hpow, tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
    rw [pow_succ]
    ring
  linarith

private lemma weier_head_bound (m : ℕ) (t₁ t₂ : ℝ) (hdist : |t₁ - t₂| ≤ 1 / (1000 : ℝ) ^ m) :
    |(∑ n ∈ Finset.range m, weierTerm n t₁) - (∑ n ∈ Finset.range m, weierTerm n t₂)| ≤
      (8 / 99 : ℝ) * ((1 : ℝ) / 10) ^ m := by
  rw [← Finset.sum_sub_distrib]
  have h1 : |∑ n ∈ Finset.range m, (weierTerm n t₁ - weierTerm n t₂)| ≤
      ∑ n ∈ Finset.range m, |weierTerm n t₁ - weierTerm n t₂| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ n : ℕ, |weierTerm n t₁ - weierTerm n t₂| ≤
      2 * Real.pi * |t₁ - t₂| * (100 : ℝ) ^ n := by
    intro n
    unfold weierTerm
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hcos : |Real.cos (2 * Real.pi * (1000 : ℝ) ^ n * t₁) -
        Real.cos (2 * Real.pi * (1000 : ℝ) ^ n * t₂)| ≤
        |2 * Real.pi * (1000 : ℝ) ^ n * t₁ - 2 * Real.pi * (1000 : ℝ) ^ n * t₂| := by
      have hlip := Real.lipschitzWith_cos.dist_le_mul
        (2 * Real.pi * (1000 : ℝ) ^ n * t₁) (2 * Real.pi * (1000 : ℝ) ^ n * t₂)
      simpa [Real.dist_eq] using hlip
    have hlin : |2 * Real.pi * (1000 : ℝ) ^ n * t₁ - 2 * Real.pi * (1000 : ℝ) ^ n * t₂| =
        2 * Real.pi * (1000 : ℝ) ^ n * |t₁ - t₂| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hmul : ((1 : ℝ) / 10) ^ n * (2 * Real.pi * (1000 : ℝ) ^ n * |t₁ - t₂|) =
        2 * Real.pi * |t₁ - t₂| * (100 : ℝ) ^ n := by
      have h100 : ((1 : ℝ) / 10) ^ n * (1000 : ℝ) ^ n = (100 : ℝ) ^ n := by
        rw [← mul_pow]
        norm_num
      calc
        ((1 : ℝ) / 10) ^ n * (2 * Real.pi * (1000 : ℝ) ^ n * |t₁ - t₂|)
          = 2 * Real.pi * |t₁ - t₂| * (((1 : ℝ) / 10) ^ n * (1000 : ℝ) ^ n) := by ring
        _ = 2 * Real.pi * |t₁ - t₂| * (100 : ℝ) ^ n := by rw [h100]
    calc
      ((1 : ℝ) / 10) ^ n *
          |Real.cos (2 * Real.pi * (1000 : ℝ) ^ n * t₁) -
            Real.cos (2 * Real.pi * (1000 : ℝ) ^ n * t₂)|
        ≤ ((1 : ℝ) / 10) ^ n *
            |2 * Real.pi * (1000 : ℝ) ^ n * t₁ - 2 * Real.pi * (1000 : ℝ) ^ n * t₂| :=
          mul_le_mul_of_nonneg_left hcos (by positivity)
      _ = ((1 : ℝ) / 10) ^ n * (2 * Real.pi * (1000 : ℝ) ^ n * |t₁ - t₂|) := by rw [hlin]
      _ = 2 * Real.pi * |t₁ - t₂| * (100 : ℝ) ^ n := hmul
  have h2 : ∑ n ∈ Finset.range m, |weierTerm n t₁ - weierTerm n t₂| ≤
      2 * Real.pi * |t₁ - t₂| * ∑ n ∈ Finset.range m, (100 : ℝ) ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => hterm n)
  have hgeom : ∑ n ∈ Finset.range m, (100 : ℝ) ^ n ≤ (100 : ℝ) ^ m / 99 := by
    rw [geom_sum_eq (by norm_num : (100 : ℝ) ≠ 1)]
    linarith
  have h3 : 2 * Real.pi * |t₁ - t₂| ≤ 8 / (1000 : ℝ) ^ m := by
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
    have h1' : 2 * Real.pi * |t₁ - t₂| ≤ 8 * |t₁ - t₂| :=
      mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
    have h2' : 8 * |t₁ - t₂| ≤ 8 * (1 / (1000 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hdist (by norm_num)
    linarith [show 8 * (1 / (1000 : ℝ) ^ m) = 8 / (1000 : ℝ) ^ m by ring]
  have h4 : (8 / (1000 : ℝ) ^ m) * ((100 : ℝ) ^ m / 99) = (8 / 99 : ℝ) * ((1 : ℝ) / 10) ^ m := by
    have hdiv : (100 : ℝ) ^ m / (1000 : ℝ) ^ m = ((1 : ℝ) / 10) ^ m := by
      rw [← div_pow]
      norm_num
    calc
      (8 / (1000 : ℝ) ^ m) * ((100 : ℝ) ^ m / 99)
        = (8 / 99 : ℝ) * ((100 : ℝ) ^ m / (1000 : ℝ) ^ m) := by ring
      _ = (8 / 99 : ℝ) * ((1 : ℝ) / 10) ^ m := by rw [hdiv]
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range m, (100 : ℝ) ^ n :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have h5 : 2 * Real.pi * |t₁ - t₂| * ∑ n ∈ Finset.range m, (100 : ℝ) ^ n ≤
      (8 / (1000 : ℝ) ^ m) * ((100 : ℝ) ^ m / 99) :=
    mul_le_mul h3 hgeom hsum_nonneg (by positivity)
  linarith

private lemma weier_oscillation (m k : ℕ) (t₁ t₂ : ℝ)
    (ht₁ : (k : ℝ) / (1000 : ℝ) ^ m < t₁ ∧ t₁ < ((k : ℝ) + 1 / 6) / (1000 : ℝ) ^ m)
    (ht₂ : ((k : ℝ) + 1 / 3) / (1000 : ℝ) ^ m < t₂ ∧ t₂ < ((k : ℝ) + 1 / 2) / (1000 : ℝ) ^ m) :
    (1 / 2 : ℝ) * ((1 : ℝ) / 10) ^ m < weier t₁ - weier t₂ := by
  have hb_pos : (0 : ℝ) < (1000 : ℝ) ^ m := by positivity
  have hdist : |t₁ - t₂| ≤ 1 / (1000 : ℝ) ^ m := by
    rw [abs_le]
    have hlt1 : t₁ < t₂ := by
      have : ((k : ℝ) + 1 / 6) / (1000 : ℝ) ^ m < ((k : ℝ) + 1 / 3) / (1000 : ℝ) ^ m := by
        exact div_lt_div_of_pos_right (by linarith) hb_pos
      linarith [ht₁.2, ht₂.1]
    have hsub : t₂ - t₁ < 1 / (1000 : ℝ) ^ m := by
      have : ((k : ℝ) + 1 / 2) / (1000 : ℝ) ^ m - (k : ℝ) / (1000 : ℝ) ^ m =
          (1 / 2) / (1000 : ℝ) ^ m := by ring
      have : (1 / 2 : ℝ) / (1000 : ℝ) ^ m < 1 / (1000 : ℝ) ^ m :=
        div_lt_div_of_pos_right (by norm_num) hb_pos
      linarith [ht₁.1, ht₂.2]
    constructor <;> linarith
  have hsplit : ∀ t : ℝ, weier t =
      (∑ n ∈ Finset.range m, weierTerm n t) + weierTerm m t +
        ∑' n : ℕ, weierTerm (n + (m + 1)) t := by
    intro t
    unfold weier
    rw [← (summable_weierTerm t).sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ]
  have hcos1 : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * (1000 : ℝ) ^ m * t₁) := by
    let θ₁ : ℝ := 2 * Real.pi * ((1000 : ℝ) ^ m * t₁ - (k : ℝ))
    have harg : 2 * Real.pi * (1000 : ℝ) ^ m * t₁ = θ₁ + (k : ℕ) * (2 * Real.pi) := by
      dsimp [θ₁]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    have hu1 : (k : ℝ) < (1000 : ℝ) ^ m * t₁ := by
      have := (div_lt_iff₀ hb_pos).mp ht₁.1
      linarith
    have hu2 : (1000 : ℝ) ^ m * t₁ < (k : ℝ) + 1 / 6 := by
      have := (lt_div_iff₀ hb_pos).mp ht₁.2
      linarith
    have hθ_nonneg : 0 ≤ θ₁ := by
      dsimp [θ₁]
      have : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hθ_le : θ₁ ≤ Real.pi / 3 := by
      dsimp [θ₁]
      have : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hpi_le : Real.pi / 3 ≤ Real.pi := by linarith [Real.pi_pos]
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ_nonneg hpi_le hθ_le
  have hcos2 : Real.cos (2 * Real.pi * (1000 : ℝ) ^ m * t₂) ≤ -(1 / 2 : ℝ) := by
    let θ₂ : ℝ := 2 * Real.pi * ((1000 : ℝ) ^ m * t₂ - (k : ℝ))
    have harg : 2 * Real.pi * (1000 : ℝ) ^ m * t₂ = θ₂ + (k : ℕ) * (2 * Real.pi) := by
      dsimp [θ₂]
      ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
    have hu1 : (k : ℝ) + 1 / 3 < (1000 : ℝ) ^ m * t₂ := by
      have := (div_lt_iff₀ hb_pos).mp ht₂.1
      linarith
    have hu2 : (1000 : ℝ) ^ m * t₂ < (k : ℝ) + 1 / 2 := by
      have := (lt_div_iff₀ hb_pos).mp ht₂.2
      linarith
    have hθ_ge : 2 * Real.pi / 3 ≤ θ₂ := by
      dsimp [θ₂]
      have : 0 < Real.pi := Real.pi_pos
      nlinarith
    have hθ_le : θ₂ ≤ Real.pi := by
      dsimp [θ₂]
      have : 0 < Real.pi := Real.pi_pos
      nlinarith
    have h2pi_nonneg : 0 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
    rw [← cos_two_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h2pi_nonneg hθ_le hθ_ge
  have hmain : ((1 : ℝ) / 10) ^ m ≤ weierTerm m t₁ - weierTerm m t₂ := by
    unfold weierTerm
    have ha : 0 < ((1 : ℝ) / 10) ^ m := by positivity
    nlinarith
  have hhead := weier_head_bound m t₁ t₂ hdist
  have htail1 := weier_tail_bound m t₁
  have htail2 := weier_tail_bound m t₂
  rw [hsplit t₁, hsplit t₂]
  have hha := (abs_le.mp hhead).1
  have ht1a := (abs_le.mp htail1).1
  have ht2b := (abs_le.mp htail2).2
  have ha : 0 < ((1 : ℝ) / 10) ^ m := by positivity
  linarith

private lemma functional_ge_of_contDiffOn_two {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc (0 : ℝ) 1)) :
    ((ENNReal.ofReal (1 / 6 : ℝ) : ENNReal) : EReal) ≤
      OMA.S_mo_392197.functional 0 1 integrand y := by
  rw [functional_integrand_eq]
  rw [EReal.coe_ennreal_le_coe_ennreal_iff]
  let g : ℝ → ℝ := derivWithin y (Set.Icc 0 1)
  obtain ⟨K, hK_nonneg, hK⟩ := exists_lipschitz_bound_of_contDiffOn_two hy
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * K ≤ (100 : ℝ) ^ m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * K)
    refine ⟨m, ?_⟩
    have hnat : m < 100 ^ m := Nat.lt_pow_self (by norm_num : 1 < 100)
    have hreal : (m : ℝ) < (100 : ℝ) ^ m := by exact_mod_cast hnat
    linarith
  have hb_pos : (0 : ℝ) < (1000 : ℝ) ^ m := by positivity
  let P : ℕ → Set ℝ := fun k =>
    Set.Ioo ((k : ℝ) / (1000 : ℝ) ^ m) (((k : ℝ) + 1 / 6) / (1000 : ℝ) ^ m)
  let N : ℕ → Set ℝ := fun k =>
    Set.Ioo (((k : ℝ) + 1 / 3) / (1000 : ℝ) ^ m) (((k : ℝ) + 1 / 2) / (1000 : ℝ) ^ m)
  have hP_sub : ∀ k < 1000 ^ m, P k ⊆ Set.Icc (0 : ℝ) 1 := by
    intro k hk t ht
    have hk_le : (k : ℝ) + 1 ≤ (1000 : ℝ) ^ m := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) (le_of_lt ht.1)
    · have h1 : ((k : ℝ) + 1 / 6) / (1000 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one hb_pos]
        linarith
      exact le_trans (le_of_lt ht.2) h1
  have hN_sub : ∀ k < 1000 ^ m, N k ⊆ Set.Icc (0 : ℝ) 1 := by
    intro k hk t ht
    have hk_le : (k : ℝ) + 1 ≤ (1000 : ℝ) ^ m := by exact_mod_cast hk
    constructor
    · exact le_trans (by positivity) (le_of_lt ht.1)
    · have h1 : ((k : ℝ) + 1 / 2) / (1000 : ℝ) ^ m ≤ 1 := by
        rw [div_le_one hb_pos]
        linarith
      exact le_trans (le_of_lt ht.2) h1
  have hmiss : ∀ k < 1000 ^ m, (∀ t ∈ P k, g t ≠ weier t) ∨ (∀ t ∈ N k, g t ≠ weier t) := by
    intro k hk
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨t₁, ht₁, hg₁⟩, ⟨t₂, ht₂, hg₂⟩⟩ := hboth
    have hosc := weier_oscillation m k t₁ t₂ ht₁ ht₂
    have hlip := hK t₁ (hP_sub k hk ht₁) t₂ (hN_sub k hk ht₂)
    have hdist : |t₁ - t₂| ≤ 1 / (1000 : ℝ) ^ m := by
      rw [abs_le]
      have hlt1 : t₁ < t₂ := by
        have : ((k : ℝ) + 1 / 6) / (1000 : ℝ) ^ m < ((k : ℝ) + 1 / 3) / (1000 : ℝ) ^ m :=
          div_lt_div_of_pos_right (by linarith) hb_pos
        linarith [ht₁.2, ht₂.1]
      have hsub : t₂ - t₁ < 1 / (1000 : ℝ) ^ m := by
        have : ((k : ℝ) + 1 / 2) / (1000 : ℝ) ^ m - (k : ℝ) / (1000 : ℝ) ^ m =
            (1 / 2) / (1000 : ℝ) ^ m := by ring
        have : (1 / 2 : ℝ) / (1000 : ℝ) ^ m < 1 / (1000 : ℝ) ^ m :=
          div_lt_div_of_pos_right (by norm_num) hb_pos
        linarith [ht₁.1, ht₂.2]
      constructor <;> linarith
    have hKbound : K * |t₁ - t₂| ≤ (1 / 2 : ℝ) * ((1 : ℝ) / 10) ^ m := by
      calc
        K * |t₁ - t₂| ≤ K * (1 / (1000 : ℝ) ^ m) := mul_le_mul_of_nonneg_left hdist hK_nonneg
        _ ≤ ((1 / 2 : ℝ) * (100 : ℝ) ^ m) * (1 / (1000 : ℝ) ^ m) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
        _ = (1 / 2 : ℝ) * ((100 : ℝ) ^ m / (1000 : ℝ) ^ m) := by ring
        _ = (1 / 2 : ℝ) * ((1 : ℝ) / 10) ^ m := by
          rw [← div_pow]
          norm_num
    have hle : weier t₁ - weier t₂ ≤ |g t₁ - g t₂| := by
      rw [← hg₁, ← hg₂]
      exact le_abs_self _
    linarith
  classical
  let A : ℕ → Set ℝ := fun k => if (∀ t ∈ P k, g t ≠ weier t) then P k else N k
  have hA_sub_J : ∀ k : ℕ, A k ⊆ Set.Ioo ((k : ℝ) / (1000 : ℝ) ^ m) (((k : ℝ) + 1) / (1000 : ℝ) ^ m) := by
    intro k t ht
    dsimp [A] at ht
    split_ifs at ht with h
    · exact ⟨ht.1, lt_trans ht.2 (div_lt_div_of_pos_right (by linarith) hb_pos)⟩
    · exact ⟨lt_trans (div_lt_div_of_pos_right (by linarith) hb_pos) ht.1,
        lt_trans ht.2 (div_lt_div_of_pos_right (by linarith) hb_pos)⟩
  have hA_sub : ∀ k ∈ Finset.range (1000 ^ m), A k ⊆ Set.Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : k < 1000 ^ m := Finset.mem_range.mp hk
    dsimp [A]
    split_ifs
    · exact hP_sub k hk'
    · exact hN_sub k hk'
  have hA_meas : ∀ k ∈ Finset.range (1000 ^ m), MeasurableSet (A k) := by
    intro k _
    dsimp [A]
    split_ifs <;> exact measurableSet_Ioo
  have hA_disj : Set.PairwiseDisjoint (Finset.range (1000 ^ m) : Set ℕ) A := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have h1 := hA_sub_J k₁ ht₁
    have h2 := hA_sub_J k₂ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have : ((k₁ : ℝ) + 1) / (1000 : ℝ) ^ m ≤ (k₂ : ℝ) / (1000 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hk (le_of_lt hb_pos)
      linarith [h1.2, h2.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have : ((k₂ : ℝ) + 1) / (1000 : ℝ) ^ m ≤ (k₁ : ℝ) / (1000 : ℝ) ^ m :=
        div_le_div_of_nonneg_right hk (le_of_lt hb_pos)
      linarith [h2.2, h1.1]
  have hA_one : ∀ k ∈ Finset.range (1000 ^ m), ∀ t ∈ A k,
      ENNReal.ofReal (integrand t (y t) (g t)) = 1 := by
    intro k hk t ht
    have hk' : k < 1000 ^ m := Finset.mem_range.mp hk
    have hne : g t ≠ weier t := by
      dsimp [A] at ht
      split_ifs at ht with h
      · exact h t ht
      · rcases hmiss k hk' with hP | hN
        · exact absurd hP h
        · exact hN t ht
    unfold integrand
    simp [hne]
  have hA_vol : ∀ k ∈ Finset.range (1000 ^ m),
      volume (A k) = ENNReal.ofReal ((1 / 6 : ℝ) / (1000 : ℝ) ^ m) := by
    intro k _
    dsimp [A]
    split_ifs
    · rw [Real.volume_Ioo]
      congr 1
      ring
    · rw [Real.volume_Ioo]
      congr 1
      ring
  have hU_sub : (⋃ k ∈ Finset.range (1000 ^ m), A k) ⊆ Set.Icc (0 : ℝ) 1 :=
    Set.iUnion₂_subset hA_sub
  calc
    ENNReal.ofReal (1 / 6 : ℝ)
      = ((1000 ^ m : ℕ) : ENNReal) * ENNReal.ofReal ((1 / 6 : ℝ) / (1000 : ℝ) ^ m) := by
        rw [← ENNReal.ofReal_natCast (1000 ^ m), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hcast : ((1000 ^ m : ℕ) : ℝ) = (1000 : ℝ) ^ m := by push_cast; rfl
        rw [hcast]
        field_simp
    _ = ∑ _k ∈ Finset.range (1000 ^ m), ENNReal.ofReal ((1 / 6 : ℝ) / (1000 : ℝ) ^ m) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ∑ k ∈ Finset.range (1000 ^ m), volume (A k) := by
        refine Finset.sum_congr rfl (fun k hk => (hA_vol k hk).symm)
    _ = ∑ k ∈ Finset.range (1000 ^ m), ∫⁻ _t in A k, (1 : ENNReal) := by
        refine Finset.sum_congr rfl (fun k _ => by simp)
    _ = ∑ k ∈ Finset.range (1000 ^ m),
          ∫⁻ t in A k, ENNReal.ofReal (integrand t (y t) (g t)) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        refine setLIntegral_congr_fun (hA_meas k hk) (fun t ht => (hA_one k hk t ht).symm)
    _ = ∫⁻ t in ⋃ k ∈ Finset.range (1000 ^ m), A k,
          ENNReal.ofReal (integrand t (y t) (g t)) := by
        rw [lintegral_biUnion_finset hA_disj hA_meas]
    _ ≤ ∫⁻ t in Set.Icc (0 : ℝ) 1,
          ENNReal.ofReal (integrand t (y t) (g t)) :=
        lintegral_mono_set hU_sub

end OMA.P_mo_392197

theorem OMA.solution : type_of% @OMA.S_mo_392197.main := by
  refine ⟨0, 1, OMA.P_mo_392197.integrand, by norm_num, ?_, ?_⟩
  · intro y hy
    exact OMA.P_mo_392197.hasExtIntegral_integrand hy
  · have h1 :
        sInf { v : EReal | ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Set.Icc 0 1) ∧
          v = OMA.S_mo_392197.functional 0 1 OMA.P_mo_392197.integrand y } ≤ 0 :=
      sInf_le ⟨OMA.P_mo_392197.y0, OMA.P_mo_392197.contDiffOn_one_y0,
        OMA.P_mo_392197.functional_y0.symm⟩
    have h2 :
        ((ENNReal.ofReal (1 / 6 : ℝ) : ENNReal) : EReal) ≤
        sInf { v : EReal | ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
          v = OMA.S_mo_392197.functional 0 1 OMA.P_mo_392197.integrand y } := by
      refine le_sInf ?_
      rintro v ⟨y, hy, rfl⟩
      exact OMA.P_mo_392197.functional_ge_of_contDiffOn_two hy
    have hpos : (0 : EReal) < ((ENNReal.ofReal (1 / 6 : ℝ) : ENNReal) : EReal) := by
      change ((0 : ENNReal) : EReal) < ((ENNReal.ofReal (1 / 6 : ℝ) : ENNReal) : EReal)
      rw [EReal.coe_ennreal_lt_coe_ennreal_iff]
      exact ENNReal.ofReal_pos.mpr (by norm_num)
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hpos h2)
