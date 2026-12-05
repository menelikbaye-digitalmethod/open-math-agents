import OMAStatements.S_mo_89446

namespace OMA.S_mo_89446

open MeasureTheory Filter Topology Finset Complex
open scoped ContDiff ENNReal

/-- The geometric-scale sum `∑_{k<N} 2^{-k} min(4^k x, 1)` is at most `2`, and at most
`3 √x - x` for `x ≤ 1`. -/
private theorem scale_sum_le (N : ℕ) : ∀ x : ℝ, 0 ≤ x →
    (∑ k ∈ range N, (1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * x) 1) ≤ 2 ∧
    (x ≤ 1 → (∑ k ∈ range N, (1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * x) 1) ≤
      3 * Real.sqrt x - x) := by
  induction N with
  | zero =>
    intro x hx
    simp only [range_zero, sum_empty]
    refine ⟨by norm_num, fun h1 => ?_⟩
    have hs := Real.sq_sqrt hx
    have h0 := Real.sqrt_nonneg x
    have : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
    nlinarith
  | succ N ih =>
    intro x hx
    have hsplit : (∑ k ∈ range (N + 1), (1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * x) 1) =
        (1 / 2) * (∑ k ∈ range N, (1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * (4 * x)) 1) +
          min x 1 := by
      rw [sum_range_succ', mul_sum]
      congr 1
      · refine sum_congr rfl fun k _ => ?_
        rw [pow_succ, pow_succ, mul_assoc ((4:ℝ)^k) 4 x]
        ring
      · simp
    rw [hsplit]
    obtain ⟨ih1, ih2⟩ := ih (4 * x) (by positivity)
    have hm1 : min x 1 ≤ 1 := min_le_right _ _
    have hmx : min x 1 ≤ x := min_le_left _ _
    refine ⟨by linarith, fun h1 => ?_⟩
    have hs := Real.sq_sqrt hx
    have h0 := Real.sqrt_nonneg x
    by_cases h4 : 4 * x ≤ 1
    · have := ih2 h4
      have hsq : Real.sqrt (4 * x) = 2 * Real.sqrt x := by
        rw [Real.sqrt_mul (by norm_num)]
        rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq] at this
      linarith
    · have hgt : 1 / 2 < Real.sqrt x := by
        by_contra hc
        push_neg at hc
        nlinarith
      have hle : Real.sqrt x ≤ 1 := by rw [Real.sqrt_le_one]; exact h1
      nlinarith

/-- Telescoping along a partition. -/
private theorem fin_telescope : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ),
    ∑ i : Fin n, (t i.succ - t i.castSucc) = t (Fin.last n) - t 0 := by
  intro n
  induction n with
  | zero => intro t; simp
  | succ n ih =>
    intro t
    rw [Fin.sum_univ_castSucc]
    have := ih (fun i => t i.castSucc)
    simp only [Fin.succ_castSucc]
    rw [this, Fin.succ_last, Fin.castSucc_zero]
    ring

/-- Lipschitz and bounded estimate for points on the unit circle. -/
private theorem norm_exp_sub_le (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ ≤ min |a - b| 2 := by
  refine le_min ?_ ?_
  · have h : exp (a * I) - exp (b * I) = exp (b * I) * (exp (I * ((a - b : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add]
      push_cast
      ring_nf
    rw [h, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    simpa [Real.norm_eq_abs] using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b))
  · calc ‖exp (a * I) - exp (b * I)‖ ≤ ‖exp (a * I)‖ + ‖exp (b * I)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I]; norm_num

private theorem scale_sum_le_sqrt (N : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ k ∈ range N, (1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * x) 1) ≤ 3 * Real.sqrt x := by
  obtain ⟨h1, h2⟩ := scale_sum_le N x hx
  by_cases hx1 : x ≤ 1
  · linarith [h2 hx1]
  · have : 1 ≤ Real.sqrt x := by rw [Real.one_le_sqrt]; linarith
    linarith

/-- The curves: `γ_n(t) = (1/n) ∑_{k < n²} 2^{-k} e^{2π i 4^k t}`. -/
private noncomputable def curve (n : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n ^ 2), (((1 / n : ℝ) * (1 / 2) ^ k : ℝ) : ℂ) *
    exp (((2 * Real.pi * 4 ^ k * t : ℝ) : ℂ) * I)

private theorem curve_incr (n : ℕ) (t s : ℝ) :
    ‖curve n t - curve n s‖ ≤ (6 * Real.pi / n) * Real.sqrt |t - s| := by
  have hpi := Real.pi_pos
  have hn : (0 : ℝ) ≤ 1 / n := by positivity
  unfold curve
  rw [← sum_sub_distrib]
  calc ‖∑ k ∈ range (n ^ 2), ((((1 / n : ℝ) * (1 / 2) ^ k : ℝ) : ℂ) *
          exp (((2 * Real.pi * 4 ^ k * t : ℝ) : ℂ) * I) -
        (((1 / n : ℝ) * (1 / 2) ^ k : ℝ) : ℂ) * exp (((2 * Real.pi * 4 ^ k * s : ℝ) : ℂ) * I))‖
      ≤ ∑ k ∈ range (n ^ 2), ‖(((1 / n : ℝ) * (1 / 2) ^ k : ℝ) : ℂ) *
          exp (((2 * Real.pi * 4 ^ k * t : ℝ) : ℂ) * I) -
        (((1 / n : ℝ) * (1 / 2) ^ k : ℝ) : ℂ) * exp (((2 * Real.pi * 4 ^ k * s : ℝ) : ℂ) * I)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ range (n ^ 2), (2 * Real.pi / n) *
          ((1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * |t - s|) 1) := by
        refine sum_le_sum fun k _ => ?_
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
        have hE := norm_exp_sub_le (2 * Real.pi * 4 ^ k * t) (2 * Real.pi * 4 ^ k * s)
        have habs : |2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ k * s| =
            2 * Real.pi * (4 ^ k * |t - s|) := by
          rw [show 2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ k * s =
            (2 * Real.pi * 4 ^ k) * (t - s) by ring, abs_mul,
            abs_of_nonneg (by positivity)]
          ring
        rw [habs] at hE
        have hmin : min (2 * Real.pi * (4 ^ k * |t - s|)) 2 ≤
            2 * Real.pi * min ((4 : ℝ) ^ k * |t - s|) 1 := by
          rw [mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
          refine min_le_min le_rfl ?_
          linarith [Real.pi_gt_three]
        calc 1 / (n : ℝ) * (1 / 2) ^ k *
              ‖exp (((2 * Real.pi * 4 ^ k * t : ℝ) : ℂ) * I) -
                exp (((2 * Real.pi * 4 ^ k * s : ℝ) : ℂ) * I)‖
            ≤ 1 / (n : ℝ) * (1 / 2) ^ k * (2 * Real.pi * min ((4 : ℝ) ^ k * |t - s|) 1) :=
              mul_le_mul_of_nonneg_left (hE.trans hmin) (by positivity)
          _ = (2 * Real.pi / n) * ((1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * |t - s|) 1) := by ring
    _ = (2 * Real.pi / n) *
          ∑ k ∈ range (n ^ 2), ((1 / 2 : ℝ) ^ k * min ((4 : ℝ) ^ k * |t - s|) 1) := by
        rw [mul_sum]
    _ ≤ (2 * Real.pi / n) * (3 * Real.sqrt |t - s|) :=
        mul_le_mul_of_nonneg_left (scale_sum_le_sqrt _ _ (abs_nonneg _)) (by positivity)
    _ = (6 * Real.pi / n) * Real.sqrt |t - s| := by ring

private theorem pVar_curve_le (n : ℕ) :
    pVariation 2 (curve n) ≤ ENNReal.ofReal (6 * Real.pi / n) := by
  have hpi := Real.pi_pos
  unfold pVariation
  refine iSup_le fun m => iSup_le fun t => iSup_le fun hmono => iSup_le fun h0 =>
    iSup_le fun hl => ?_
  refine ENNReal.ofReal_le_ofReal ?_
  set C : ℝ := 6 * Real.pi / n with hC
  have hC0 : 0 ≤ C := by positivity
  have hsum : (∑ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2 : ℝ)) ≤ C ^ 2 := by
    calc (∑ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2 : ℝ))
        ≤ ∑ i : Fin m, C ^ 2 * (t i.succ - t i.castSucc) := by
          refine sum_le_sum fun i _ => ?_
          rw [Real.rpow_two]
          have hd : 0 ≤ t i.succ - t i.castSucc :=
            sub_nonneg.mpr (hmono (Fin.castSucc_le_succ i))
          have h := curve_incr n (t i.succ) (t i.castSucc)
          rw [abs_of_nonneg hd] at h
          calc ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ 2
              ≤ (C * Real.sqrt (t i.succ - t i.castSucc)) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h 2
            _ = C ^ 2 * (t i.succ - t i.castSucc) := by
                rw [mul_pow, Real.sq_sqrt hd]
      _ = C ^ 2 := by rw [← mul_sum, fin_telescope, hl, h0]; ring
  calc (∑ i : Fin m, ‖curve n (t i.succ) - curve n (t i.castSucc)‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
      ≤ (C ^ 2) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (sum_nonneg fun i _ => by positivity) hsum (by norm_num)
    _ = C := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hC0]

private theorem pVar_tendsto :
    Tendsto (fun n => pVariation 2 (curve n)) atTop (𝓝 0) := by
  have hup : Tendsto (fun n : ℕ => ENNReal.ofReal (6 * Real.pi / n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => zero_le) (fun n => pVar_curve_le n)

private theorem integral_cos_orth (j k : ℕ) :
    (∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ j * t)) =
      if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk
    simp
  · have hne : (4 : ℝ) ^ k ≠ 4 ^ j := by
      intro h
      exact hjk ((pow_right_injective₀ (by norm_num : (0:ℝ) < 4) (by norm_num)) h).symm
    set c : ℝ := 2 * Real.pi * (4 ^ k - 4 ^ j) with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne)
    have hfun : (fun t : ℝ => Real.cos (2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ j * t)) =
        fun t => Real.cos (c * t) := by
      funext t; rw [hc]; ring_nf
    rw [hfun, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc0, integral_cos]
    have hs : Real.sin c = 0 := by
      have : c = ((2 * (4 ^ k - 4 ^ j) : ℤ) : ℝ) * Real.pi := by
        rw [hc]; push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    simp [hs]

private theorem curve_re (n : ℕ) : (fun s => (curve n s).re) = fun s =>
    ∑ k ∈ range (n ^ 2), (1 / n * (1 / 2) ^ k : ℝ) * Real.cos (2 * Real.pi * 4 ^ k * s) := by
  funext s
  unfold curve
  rw [Complex.re_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

private theorem curve_im (n : ℕ) : (fun s => (curve n s).im) = fun s =>
    ∑ k ∈ range (n ^ 2), (1 / n * (1 / 2) ^ k : ℝ) * Real.sin (2 * Real.pi * 4 ^ k * s) := by
  funext s
  unfold curve
  rw [Complex.im_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

private theorem deriv_curve_re (n : ℕ) (t : ℝ) : deriv (fun s => (curve n s).re) t =
    ∑ k ∈ range (n ^ 2), (1 / n * (1 / 2) ^ k : ℝ) *
      (-Real.sin (2 * Real.pi * 4 ^ k * t) * (2 * Real.pi * 4 ^ k)) := by
  rw [curve_re]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  have := ((Real.hasDerivAt_cos _).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi * 4 ^ k))).const_mul (1 / n * (1 / 2) ^ k : ℝ)
  simpa only [Function.comp_def, id, mul_one] using this

private theorem deriv_curve_im (n : ℕ) (t : ℝ) : deriv (fun s => (curve n s).im) t =
    ∑ k ∈ range (n ^ 2), (1 / n * (1 / 2) ^ k : ℝ) *
      (Real.cos (2 * Real.pi * 4 ^ k * t) * (2 * Real.pi * 4 ^ k)) := by
  rw [curve_im]
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro k _
  have := ((Real.hasDerivAt_sin _).comp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi * 4 ^ k))).const_mul (1 / n * (1 / 2) ^ k : ℝ)
  simpa only [Function.comp_def, id, mul_one] using this

private theorem area_curve (n : ℕ) (hn : 1 ≤ n) : enclosedArea (curve n) = Real.pi := by
  have hint : ∀ t, ((curve n t).re * deriv (fun s => (curve n s).im) t -
      (curve n t).im * deriv (fun s => (curve n s).re) t) =
      ∑ j ∈ range (n ^ 2), ∑ k ∈ range (n ^ 2),
        ((1 / n * (1 / 2) ^ j : ℝ) * (1 / n * (1 / 2) ^ k : ℝ) * (2 * Real.pi * 4 ^ k)) *
          Real.cos (2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ j * t) := by
    intro t
    rw [deriv_curve_re, deriv_curve_im, show (curve n t).re = _ from congrFun (curve_re n) t,
      show (curve n t).im = _ from congrFun (curve_im n) t, sum_mul_sum, sum_mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [Real.cos_sub]
    ring
  unfold enclosedArea
  simp_rw [hint]
  have hinner : ∀ j : ℕ, (∫ t in (0 : ℝ)..1, ∑ k ∈ range (n ^ 2),
        ((1 / n * (1 / 2) ^ j : ℝ) * (1 / n * (1 / 2) ^ k : ℝ) * (2 * Real.pi * 4 ^ k)) *
          Real.cos (2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ j * t)) =
      ∑ k ∈ range (n ^ 2), ∫ t in (0 : ℝ)..1,
        ((1 / n * (1 / 2) ^ j : ℝ) * (1 / n * (1 / 2) ^ k : ℝ) * (2 * Real.pi * 4 ^ k)) *
          Real.cos (2 * Real.pi * 4 ^ k * t - 2 * Real.pi * 4 ^ j * t) := fun j =>
    intervalIntegral.integral_finsetSum (fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp_rw [hinner, intervalIntegral.integral_const_mul, integral_cos_orth, mul_ite, mul_one,
    mul_zero, sum_ite_eq]
  rw [sum_congr rfl (fun x hx => if_pos hx)]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hterm : ∀ x : ℕ, 1 / (n : ℝ) * (1 / 2) ^ x * (1 / ↑n * (1 / 2) ^ x) *
      (2 * Real.pi * 4 ^ x) = 2 * Real.pi / (n : ℝ) ^ 2 := by
    intro x
    have h4 : ((1 / 2 : ℝ) ^ x) * ((1 / 2) ^ x) * 4 ^ x = 1 := by
      rw [← mul_pow, ← mul_pow]; norm_num
    rw [show 1 / (n : ℝ) * (1 / 2) ^ x * (1 / ↑n * (1 / 2) ^ x) * (2 * Real.pi * 4 ^ x) =
      2 * Real.pi / (n : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ x * (1 / 2) ^ x * 4 ^ x) by ring, h4, mul_one]
  simp_rw [hterm]
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

private theorem curve_smooth (n : ℕ) : ContDiff ℝ ∞ (curve n) := by
  unfold curve
  have hof : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  refine ContDiff.sum fun k _ => contDiff_const.mul ?_
  refine Complex.contDiff_exp.comp (ContDiff.mul ?_ contDiff_const)
  exact hof.comp (contDiff_const.mul contDiff_id)

private theorem curve_closed (n : ℕ) : curve n 0 = curve n 1 := by
  unfold curve
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [show ((2 * Real.pi * 4 ^ k * 1 : ℝ) : ℂ) * I = ((4 ^ k : ℕ) : ℂ) * (2 * Real.pi * I) by
    push_cast; ring, Complex.exp_nat_mul_two_pi_mul_I]
  simp

end OMA.S_mo_89446

theorem OMA.solution : type_of% @OMA.S_mo_89446.main := by
  refine ⟨OMA.S_mo_89446.curve, fun n => ⟨⟨1, fun i => ((i : ℕ) : ℝ), ?_, by simp, by simp,
    fun i => (OMA.S_mo_89446.curve_smooth n).contDiffOn⟩, OMA.S_mo_89446.curve_closed n⟩,
    OMA.S_mo_89446.pVar_tendsto, Real.pi, Real.pi_pos,
    Filter.eventually_atTop.2 ⟨1, fun n hn => (OMA.S_mo_89446.area_curve n hn).ge⟩⟩
  intro a b h
  show ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ)
  exact_mod_cast h
