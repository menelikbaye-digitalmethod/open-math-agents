import OMAReductions.R_arxiv_2611_22414_R1

-- Step arxiv-2611.22414.R1.H3: hypothesis H3 of reduction arxiv-2611.22414.R1
-- Credit: @sonyafarmer54-art
--
-- Karamata's Tauberian theorem at the origin with a logarithmic factor, proved by Karamata's
-- polynomial method. Notation: w t = E[exp (-t X)], m t = t ^ α / (log t) ^ q, c = Γ(α + 1) * K,
-- so the hypothesis reads m t * w t → c as t → ∞.
--
-- 1. Rescaling (kf_scale): m t * w (b t) → c * b ^ (-α) for b > 0, since log (b t) / log t → 1.
-- 2. Polynomials (kf_poly_limit): for Q = ∑ c_k y ^ k and Y = exp (-t X),
--      m t * E[Y * Q Y] = ∑ c_k * (m t * w ((k + 1) t)) → c * J Q,  J Q = ∑ c_k (k + 1) ^ (-α).
-- 3. Gamma integral (kf_poly_integral): in the variable u = s ^ α,
--      Γ(α + 1) * J Q = ∫ u in (0, ∞), R (exp (-u ^ (1 / α))),  R y = y * Q y,
--    from Mathlib's integral_exp_neg_mul_rpow with p = 1 / α and b = k + 1.
-- 4. Approximation (kf_upper, kf_lower): for every δ > 0 there are polynomials Q₁, Q₂ with
--      y * Q₁ y ≤ 1_{y ≥ 1/e} ≤ y * Q₂ y on [0, 1],
--      Γ(α + 1) * J Q₁ ≥ 1 - δ  and  Γ(α + 1) * J Q₂ ≤ 1 + δ.
--    Take the continuous cutoff h y = (1 / max y (1/e)) * ramp (kf_cutoff), approximate it by a
--    polynomial within η (Weierstrass) and shift by η. At y = exp (-u ^ (1 / α)) one gets
--      y * Q₂ y ≤ 1_{u < 1 + δ/2} + 2 η y  and  y * Q₁ y ≥ 1_{u < 1 - δ/2} - 2 η y,
--    and integrating in u gives the two bounds with η = δ / (4 Γ(α + 1)).
-- 5. Sandwich (kf_bound_lower, kf_bound_upper): P (X ≤ 1 / t) = E[1_{Y ≥ 1/e}] lies between
--    E[Y * Q₁ Y] and E[Y * Q₂ Y]. The hypothesis is a limit of nonnegative numbers, so K ≥ 0, and
--    m t * P (X ≤ 1 / t) is eventually between K (1 - δ) - o(1) and K (1 + δ) + o(1).
-- 6. Substituting ε = 1 / t turns this into the stated limit as ε → 0+.

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

/-- Rescaling the argument: if `t ^ α / (log t) ^ q * w t → c` then
`t ^ α / (log t) ^ q * w (b * t) → c * b ^ (-α)`, because `log (b * t) / log t → 1`. -/
theorem OMA.kf_scale (w : ℝ → ℝ) (α : ℝ) (q : ℕ) (c b : ℝ) (hb : 0 < b)
    (h : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * w t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * w (b * t)) atTop (𝓝 (c * b ^ (-α))) := by
  have hbt : Tendsto (fun t : ℝ => b * t) atTop atTop := tendsto_id.const_mul_atTop hb
  have h1 : Tendsto (fun t : ℝ => (b * t) ^ α / (Real.log (b * t)) ^ q * w (b * t)) atTop (𝓝 c) :=
    h.comp hbt
  have hlog : Tendsto (fun t : ℝ => Real.log (b * t) / Real.log t) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => Real.log b / Real.log t + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
    rw [zero_add] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with t ht
    have hlt : 0 < Real.log t := Real.log_pos ht
    rw [Real.log_mul hb.ne' (by linarith), add_div, div_self hlt.ne']
  have h3 : Tendsto (fun t : ℝ => (b * t) ^ α / (Real.log (b * t)) ^ q * w (b * t) *
      (b ^ (-α) * (Real.log (b * t) / Real.log t) ^ q)) atTop (𝓝 (c * (b ^ (-α) * 1 ^ q))) :=
    h1.mul (tendsto_const_nhds.mul (hlog.pow q))
  rw [one_pow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop (1 / b)] with t ht ht2
  have ht0 : 0 < t := by linarith
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hbt1 : 1 < b * t := by
    have := mul_lt_mul_of_pos_left ht2 hb
    rwa [mul_one_div_cancel hb.ne'] at this
  have hlbt : 0 < Real.log (b * t) := Real.log_pos hbt1
  have hbα : 0 < b ^ α := Real.rpow_pos_of_pos hb α
  rw [Real.mul_rpow hb.le ht0.le, Real.rpow_neg hb.le, div_pow]
  field_simp

/-- Expanding `y * Q(y)` at `y = exp z` into exponentials. -/
theorem OMA.kf_expand (Q : Polynomial ℝ) (z : ℝ) :
    Real.exp z * Q.eval (Real.exp z) =
      ∑ k ∈ Q.support, Q.coeff k * Real.exp (((k : ℝ) + 1) * z) := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul]
  ring

/-- The Gamma integral in the variable `u = s ^ α`. -/
theorem OMA.kf_gamma (α : ℝ) (hα : 0 < α) (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ => Real.exp (b * -u ^ (1 / α))) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (b * -u ^ (1 / α)) = Real.Gamma (α + 1) * b ^ (-α) := by
  have hval := integral_exp_neg_mul_rpow (p := 1 / α) (b := b) (by positivity) hb
  have e1 : (-1 : ℝ) / (1 / α) = -α := by field_simp
  have e2 : (1 : ℝ) / (1 / α) = α := by field_simp
  rw [e1, e2] at hval
  have hfun : (fun u : ℝ => Real.exp (b * -u ^ (1 / α))) =
      fun u : ℝ => Real.exp (-b * u ^ (1 / α)) := by
    funext u
    congr 1
    ring
  rw [hfun]
  have hpos : 0 < b ^ (-α) * Real.Gamma (α + 1) :=
    mul_pos (Real.rpow_pos_of_pos hb _) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨?_, by rw [hval]; ring⟩
  by_contra hni
  have := integral_undef hni
  rw [hval] at this
  linarith

/-- The functional `Q ↦ Γ(α + 1) * ∑ c_k (k + 1) ^ (-α)` as an integral. -/
theorem OMA.kf_poly_integral (α : ℝ) (hα : 0 < α) (Q : Polynomial ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u ^ (1 / α)) * Q.eval (Real.exp (-u ^ (1 / α))))
      (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u ^ (1 / α)) * Q.eval (Real.exp (-u ^ (1 / α))) =
      Real.Gamma (α + 1) * ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) := by
  have hfun : (fun u : ℝ => Real.exp (-u ^ (1 / α)) * Q.eval (Real.exp (-u ^ (1 / α)))) =
      fun u : ℝ => ∑ k ∈ Q.support, Q.coeff k * Real.exp (((k : ℝ) + 1) * -u ^ (1 / α)) := by
    funext u
    exact OMA.kf_expand Q _
  have hint : ∀ k ∈ Q.support, Integrable
      (fun u : ℝ => Q.coeff k * Real.exp (((k : ℝ) + 1) * -u ^ (1 / α)))
      (volume.restrict (Set.Ioi 0)) := fun k _ =>
    ((OMA.kf_gamma α hα ((k : ℝ) + 1) (by positivity)).1).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, (OMA.kf_gamma α hα ((k : ℝ) + 1) (by positivity)).2]
  ring

/-- The integral of the indicator of `u < c` over `u > 0`. -/
theorem OMA.kf_indicator (c : ℝ) (hc : 0 ≤ c) :
    IntegrableOn (fun u : ℝ => if u < c then (1 : ℝ) else 0) (Set.Ioi 0) ∧
    ∫ u in Set.Ioi (0 : ℝ), (if u < c then (1 : ℝ) else 0) = c := by
  have hfun : (fun u : ℝ => if u < c then (1 : ℝ) else 0) =
      (Set.Iio c).indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp [Set.indicator, Set.mem_Iio]
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Iio c = Set.Ioo 0 c := by
    ext u
    simp [Set.mem_Ioo]
  rw [hfun]
  constructor
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, Set.inter_comm, hset]
    exact (continuous_const.integrableOn_Icc (a := 0) (b := c)).mono_set Set.Ioo_subset_Icc_self
  · rw [setIntegral_indicator measurableSet_Iio, hset, setIntegral_const,
      Real.volume_real_Ioo_of_le hc]
    simp

/-- A continuous cutoff: `h y = 1 / y` for `y ≥ b`, `h y = 0` for `y ≤ a`, and `0 ≤ y * h y ≤ 1`. -/
theorem OMA.kf_cutoff (a b : ℝ) (hab : a < b) (hb : Real.exp (-1) ≤ b) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ y, b ≤ y → y * h y = 1) ∧ (∀ y, y ≤ a → h y = 0) ∧
      (∀ y, 0 ≤ y → 0 ≤ y * h y ∧ y * h y ≤ 1) := by
  have hba : 0 < b - a := by linarith
  have hm : ∀ y : ℝ, 0 < max y (Real.exp (-1)) := fun y =>
    lt_max_of_lt_right (Real.exp_pos _)
  refine ⟨fun y => (max y (Real.exp (-1)))⁻¹ * max 0 (min 1 ((y - a) / (b - a))), ?_, ?_, ?_, ?_⟩
  · exact ((continuous_id.max continuous_const).inv₀ fun y => (hm y).ne').mul
      (continuous_const.max
        (continuous_const.min ((continuous_id.sub continuous_const).div_const _)))
  · intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le (Real.exp_pos _) (hb.trans hy)
    have h1 : max y (Real.exp (-1)) = y := max_eq_left (hb.trans hy)
    have h2 : 1 ≤ (y - a) / (b - a) := by
      rw [le_div_iff₀ hba]
      linarith
    have h3 : min 1 ((y - a) / (b - a)) = 1 := min_eq_left h2
    show y * ((max y (Real.exp (-1)))⁻¹ * max 0 (min 1 ((y - a) / (b - a)))) = 1
    rw [h1, h3, max_eq_right zero_le_one, mul_one, mul_inv_cancel₀ hy0.ne']
  · intro y hy
    have h2 : (y - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le
    have h3 : min 1 ((y - a) / (b - a)) ≤ 0 := (min_le_right _ _).trans h2
    show (max y (Real.exp (-1)))⁻¹ * max 0 (min 1 ((y - a) / (b - a))) = 0
    rw [max_eq_left h3, mul_zero]
  · intro y hy
    have hr0 : 0 ≤ max 0 (min 1 ((y - a) / (b - a))) := le_max_left _ _
    have hr1 : max 0 (min 1 ((y - a) / (b - a))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have hq0 : 0 ≤ y * (max y (Real.exp (-1)))⁻¹ := mul_nonneg hy (inv_nonneg.2 (hm y).le)
    have hq1 : y * (max y (Real.exp (-1)))⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (hm y)]
      exact le_max_left _ _
    show 0 ≤ y * ((max y (Real.exp (-1)))⁻¹ * max 0 (min 1 ((y - a) / (b - a)))) ∧
      y * ((max y (Real.exp (-1)))⁻¹ * max 0 (min 1 ((y - a) / (b - a)))) ≤ 1
    rw [← mul_assoc]
    exact ⟨mul_nonneg hq0 hr0, mul_le_one₀ hq1 hr0 hr1⟩

/-- Polynomial majorant of the jump `1_{y ≥ 1/e}` in the form `y * Q y`, with the functional at
most `1 + δ`. -/
theorem OMA.kf_upper (α : ℝ) (hα : 0 < α) (δ : ℝ) (hδ : 0 < δ) :
    ∃ Q : Polynomial ℝ,
      (∀ y : ℝ, 0 ≤ y → y ≤ 1 → (if Real.exp (-1) ≤ y then (1 : ℝ) else 0) ≤ y * Q.eval y) ∧
      Real.Gamma (α + 1) * ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) ≤ 1 + δ := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 + δ / 2 := ⟨_, rfl⟩
  have hc1 : 1 < c := by linarith
  have hcα : 1 < c ^ (1 / α) := Real.one_lt_rpow hc1 (by positivity)
  obtain ⟨h, hcont, hG1, hG2, hG3⟩ := OMA.kf_cutoff (Real.exp (-c ^ (1 / α))) (Real.exp (-1))
    (Real.exp_lt_exp.2 (by linarith)) le_rfl
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / (4 * Real.Gamma (α + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hcont.continuousOn η hη0
  refine ⟨p + Polynomial.C η, ?_, ?_⟩
  · intro y hy0 hy1
    have hpy := abs_lt.1 (hp y ⟨hy0, hy1⟩)
    have hQ : h y ≤ (p + Polynomial.C η).eval y := by
      rw [Polynomial.eval_add, Polynomial.eval_C]
      linarith [hpy.1]
    have hmul : y * h y ≤ y * (p + Polynomial.C η).eval y := mul_le_mul_of_nonneg_left hQ hy0
    split_ifs with hy
    · rw [← hG1 y hy]
      exact hmul
    · exact (hG3 y hy0).1.trans hmul
  · obtain ⟨hint, hval⟩ := OMA.kf_poly_integral α hα (p + Polynomial.C η)
    rw [← hval]
    obtain ⟨hi1, hv1⟩ := OMA.kf_indicator c (by linarith)
    obtain ⟨hi2, hv2⟩ := OMA.kf_gamma α hα 1 one_pos
    have hcmp : ∀ u ∈ Set.Ioi (0 : ℝ),
        Real.exp (-u ^ (1 / α)) * (p + Polynomial.C η).eval (Real.exp (-u ^ (1 / α))) ≤
          (if u < c then (1 : ℝ) else 0) + 2 * η * Real.exp (1 * -u ^ (1 / α)) := by
      intro u hu
      have hu0 : (0 : ℝ) < u := hu
      have hpow : 0 ≤ u ^ (1 / α) := Real.rpow_nonneg hu0.le _
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (-u ^ (1 / α)) := ⟨_, rfl⟩
      rw [one_mul, ← hy]
      have hy0 : 0 < y := hy ▸ Real.exp_pos _
      have hy1 : y ≤ 1 := by
        have h6 : Real.exp (-u ^ (1 / α)) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        rw [Real.exp_zero] at h6
        rw [hy]
        exact h6
      have hpy := abs_lt.1 (hp y ⟨hy0.le, hy1⟩)
      have hQ : (p + Polynomial.C η).eval y ≤ h y + 2 * η := by
        rw [Polynomial.eval_add, Polynomial.eval_C]
        linarith [hpy.2]
      have hmul : y * (p + Polynomial.C η).eval y ≤ y * (h y + 2 * η) :=
        mul_le_mul_of_nonneg_left hQ hy0.le
      have hyh : y * h y ≤ if u < c then (1 : ℝ) else 0 := by
        split_ifs with huc
        · exact (hG3 y hy0.le).2
        · have hcu : c ≤ u := not_lt.1 huc
          have h5 : c ^ (1 / α) ≤ u ^ (1 / α) :=
            Real.rpow_le_rpow (by linarith) hcu (by positivity)
          have hya : y ≤ Real.exp (-c ^ (1 / α)) := by
            rw [hy]
            exact Real.exp_le_exp.2 (by linarith)
          rw [hG2 y hya, mul_zero]
      have e : y * (h y + 2 * η) = y * h y + 2 * η * y := by ring
      linarith
    have hmono : ∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-u ^ (1 / α)) * (p + Polynomial.C η).eval (Real.exp (-u ^ (1 / α))) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          ((if u < c then (1 : ℝ) else 0) + 2 * η * Real.exp (1 * -u ^ (1 / α))) :=
      setIntegral_mono_on hint (hi1.add (hi2.const_mul (2 * η))) measurableSet_Ioi hcmp
    rw [integral_add hi1 (hi2.const_mul (2 * η)), integral_const_mul, hv1, hv2,
      Real.one_rpow, mul_one] at hmono
    have e : 2 * η * Real.Gamma (α + 1) = δ / 2 := by
      rw [hη]
      field_simp
      ring
    linarith

/-- Polynomial minorant of the jump, with the functional at least `1 - δ`. -/
theorem OMA.kf_lower (α : ℝ) (hα : 0 < α) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Q : Polynomial ℝ,
      (∀ y : ℝ, 0 ≤ y → y ≤ 1 → y * Q.eval y ≤ (if Real.exp (-1) ≤ y then (1 : ℝ) else 0)) ∧
      1 - δ ≤ Real.Gamma (α + 1) * ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) := by
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 - δ / 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  have hc1 : c < 1 := by linarith
  have hcα : c ^ (1 / α) < 1 := Real.rpow_lt_one hc0.le hc1 (by positivity)
  obtain ⟨h, hcont, hG1, hG2, hG3⟩ := OMA.kf_cutoff (Real.exp (-1)) (Real.exp (-c ^ (1 / α)))
    (Real.exp_lt_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = δ / (4 * Real.Gamma (α + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hη]
    positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 h hcont.continuousOn η hη0
  refine ⟨p - Polynomial.C η, ?_, ?_⟩
  · intro y hy0 hy1
    have hpy := abs_lt.1 (hp y ⟨hy0, hy1⟩)
    have hQ : (p - Polynomial.C η).eval y ≤ h y := by
      rw [Polynomial.eval_sub, Polynomial.eval_C]
      linarith [hpy.2]
    have hmul : y * (p - Polynomial.C η).eval y ≤ y * h y := mul_le_mul_of_nonneg_left hQ hy0
    split_ifs with hy
    · exact hmul.trans (hG3 y hy0).2
    · rw [hG2 y (not_le.1 hy).le, mul_zero] at hmul
      exact hmul
  · obtain ⟨hint, hval⟩ := OMA.kf_poly_integral α hα (p - Polynomial.C η)
    rw [← hval]
    obtain ⟨hi1, hv1⟩ := OMA.kf_indicator c hc0.le
    obtain ⟨hi2, hv2⟩ := OMA.kf_gamma α hα 1 one_pos
    have hcmp : ∀ u ∈ Set.Ioi (0 : ℝ),
        (if u < c then (1 : ℝ) else 0) - 2 * η * Real.exp (1 * -u ^ (1 / α)) ≤
          Real.exp (-u ^ (1 / α)) * (p - Polynomial.C η).eval (Real.exp (-u ^ (1 / α))) := by
      intro u hu
      have hu0 : (0 : ℝ) < u := hu
      have hpow : 0 ≤ u ^ (1 / α) := Real.rpow_nonneg hu0.le _
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.exp (-u ^ (1 / α)) := ⟨_, rfl⟩
      rw [one_mul, ← hy]
      have hy0 : 0 < y := hy ▸ Real.exp_pos _
      have hy1 : y ≤ 1 := by
        have h6 : Real.exp (-u ^ (1 / α)) ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
        rw [Real.exp_zero] at h6
        rw [hy]
        exact h6
      have hpy := abs_lt.1 (hp y ⟨hy0.le, hy1⟩)
      have hQ : h y - 2 * η ≤ (p - Polynomial.C η).eval y := by
        rw [Polynomial.eval_sub, Polynomial.eval_C]
        linarith [hpy.1]
      have hmul : y * (h y - 2 * η) ≤ y * (p - Polynomial.C η).eval y :=
        mul_le_mul_of_nonneg_left hQ hy0.le
      have hyh : (if u < c then (1 : ℝ) else 0) ≤ y * h y := by
        split_ifs with huc
        · have h5 : u ^ (1 / α) ≤ c ^ (1 / α) :=
            Real.rpow_le_rpow hu0.le huc.le (by positivity)
          have hyb : Real.exp (-c ^ (1 / α)) ≤ y := by
            rw [hy]
            exact Real.exp_le_exp.2 (by linarith)
          rw [hG1 y hyb]
        · exact (hG3 y hy0.le).1
      have e : y * (h y - 2 * η) = y * h y - 2 * η * y := by ring
      linarith
    have hmono : ∫ u in Set.Ioi (0 : ℝ),
          ((if u < c then (1 : ℝ) else 0) - 2 * η * Real.exp (1 * -u ^ (1 / α))) ≤
        ∫ u in Set.Ioi (0 : ℝ),
          Real.exp (-u ^ (1 / α)) * (p - Polynomial.C η).eval (Real.exp (-u ^ (1 / α))) :=
      setIntegral_mono_on (hi1.sub (hi2.const_mul (2 * η))) hint measurableSet_Ioi hcmp
    rw [integral_sub hi1 (hi2.const_mul (2 * η)), integral_const_mul, hv1, hv2,
      Real.one_rpow, mul_one] at hmono
    have e : 2 * η * Real.Gamma (α + 1) = δ / 2 := by
      rw [hη]
      field_simp
      ring
    linarith

/-- `exp (-s * X)` is integrable for `s ≥ 0`. -/
theorem OMA.kf_int_exp {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (s : ℝ) (hs : 0 ≤ s) :
    Integrable (fun x => Real.exp (s * -X x)) P := by
  refine Integrable.of_bound
    (Real.measurable_exp.comp (measurable_const.mul hX.neg)).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (Real.exp_le_exp.2
    (mul_nonpos_of_nonneg_of_nonpos hs (neg_nonpos.2 (hX0 x)))).trans_eq Real.exp_zero

/-- The expectation of `Y * Q(Y)` with `Y = exp (-t * X)` as a combination of Laplace
transforms. -/
theorem OMA.kf_poly_expect {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (Q : Polynomial ℝ) (t : ℝ)
    (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x))) P ∧
    ∫ x, Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x)) ∂P =
      ∑ k ∈ Q.support, Q.coeff k * ∫ x, Real.exp (-(((k : ℝ) + 1) * t) * X x) ∂P := by
  have hfun : (fun x => Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x))) =
      fun x => ∑ k ∈ Q.support, Q.coeff k * Real.exp ((((k : ℝ) + 1) * t) * -X x) := by
    funext x
    rw [OMA.kf_expand]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    ring
  have hint : ∀ k ∈ Q.support, Integrable
      (fun x => Q.coeff k * Real.exp ((((k : ℝ) + 1) * t) * -X x)) P := fun k _ =>
    (OMA.kf_int_exp P X hX hX0 _ (mul_nonneg (by positivity) ht)).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (fun x => Real.exp ((((k : ℝ) + 1) * t) * -X x)) =
      fun x => Real.exp (-(((k : ℝ) + 1) * t) * X x) := by
    funext x
    congr 1
    ring
  rw [integral_const_mul, e]

/-- Karamata's step for polynomials. -/
theorem OMA.kf_poly_limit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (α : ℝ) (q : ℕ) (c : ℝ)
    (h : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * ∫ x, Real.exp (-t * X x) ∂P)
      atTop (𝓝 c))
    (Q : Polynomial ℝ) :
    Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q *
        ∫ x, Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x)) ∂P) atTop
      (𝓝 (c * ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α))) := by
  have hk : ∀ k ∈ Q.support, Tendsto (fun t : ℝ => Q.coeff k * (t ^ α / (Real.log t) ^ q *
      ∫ x, Real.exp (-(((k : ℝ) + 1) * t) * X x) ∂P)) atTop
      (𝓝 (Q.coeff k * (c * ((k : ℝ) + 1) ^ (-α)))) := fun k _ =>
    (OMA.kf_scale (fun t => ∫ x, Real.exp (-t * X x) ∂P) α q c ((k : ℝ) + 1)
      (by positivity) h).const_mul _
  have hsum := tendsto_finsetSum Q.support hk
  have e : ∑ k ∈ Q.support, Q.coeff k * (c * ((k : ℝ) + 1) ^ (-α)) =
      c * ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [(OMA.kf_poly_expect P X hX hX0 Q t ht).2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The distribution function at `1 / t` as the expectation of the jump function of
`Y = exp (-t * X)`. -/
theorem OMA.kf_jump {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (t : ℝ) (ht : 0 < t) :
    Integrable ({x | X x ≤ 1 / t}.indicator (1 : Ω → ℝ)) P ∧
    ∫ x, {x | X x ≤ 1 / t}.indicator (1 : Ω → ℝ) x ∂P = P.real {x | X x ≤ 1 / t} ∧
    (∀ x, {x | X x ≤ 1 / t}.indicator (1 : Ω → ℝ) x =
      if Real.exp (-1) ≤ Real.exp (-t * X x) then (1 : ℝ) else 0) ∧
    ∀ x, 0 ≤ Real.exp (-t * X x) ∧ Real.exp (-t * X x) ≤ 1 := by
  have hS : MeasurableSet {x | X x ≤ 1 / t} := measurableSet_le hX measurable_const
  refine ⟨(integrable_const (1 : ℝ)).indicator hS, integral_indicator_one hS, ?_, ?_⟩
  · intro x
    have hiff : X x ≤ 1 / t ↔ Real.exp (-1) ≤ Real.exp (-t * X x) := by
      rw [Real.exp_le_exp, le_div_iff₀ ht]
      constructor <;> intro h <;> linarith
    by_cases hx : X x ≤ 1 / t
    · rw [Set.indicator_of_mem (show x ∈ {x | X x ≤ 1 / t} from hx), if_pos (hiff.1 hx)]
      rfl
    · rw [Set.indicator_of_notMem (show x ∉ {x | X x ≤ 1 / t} from hx),
        if_neg (mt hiff.2 hx)]
  · intro x
    refine ⟨(Real.exp_pos _).le, (Real.exp_le_exp.2 ?_).trans_eq Real.exp_zero⟩
    have := mul_nonneg ht.le (hX0 x)
    linarith

theorem OMA.kf_bound_lower {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (t : ℝ)
    (ht : 0 < t) (Q : Polynomial ℝ)
    (hQ : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      y * Q.eval y ≤ (if Real.exp (-1) ≤ y then (1 : ℝ) else 0)) :
    ∫ x, Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x)) ∂P ≤ P.real {x | X x ≤ 1 / t} := by
  obtain ⟨hind, hval, key, hy⟩ := OMA.kf_jump P X hX hX0 t ht
  rw [← hval]
  refine integral_mono (OMA.kf_poly_expect P X hX hX0 Q t ht.le).1 hind fun x => ?_
  show Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x)) ≤
    {x | X x ≤ 1 / t}.indicator (1 : Ω → ℝ) x
  rw [key x]
  exact hQ _ (hy x).1 (hy x).2

theorem OMA.kf_bound_upper {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hX : Measurable X) (hX0 : ∀ x, 0 ≤ X x) (t : ℝ)
    (ht : 0 < t) (Q : Polynomial ℝ)
    (hQ : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      (if Real.exp (-1) ≤ y then (1 : ℝ) else 0) ≤ y * Q.eval y) :
    P.real {x | X x ≤ 1 / t} ≤ ∫ x, Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x)) ∂P := by
  obtain ⟨hind, hval, key, hy⟩ := OMA.kf_jump P X hX hX0 t ht
  rw [← hval]
  refine integral_mono hind (OMA.kf_poly_expect P X hX hX0 Q t ht.le).1 fun x => ?_
  show {x | X x ≤ 1 / t}.indicator (1 : Ω → ℝ) x ≤
    Real.exp (-t * X x) * Q.eval (Real.exp (-t * X x))
  rw [key x]
  exact hQ _ (hy x).1 (hy x).2

theorem OMA.solution : OMA.R_arxiv_2611_22414_R1.H3 := by
  intro Ω _ P hP X hX hX0 α hα q K h
  have := hP
  have hΓ : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hK : 0 ≤ K := by
    have h0 : 0 ≤ Real.Gamma (α + 1) * K := by
      refine ge_of_tendsto h ?_
      filter_upwards [eventually_gt_atTop 1] with t ht
      have h1 : 0 < Real.log t := Real.log_pos ht
      have h2 : 0 ≤ ∫ x, Real.exp (-t * X x) ∂P := integral_nonneg fun x => (Real.exp_pos _).le
      have h3 : 0 < t ^ α := Real.rpow_pos_of_pos (by linarith) α
      exact mul_nonneg (div_nonneg h3.le (pow_nonneg h1.le q)) h2
    exact (mul_nonneg_iff_of_pos_left hΓ).1 h0
  have hG : Tendsto (fun t : ℝ => t ^ α / (Real.log t) ^ q * P.real {x | X x ≤ 1 / t})
      atTop (𝓝 K) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 ((K - a) / (2 * (K + 1))) := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by
        rw [hδ]
        exact lt_min one_pos (div_pos (by linarith) (by linarith))
      have hδ1 : δ ≤ 1 := by
        rw [hδ]
        exact min_le_left _ _
      have hδ2 : δ * (2 * (K + 1)) ≤ K - a := by
        have h5 : δ ≤ (K - a) / (2 * (K + 1)) := by
          rw [hδ]
          exact min_le_right _ _
        rwa [le_div_iff₀ (by linarith)] at h5
      obtain ⟨Q, hQ1, hQ2⟩ := OMA.kf_lower α hα δ hδ0 hδ1
      have hlim := OMA.kf_poly_limit P X hX hX0 α q _ h Q
      have hval : a < Real.Gamma (α + 1) * K *
          ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) := by
        have h5 := mul_le_mul_of_nonneg_left hQ2 hK
        nlinarith
      filter_upwards [(tendsto_order.1 hlim).1 a hval, eventually_gt_atTop 1] with t ht ht1
      have hm : 0 < t ^ α / (Real.log t) ^ q :=
        div_pos (Real.rpow_pos_of_pos (by linarith) α) (pow_pos (Real.log_pos ht1) q)
      exact lt_of_lt_of_le ht (mul_le_mul_of_nonneg_left
        (OMA.kf_bound_lower P X hX hX0 t (by linarith) Q hQ1) hm.le)
    · intro a ha
      obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (a - K) / (2 * (K + 1)) := ⟨_, rfl⟩
      have hδ0 : 0 < δ := by
        rw [hδ]
        exact div_pos (by linarith) (by linarith)
      have hδ2 : δ * (2 * (K + 1)) = a - K := by
        rw [hδ]
        exact div_mul_cancel₀ _ (by linarith)
      obtain ⟨Q, hQ1, hQ2⟩ := OMA.kf_upper α hα δ hδ0
      have hlim := OMA.kf_poly_limit P X hX hX0 α q _ h Q
      have hval : Real.Gamma (α + 1) * K *
          ∑ k ∈ Q.support, Q.coeff k * ((k : ℝ) + 1) ^ (-α) < a := by
        have h5 := mul_le_mul_of_nonneg_left hQ2 hK
        nlinarith
      filter_upwards [(tendsto_order.1 hlim).2 a hval, eventually_gt_atTop 1] with t ht ht1
      have hm : 0 < t ^ α / (Real.log t) ^ q :=
        div_pos (Real.rpow_pos_of_pos (by linarith) α) (pow_pos (Real.log_pos ht1) q)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (OMA.kf_bound_upper P X hX hX0 t (by linarith) Q hQ1) hm.le) ht
  have hfin := hG.comp tendsto_inv_nhdsGT_zero
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : (0 : ℝ) < ε := hε
  show ε⁻¹ ^ α / (Real.log ε⁻¹) ^ q * P.real {x | X x ≤ 1 / ε⁻¹} =
    P.real {x | X x ≤ ε} / (ε ^ α * (Real.log (1 / ε)) ^ q)
  rw [one_div, inv_inv, one_div, Real.inv_rpow hε0.le, div_mul_eq_mul_div, inv_mul_eq_div,
    div_div]

