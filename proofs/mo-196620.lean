import OMAStatements.S_mo_196620

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace OMA.P_mo_196620

open OMA.S_mo_196620

/-! ### Elementary real inequalities -/

private lemma abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    have h2 : (1 - t) * Real.exp t ≤ 1 := by
      calc (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t := by
            gcongr
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  · push_neg at ht
    have h1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht.le
    rw [abs_of_neg ht, abs_of_nonpos (sub_nonpos.mpr h1)]
    have h2 : t + 1 ≤ Real.exp t := Real.add_one_le_exp t
    have h3 : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr ht.le)
    nlinarith

private lemma abs_log_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_lo : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hu_pos : 0 < 1 + u := by linarith
  have h_upper : Real.log (1 + u) - u ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hu_pos]
  have h_lower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hinv : Real.log ((1 + u)⁻¹) ≤ (1 + u)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    rw [Real.log_inv] at hinv
    have hlog_ge : 1 - (1 + u)⁻¹ ≤ Real.log (1 + u) := by linarith
    have hfrac : 1 - (1 + u)⁻¹ - u = -(u ^ 2 / (1 + u)) := by
      field_simp [hu_pos.ne']
      ring
    have hdiv : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hu_pos]
      nlinarith [sq_nonneg u]
    linarith
  exact abs_le.mpr ⟨h_lower, by nlinarith [sq_nonneg u]⟩

private lemma rpow_diff_div_bound {δ y a : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hy : 0 ≤ y) (ha0 : 0 < a) (ha1 : a ≠ 1) (ha_close : |a - 1| ≤ δ / 2) :
    |(y ^ a - y) / (a - 1)| ≤ (2 / δ) * (y ^ (1 - δ) + y ^ (1 + δ)) := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · rw [Real.zero_rpow ha0.ne', sub_self, zero_div, abs_zero]
    positivity
  · have hya : y ^ a = y * Real.exp ((a - 1) * Real.log y) := by
      calc y ^ a = Real.exp (Real.log y * a) := Real.rpow_def_of_pos hy_pos a
        _ = Real.exp (Real.log y + (a - 1) * Real.log y) := by congr 1; ring
        _ = Real.exp (Real.log y) * Real.exp ((a - 1) * Real.log y) := Real.exp_add _ _
        _ = y * Real.exp ((a - 1) * Real.log y) := by rw [Real.exp_log hy_pos]
    have hstep1 : |(y ^ a - y) / (a - 1)| ≤ y * |Real.log y| * Real.exp ((δ / 2) * |Real.log y|) := by
      rw [hya, show y * Real.exp ((a - 1) * Real.log y) - y = y * (Real.exp ((a - 1) * Real.log y) - 1) by ring,
        mul_div_assoc, abs_mul, abs_of_pos hy_pos, abs_div]
      have hne : |a - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr ha1)
      have hexp := abs_exp_sub_one_le ((a - 1) * Real.log y)
      rw [abs_mul] at hexp
      calc y * (|Real.exp ((a - 1) * Real.log y) - 1| / |a - 1|)
          ≤ y * ((|a - 1| * |Real.log y| * Real.exp (|a - 1| * |Real.log y|)) / |a - 1|) := by
            gcongr
        _ = y * (|Real.log y| * Real.exp (|a - 1| * |Real.log y|)) := by
            congr 1; field_simp [hne]
        _ ≤ y * (|Real.log y| * Real.exp ((δ / 2) * |Real.log y|)) := by
            gcongr
        _ = y * |Real.log y| * Real.exp ((δ / 2) * |Real.log y|) := by ring
    by_cases hy1 : 1 ≤ y
    · have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy1
      rw [abs_of_nonneg hlog_nn] at hstep1
      have hpow_pos : 0 < y ^ (δ / 2) := Real.rpow_pos_of_pos hy_pos _
      have hlog_le : Real.log y ≤ (2 / δ) * y ^ (δ / 2) := by
        have h1 : Real.log (y ^ (δ / 2)) ≤ y ^ (δ / 2) - 1 := Real.log_le_sub_one_of_pos hpow_pos
        rw [Real.log_rpow hy_pos] at h1
        have h2 : (δ / 2) * Real.log y ≤ y ^ (δ / 2) := by linarith
        calc Real.log y = (2 / δ) * ((δ / 2) * Real.log y) := by field_simp [hδ0.ne']
          _ ≤ (2 / δ) * y ^ (δ / 2) := by gcongr
      have hexp_eq : Real.exp ((δ / 2) * Real.log y) = y ^ (δ / 2) := by
        rw [Real.rpow_def_of_pos hy_pos, mul_comm]
      have hprod : y * y ^ (δ / 2) * y ^ (δ / 2) = y ^ (1 + δ) := by
        calc y * y ^ (δ / 2) * y ^ (δ / 2)
            = y ^ (1 : ℝ) * y ^ (δ / 2) * y ^ (δ / 2) := by rw [Real.rpow_one]
          _ = y ^ (1 + δ / 2) * y ^ (δ / 2) := by rw [← Real.rpow_add hy_pos]
          _ = y ^ (1 + δ / 2 + δ / 2) := by rw [← Real.rpow_add hy_pos]
          _ = y ^ (1 + δ) := by congr 1; ring
      have hnn : 0 ≤ y ^ (1 - δ) := Real.rpow_nonneg hy_pos.le _
      calc |(y ^ a - y) / (a - 1)|
          ≤ y * Real.log y * Real.exp ((δ / 2) * Real.log y) := hstep1
        _ ≤ y * ((2 / δ) * y ^ (δ / 2)) * y ^ (δ / 2) := by rw [hexp_eq]; gcongr
        _ = (2 / δ) * (y * y ^ (δ / 2) * y ^ (δ / 2)) := by ring
        _ = (2 / δ) * y ^ (1 + δ) := by rw [hprod]
        _ ≤ (2 / δ) * (y ^ (1 - δ) + y ^ (1 + δ)) := by gcongr; linarith
    · push_neg at hy1
      have hlog_neg : Real.log y < 0 := Real.log_neg hy_pos hy1
      rw [abs_of_neg hlog_neg] at hstep1
      have hpow_pos : 0 < y ^ (-(δ / 2)) := Real.rpow_pos_of_pos hy_pos _
      have hlog_le : -Real.log y ≤ (2 / δ) * y ^ (-(δ / 2)) := by
        have h1 : Real.log (y ^ (-(δ / 2))) ≤ y ^ (-(δ / 2)) - 1 := Real.log_le_sub_one_of_pos hpow_pos
        rw [Real.log_rpow hy_pos] at h1
        have h2 : (δ / 2) * (-Real.log y) ≤ y ^ (-(δ / 2)) := by linarith
        calc -Real.log y = (2 / δ) * ((δ / 2) * (-Real.log y)) := by field_simp [hδ0.ne']
          _ ≤ (2 / δ) * y ^ (-(δ / 2)) := by gcongr
      have hexp_eq : Real.exp ((δ / 2) * -Real.log y) = y ^ (-(δ / 2)) := by
        rw [Real.rpow_def_of_pos hy_pos]; congr 1; ring
      have hprod : y * y ^ (-(δ / 2)) * y ^ (-(δ / 2)) = y ^ (1 - δ) := by
        calc y * y ^ (-(δ / 2)) * y ^ (-(δ / 2))
            = y ^ (1 : ℝ) * y ^ (-(δ / 2)) * y ^ (-(δ / 2)) := by rw [Real.rpow_one]
          _ = y ^ (1 + -(δ / 2)) * y ^ (-(δ / 2)) := by rw [← Real.rpow_add hy_pos]
          _ = y ^ (1 + -(δ / 2) + -(δ / 2)) := by rw [← Real.rpow_add hy_pos]
          _ = y ^ (1 - δ) := by congr 1; ring
      have hnn : 0 ≤ y ^ (1 + δ) := Real.rpow_nonneg hy_pos.le _
      calc |(y ^ a - y) / (a - 1)|
          ≤ y * (-Real.log y) * Real.exp ((δ / 2) * -Real.log y) := hstep1
        _ ≤ y * ((2 / δ) * y ^ (-(δ / 2))) * y ^ (-(δ / 2)) := by rw [hexp_eq]; gcongr
        _ = (2 / δ) * (y * y ^ (-(δ / 2)) * y ^ (-(δ / 2))) := by ring
        _ = (2 / δ) * y ^ (1 - δ) := by rw [hprod]
        _ ≤ (2 / δ) * (y ^ (1 - δ) + y ^ (1 + δ)) := by gcongr; linarith

private lemma tendsto_rpow_diff_div {y : ℝ} (hy : 0 < y) {yn an : ℕ → ℝ}
    (hyn : Tendsto yn atTop (𝓝 y)) (han : Tendsto an atTop (𝓝 1)) (han_ne : ∀ n, an n ≠ 1) :
    Tendsto (fun n => (yn n ^ an n - yn n) / (an n - 1)) atTop (𝓝 (y * Real.log y)) := by
  have hlog : Tendsto (fun n => Real.log (yn n)) atTop (𝓝 (Real.log y)) :=
    (Real.continuousAt_log hy.ne').tendsto.comp hyn
  have hyl : Tendsto (fun n => yn n * Real.log (yn n)) atTop (𝓝 (y * Real.log y)) :=
    hyn.mul hlog
  have ha_sub : Tendsto (fun n => an n - 1) atTop (𝓝 0) := by
    simpa using han.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hu : Tendsto (fun n => (an n - 1) * Real.log (yn n)) atTop (𝓝 0) := by
    simpa using ha_sub.mul hlog
  have herr_bound : Tendsto (fun n => yn n * (2 * |an n - 1| * (Real.log (yn n)) ^ 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |an n - 1|) atTop (𝓝 0) := by
      simpa using ha_sub.abs
    have hsq : Tendsto (fun n => (Real.log (yn n)) ^ 2) atTop (𝓝 ((Real.log y) ^ 2)) :=
      hlog.pow 2
    simpa using hyn.mul ((tendsto_const_nhds.mul h0).mul hsq)
  have hev_pos : ∀ᶠ n in atTop, 0 < yn n := hyn.eventually (Ioi_mem_nhds hy)
  have hev_u : ∀ᶠ n in atTop, |(an n - 1) * Real.log (yn n)| ≤ 1 := by
    have := hu.eventually (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn.le
  have hdiff_zero : Tendsto (fun n => (yn n ^ an n - yn n) / (an n - 1) - yn n * Real.log (yn n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr_bound
    filter_upwards [hev_pos, hev_u] with n hpos hu1
    rw [Real.norm_eq_abs]
    set u := (an n - 1) * Real.log (yn n)
    have hpow : yn n ^ an n = yn n * Real.exp u := by
      rw [Real.rpow_def_of_pos hpos]
      conv_rhs => rw [← Real.exp_log hpos, ← Real.exp_add]
      congr 1; simp [u]; ring
    have heq : (yn n ^ an n - yn n) / (an n - 1) - yn n * Real.log (yn n) =
        yn n * ((Real.exp u - (1 + u)) / (an n - 1)) := by
      have hne : an n - 1 ≠ 0 := sub_ne_zero.mpr (han_ne n)
      rw [hpow]
      field_simp [hne]
      simp [u]; ring
    rw [heq, abs_mul, abs_of_pos hpos, abs_div]
    have hbd := Real.exp_bound hu1 (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hbd
    have hbd' : |Real.exp u - (1 + u)| ≤ |u| ^ 2 * 2 := by
      have h3 : ((2 : ℕ).succ : ℝ) / ((2 : ℕ).factorial * (2 : ℕ) : ℝ) ≤ 2 := by norm_num
      have hsq : 0 ≤ |u| ^ 2 := sq_nonneg _
      have : |Real.exp u - (1 + u)| ≤ |u| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) := by
        simpa [add_assoc] using hbd
      nlinarith
    have habs_u : |u| ^ 2 = |an n - 1| ^ 2 * (Real.log (yn n)) ^ 2 := by
      simp only [u, abs_mul, mul_pow, sq_abs]
    have hne : |an n - 1| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr (han_ne n))
    calc yn n * (|Real.exp u - (1 + u)| / |an n - 1|)
        ≤ yn n * ((|u| ^ 2 * 2) / |an n - 1|) := by gcongr
      _ = yn n * (2 * |an n - 1| * (Real.log (yn n)) ^ 2) := by
          rw [habs_u]; congr 1; field_simp [hne]
  have hsum := hdiff_zero.add hyl
  simpa using hsum

/-! ### Part 1: EntropyStability -/

private lemma entropyStability_proof : EntropyStability.{u} := by
  intro Ω _ μ f F a hf hF ha hdom hmom
  rcases hdom with ⟨c, hc_tendsto, hc_le⟩
  rcases hmom with ⟨δ, hδ0, hδ1, hint_lo, hint_hi⟩
  -- Step 1: F n → f in measure (via L1 convergence)
  have hL1 : Tendsto (fun n => eLpNorm (F n - f) 1 μ) atTop (𝓝 0) := by
    have hInt_norm : Tendsto (fun n => ∫ x, ‖F n x - f x‖ ∂μ) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n => (c n - 1) + |c n - 1|)
        (fun n => integral_nonneg (fun _ => norm_nonneg _)) ?_ ?_
      · intro n
        have hdom_n : ∀ᵐ x ∂μ, ‖F n x - f x‖ ≤ (c n * f x - F n x) + |c n - 1| * f x := by
          filter_upwards [hc_le n] with x hle
          rw [Real.norm_eq_abs]
          have h1 : |F n x - f x| ≤ |c n * f x - F n x| + |c n * f x - f x| := by
            rw [abs_sub_comm (c n * f x) (F n x)]
            simpa [sub_add_sub_cancel] using abs_add_le (F n x - c n * f x) (c n * f x - f x)
          have h2 : |c n * f x - F n x| = c n * f x - F n x := abs_of_nonneg (sub_nonneg.mpr hle)
          have h3 : |c n * f x - f x| = |c n - 1| * f x := by
            rw [show c n * f x - f x = (c n - 1) * f x by ring, abs_mul, abs_of_nonneg (hf.nonneg x)]
          linarith
        have hint1 : Integrable (fun x => ‖F n x - f x‖) μ := ((hF n).integrable.sub hf.integrable).norm
        have hsub_int : Integrable (fun x => c n * f x - F n x) μ :=
          (hf.integrable.const_mul (c n)).sub (hF n).integrable
        have hint2 : Integrable (fun x => (c n * f x - F n x) + |c n - 1| * f x) μ :=
          hsub_int.add (hf.integrable.const_mul |c n - 1|)
        calc ∫ x, ‖F n x - f x‖ ∂μ
            ≤ ∫ x, ((c n * f x - F n x) + |c n - 1| * f x) ∂μ :=
              integral_mono_ae hint1 hint2 hdom_n
          _ = (c n - 1) + |c n - 1| := by
              rw [integral_add hsub_int (hf.integrable.const_mul _),
                integral_sub (hf.integrable.const_mul _) (hF n).integrable,
                integral_const_mul, integral_const_mul, hf.integral_eq_one, (hF n).integral_eq_one]
              ring
      · have hsub : Tendsto (fun n => c n - 1) atTop (𝓝 0) := by
          simpa using hc_tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))
        simpa using hsub.add hsub.abs
    have h_eq : ∀ n, eLpNorm (F n - f) 1 μ = ENNReal.ofReal (∫ x, ‖F n x - f x‖ ∂μ) := by
      intro n
      rw [eLpNorm_one_eq_lintegral_enorm]
      exact (ofReal_integral_norm_eq_lintegral_enorm ((hF n).integrable.sub hf.integrable)).symm
    simp_rw [h_eq]
    have hcomp : Tendsto (fun n => ENNReal.ofReal (∫ x, ‖F n x - f x‖ ∂μ)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      (ENNReal.continuous_ofReal.tendsto 0).comp hInt_norm
    simpa only [ENNReal.ofReal_zero] using hcomp
  have hTM : TendstoInMeasure μ F atTop f :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (hF n).measurable.aestronglyMeasurable) hf.measurable.aestronglyMeasurable hL1
  -- Step 2: Define difference quotient g n x = (F n x ^ a n - F n x) / (a n - 1)
  let g : ℕ → Ω → ℝ := fun n x => (F n x ^ a n - F n x) / (a n - 1)
  let bound : Ω → ℝ := fun x => (8 / δ) * (f x ^ (1 - δ) + f x ^ (1 + δ))
  have hbound_int : Integrable bound μ :=
    (hint_lo.add hint_hi).const_mul (8 / δ)
  have hg_meas : ∀ n, Measurable (g n) := fun n =>
    (((hF n).measurable.pow_const (a n)).sub (hF n).measurable).div_const (a n - 1)
  have hg_bound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖g n x‖ ≤ bound x := by
    have hc2 : ∀ᶠ n in atTop, c n ≤ 2 := hc_tendsto.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have ha_cl : ∀ᶠ n in atTop, |a n - 1| ≤ δ / 2 := by
      have hsub : Tendsto (fun n => a n - 1) atTop (𝓝 0) := by
        simpa using ha.1.sub (tendsto_const_nhds (x := (1 : ℝ)))
      have := hsub.eventually (Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ0))
      filter_upwards [this] with n hn
      simpa [Real.dist_eq] using hn.le
    filter_upwards [hc2, ha_cl] with n hcn han_cl
    filter_upwards [hc_le n] with x hx_le
    rw [Real.norm_eq_abs]
    have h1 := rpow_diff_div_bound hδ0 hδ1 ((hF n).nonneg x) (ha.2 n).1 (ha.2 n).2 han_cl
    have hF_le : F n x ≤ 2 * f x := le_trans hx_le (mul_le_mul_of_nonneg_right hcn (hf.nonneg x))
    have hlo : F n x ^ (1 - δ) ≤ 4 * f x ^ (1 - δ) := by
      have h2le : (2 : ℝ) ^ (1 - δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc F n x ^ (1 - δ) ≤ (2 * f x) ^ (1 - δ) :=
            Real.rpow_le_rpow ((hF n).nonneg x) hF_le (by linarith)
        _ = 2 ^ (1 - δ) * f x ^ (1 - δ) := Real.mul_rpow (by norm_num) (hf.nonneg x)
        _ ≤ 2 ^ (2 : ℝ) * f x ^ (1 - δ) := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (hf.nonneg x) _)
        _ = 4 * f x ^ (1 - δ) := by norm_num
    have hhi : F n x ^ (1 + δ) ≤ 4 * f x ^ (1 + δ) := by
      have h2le : (2 : ℝ) ^ (1 + δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc F n x ^ (1 + δ) ≤ (2 * f x) ^ (1 + δ) :=
            Real.rpow_le_rpow ((hF n).nonneg x) hF_le (by linarith)
        _ = 2 ^ (1 + δ) * f x ^ (1 + δ) := Real.mul_rpow (by norm_num) (hf.nonneg x)
        _ ≤ 2 ^ (2 : ℝ) * f x ^ (1 + δ) := mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg (hf.nonneg x) _)
        _ = 4 * f x ^ (1 + δ) := by norm_num
    calc |g n x| ≤ (2 / δ) * (F n x ^ (1 - δ) + F n x ^ (1 + δ)) := h1
      _ ≤ (2 / δ) * (4 * f x ^ (1 - δ) + 4 * f x ^ (1 + δ)) := by gcongr
      _ = bound x := by simp only [bound]; ring
  -- Step 3: ∫ g n → ∫ f * log f via subsequence principle + DCT
  have hI_tendsto : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x * Real.log (f x) ∂μ)) := by
    refine Filter.tendsto_of_subseq_tendsto ?_
    intro ns hns
    have hTM_sub : TendstoInMeasure μ (fun k => F (ns k)) atTop f := hTM.comp hns
    obtain ⟨ms, hms_mono, hms_ae⟩ := hTM_sub.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    have hcomp_top : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms_mono.tendsto_atTop
    have hbound_sub : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, ‖g (ns (ms k)) x‖ ≤ bound x :=
      hcomp_top.eventually hg_bound
    rw [Filter.eventually_atTop] at hbound_sub
    obtain ⟨K, hK⟩ := hbound_sub
    rw [← tendsto_add_atTop_iff_nat K]
    refine tendsto_integral_of_dominated_convergence bound
      (fun k => (hg_meas _).aestronglyMeasurable) hbound_int (fun k => hK (k + K) (Nat.le_add_left K k)) ?_
    have hall_le : ∀ᵐ x ∂μ, ∀ n, F n x ≤ c n * f x := ae_all_iff.mpr hc_le
    filter_upwards [hms_ae, hall_le] with x hx_tend hx_le
    rcases (hf.nonneg x).eq_or_lt with hf0 | hf_pos
    · have hzero : ∀ k, g (ns (ms (k + K))) x = 0 := by
        intro k
        have hle0 : F (ns (ms (k + K))) x ≤ 0 := by
          have := hx_le (ns (ms (k + K)))
          rw [← hf0, mul_zero] at this
          exact this
        have hFk0 : F (ns (ms (k + K))) x = 0 := le_antisymm hle0 ((hF _).nonneg x)
        simp only [g, hFk0, Real.zero_rpow (ha.2 _).1.ne', sub_self, zero_div]
      simp only [hzero, ← hf0, zero_mul]
      exact tendsto_const_nhds
    · have hyn : Tendsto (fun k => F (ns (ms (k + K))) x) atTop (𝓝 (f x)) :=
        (tendsto_add_atTop_iff_nat K).mpr hx_tend
      have han : Tendsto (fun k => a (ns (ms (k + K)))) atTop (𝓝 1) :=
        ha.1.comp (hcomp_top.comp (tendsto_add_atTop_nat K))
      exact tendsto_rpow_diff_div hf_pos hyn han (fun k => (ha.2 _).2)
  -- Step 4: Connect renyiEntropy to ∫ g n using ∫ F n ^ a n = 1 + (a n - 1) * ∫ g n
  have hI_eq : ∀ᶠ n in atTop, ∫ x, F n x ^ a n ∂μ = 1 + (a n - 1) * ∫ x, g n x ∂μ := by
    filter_upwards [hg_bound] with n hbn
    have hg_int : Integrable (g n) μ := hbound_int.mono' (hg_meas n).aestronglyMeasurable hbn
    have hpow_int : Integrable (fun x => F n x ^ a n) μ := by
      have heq : (fun x => F n x ^ a n) = fun x => (a n - 1) * g n x + F n x := by
        ext x
        have hne : a n - 1 ≠ 0 := sub_ne_zero.mpr (ha.2 n).2
        simp only [g]
        field_simp [hne]
        ring
      rw [heq]
      exact (hg_int.const_mul (a n - 1)).add (hF n).integrable
    calc ∫ x, F n x ^ a n ∂μ
        = ∫ x, ((a n - 1) * g n x + F n x) ∂μ := by
          congr 1; ext x
          have hne : a n - 1 ≠ 0 := sub_ne_zero.mpr (ha.2 n).2
          simp only [g]; field_simp [hne]; ring
      _ = (a n - 1) * (∫ x, g n x ∂μ) + ∫ x, F n x ∂μ := by
          rw [integral_add (hg_int.const_mul _) (hF n).integrable, integral_const_mul]
      _ = 1 + (a n - 1) * ∫ x, g n x ∂μ := by
          rw [(hF n).integral_eq_one]; ring
  have ha_sub : Tendsto (fun n => a n - 1) atTop (𝓝 0) := by
    simpa using ha.1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hu_tend : Tendsto (fun n => (a n - 1) * ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    simpa using ha_sub.mul hI_tendsto
  have herr : Tendsto (fun n => 2 * |a n - 1| * (∫ x, g n x ∂μ) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => |a n - 1|) atTop (𝓝 0) := by simpa using ha_sub.abs
    simpa using (tendsto_const_nhds.mul h0).mul (hI_tendsto.pow 2)
  have hdiff_zero : Tendsto (fun n => renyiEntropy μ (a n) (F n) - ∫ x, g n x ∂μ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    have hev_u : ∀ᶠ n in atTop, |(a n - 1) * ∫ x, g n x ∂μ| ≤ 1 / 2 := by
      have := hu_tend.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with n hn
      simpa [Real.dist_eq] using hn.le
    filter_upwards [hI_eq, hev_u] with n hEq hu
    rw [Real.norm_eq_abs, renyiEntropy, hEq]
    have hne : a n - 1 ≠ 0 := sub_ne_zero.mpr (ha.2 n).2
    have hrewrite : Real.log (1 + (a n - 1) * ∫ x, g n x ∂μ) / (a n - 1) - ∫ x, g n x ∂μ =
        (Real.log (1 + (a n - 1) * ∫ x, g n x ∂μ) - (a n - 1) * ∫ x, g n x ∂μ) / (a n - 1) := by
      field_simp [hne]
    rw [hrewrite, abs_div]
    have hbd := abs_log_one_add_sub_le hu
    have hane : |a n - 1| ≠ 0 := abs_ne_zero.mpr hne
    calc |Real.log (1 + (a n - 1) * ∫ x, g n x ∂μ) - (a n - 1) * ∫ x, g n x ∂μ| / |a n - 1|
        ≤ (2 * ((a n - 1) * ∫ x, g n x ∂μ) ^ 2) / |a n - 1| := by gcongr
      _ = 2 * |a n - 1| * (∫ x, g n x ∂μ) ^ 2 := by
          rw [mul_pow, ← sq_abs (a n - 1)]; field_simp [hane]
  simpa using hdiff_zero.add hI_tendsto

/-! ### Part 2: FirstArgumentStability -/

private lemma firstArgumentStability_proof : FirstArgumentStability.{u} := by
  intro Ω _ μ f g F a hf hg hfg hF ha hdom hmom
  let ν := referenceMeasure μ g
  have hofReal_meas : Measurable (fun x => ENNReal.ofReal (g x)) := hg.measurable.ennreal_ofReal
  have hofReal_lt : ∀ᵐ x ∂μ, ENNReal.ofReal (g x) < ⊤ := ae_of_all μ (fun x => ENNReal.ofReal_lt_top)
  have htoReal : ∀ x, (ENNReal.ofReal (g x)).toReal = g x := fun x => ENNReal.toReal_ofReal (hg.nonneg x)
  have hfg_mul : ∀ᵐ x ∂μ, g x * (f x / g x) = f x := by
    filter_upwards [hfg] with x hx
    by_cases hgx : g x = 0
    · rw [hgx, zero_mul, hx hgx]
    · exact mul_div_cancel₀ (f x) hgx
  have hdens_f : IsDensity ν (fun x => f x / g x) := by
    refine ⟨hf.measurable.div hg.measurable, fun x => div_nonneg (hf.nonneg x) (hg.nonneg x), ?_, ?_⟩
    · dsimp only [ν, referenceMeasure]
      rw [integrable_withDensity_iff_integrable_smul' hofReal_meas hofReal_lt]
      simp only [htoReal, smul_eq_mul]
      exact hf.integrable.congr (hfg_mul.mono fun _ hx => hx.symm)
    · dsimp only [ν, referenceMeasure]
      rw [integral_withDensity_eq_integral_toReal_smul hofReal_meas hofReal_lt]
      simp only [htoReal, smul_eq_mul]
      rw [integral_congr_ae hfg_mul, hf.integral_eq_one]
  rcases hdom with ⟨c, hc_tendsto, hc_le⟩
  have hFg_zero : ∀ n, ∀ᵐ x ∂μ, g x = 0 → F n x = 0 := by
    intro n
    filter_upwards [hfg, hc_le n] with x hfgx hle hgx
    have hfx : f x = 0 := hfgx hgx
    rw [hfx, mul_zero] at hle
    exact le_antisymm hle ((hF n).nonneg x)
  have hdens_F : ∀ n, IsDensity ν (fun x => F n x / g x) := by
    intro n
    have hmul : ∀ᵐ x ∂μ, g x * (F n x / g x) = F n x := by
      filter_upwards [hFg_zero n] with x hx
      by_cases hgx : g x = 0
      · rw [hgx, zero_mul, hx hgx]
      · exact mul_div_cancel₀ (F n x) hgx
    refine ⟨(hF n).measurable.div hg.measurable, fun x => div_nonneg ((hF n).nonneg x) (hg.nonneg x), ?_, ?_⟩
    · dsimp only [ν, referenceMeasure]
      rw [integrable_withDensity_iff_integrable_smul' hofReal_meas hofReal_lt]
      simp only [htoReal, smul_eq_mul]
      exact (hF n).integrable.congr (hmul.mono fun _ hx => hx.symm)
    · dsimp only [ν, referenceMeasure]
      rw [integral_withDensity_eq_integral_toReal_smul hofReal_meas hofReal_lt]
      simp only [htoReal, smul_eq_mul]
      rw [integral_congr_ae hmul, (hF n).integral_eq_one]
  have hdom_ν : UpperDomination ν (fun x => f x / g x) (fun n x => F n x / g x) := by
    refine ⟨c, hc_tendsto, fun n => ?_⟩
    have hle_μ : ∀ᵐ x ∂μ, F n x / g x ≤ c n * (f x / g x) := by
      filter_upwards [hc_le n] with x hle
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hle (hg.nonneg x)
    exact (withDensity_absolutelyContinuous μ _) hle_μ
  have hmain' := entropyStability_proof Ω ν (fun x => f x / g x)
    (fun n x => F n x / g x) a hdens_f hdens_F ha hdom_ν hmom
  have hdiv_eq : ∀ n, renyiEntropy ν (a n) (fun x => F n x / g x) = renyiDivergence μ (a n) (F n) g := by
    intro n
    unfold renyiEntropy renyiDivergence
    congr 2
    dsimp only [ν, referenceMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul hofReal_meas hofReal_lt]
    simp only [htoReal, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [hFg_zero n] with x hx
    rcases (hg.nonneg x).eq_or_lt with hgx | hgx
    · rw [← hgx, zero_mul, hx hgx.symm, Real.zero_rpow (ha.2 n).1.ne', zero_mul]
    · rw [Real.div_rpow ((hF n).nonneg x) hgx.le, div_eq_mul_inv, ← Real.rpow_neg hgx.le]
      calc g x * (F n x ^ a n * g x ^ (-a n))
          = F n x ^ a n * (g x ^ (1 : ℝ) * g x ^ (-a n)) := by rw [Real.rpow_one]; ring
        _ = F n x ^ a n * g x ^ (1 - a n) := by rw [← Real.rpow_add hgx, sub_eq_add_neg]
  have hlim_eq : (∫ x, (f x / g x) * Real.log (f x / g x) ∂ν) = ∫ x, f x * Real.log (f x / g x) ∂μ := by
    dsimp only [ν, referenceMeasure]
    rw [integral_withDensity_eq_integral_toReal_smul hofReal_meas hofReal_lt]
    simp only [htoReal, smul_eq_mul]
    refine integral_congr_ae ?_
    filter_upwards [hfg_mul] with x hx
    rw [← mul_assoc, hx]
  simpa only [hdiv_eq, hlim_eq] using hmain'

/-! ### Part 3: SecondArgumentCounterexample -/

private lemma secondArgumentCounterexample_proof : SecondArgumentCounterexample := by
  let a : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 2)
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let η : ℕ → ℝ := fun n => Real.exp (-(((n : ℝ) + 2) ^ 3))
  let c : ℕ → ℝ := fun n => (1 - ε n * η n) / (1 - ε n)
  let G : ℕ → ℝ → ℝ := fun n x => if x ≤ ε n then η n else c n
  have hn2_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := fun n => by positivity
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by simp only [ε]; positivity
  have hε_le : ∀ n : ℕ, ε n ≤ 1 / 2 := fun n => by
    simp only [ε]
    rw [div_le_div_iff₀ (hn2_pos n) (by norm_num : (0 : ℝ) < 2)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hε_lt1 : ∀ n : ℕ, ε n < 1 := fun n => lt_of_le_of_lt (hε_le n) (by norm_num)
  have hη_pos : ∀ n : ℕ, 0 < η n := fun n => Real.exp_pos _
  have hη_lt1 : ∀ n : ℕ, η n < 1 := fun n => by
    simp only [η]
    rw [Real.exp_lt_one_iff]
    have h := hn2_pos n
    nlinarith [sq_nonneg ((n : ℝ) + 2)]
  have hc_gt1 : ∀ n : ℕ, 1 < c n := fun n => by
    simp only [c]
    rw [one_lt_div (by linarith [hε_lt1 n])]
    nlinarith [hε_pos n, hη_lt1 n]
  have hη_lt_c : ∀ n : ℕ, η n < c n := fun n => lt_trans (hη_lt1 n) (hc_gt1 n)
  have hG_eq_ind : ∀ n (h : ℝ → ℝ),
      (fun x => h (G n x)) =ᵐ[unitIntervalMeasure]
        (Ioc 0 (ε n)).indicator (fun _ => h (η n)) + (Ioc (ε n) 1).indicator (fun _ => h (c n)) := by
    intro n h
    unfold unitIntervalMeasure
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simp only [Pi.add_apply, G]
    by_cases hle : x ≤ ε n
    · have h1 : x ∈ Ioc 0 (ε n) := ⟨hx.1, hle⟩
      have h2 : x ∉ Ioc (ε n) 1 := fun h => not_lt_of_ge hle h.1
      simp [hle, h1, h2]
    · push_neg at hle
      have h1 : x ∉ Ioc 0 (ε n) := fun h => not_lt_of_ge h.2 hle
      have h2 : x ∈ Ioc (ε n) 1 := ⟨hle, hx.2⟩
      simp [not_le.mpr hle, h1, h2]
  have h_int_ind : ∀ (n : ℕ) (v1 v2 : ℝ),
      (∫ x, ((Ioc 0 (ε n)).indicator (fun _ => v1) x + (Ioc (ε n) 1).indicator (fun _ => v2) x)
        ∂unitIntervalMeasure) = ε n * v1 + (1 - ε n) * v2 := by
    intro n v1 v2
    unfold unitIntervalMeasure
    have hs1 : Ioc 0 (ε n) ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_right (hε_lt1 n).le
    have hs2 : Ioc (ε n) 1 ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left (hε_pos n).le
    have hint1 : Integrable ((Ioc 0 (ε n)).indicator (fun _ => v1)) (volume.restrict (Ioc 0 1)) := by
      refine (integrable_const v1).indicator measurableSet_Ioc
    have hint2 : Integrable ((Ioc (ε n) 1).indicator (fun _ => v2)) (volume.restrict (Ioc 0 1)) := by
      refine (integrable_const v2).indicator measurableSet_Ioc
    rw [integral_add hint1 hint2,
      integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset hs1, Measure.restrict_restrict_of_subset hs2,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      Measure.real, Measure.real, Real.volume_Ioc, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith [hε_pos n]),
      ENNReal.toReal_ofReal (by linarith [hε_lt1 n]), sub_zero]
  have h_inv_tend : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  haveI : IsFiniteMeasure unitIntervalMeasure := by
    unfold unitIntervalMeasure; infer_instance
  refine ⟨a, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ApproachesOne a
    refine ⟨by simpa [a] using tendsto_const_nhds.add h_inv_tend, fun n => ?_⟩
    have h := hε_pos n
    exact ⟨by simp only [a]; linarith, by simp only [a]; linarith⟩
  · -- ∀ n, 1 < a n
    intro n; simp only [a]; linarith [hε_pos n]
  · -- ∀ n, IsDensity unitIntervalMeasure (G n)
    intro n
    have hmeas : Measurable (G n) :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    have hnn : ∀ x, 0 ≤ G n x := fun x => by
      simp only [G]; split_ifs <;> linarith [hη_pos n, hc_gt1 n]
    have hbdd : ∀ x, ‖G n x‖ ≤ c n := fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      simp only [G]; split_ifs
      · exact (hη_lt_c n).le
      · exact le_rfl
    have hint : Integrable (G n) unitIntervalMeasure :=
      (integrable_const (c n)).mono' hmeas.aestronglyMeasurable (ae_of_all _ hbdd)
    have h_eq1 : (∫ x, G n x ∂unitIntervalMeasure) = 1 := by
      have hcongr := integral_congr_ae (hG_eq_ind n id)
      dsimp only [id_eq, Pi.add_apply] at hcongr
      rw [hcongr, h_int_ind n (η n) (c n)]
      have hne : 1 - ε n ≠ 0 := by linarith [hε_lt1 n]
      simp only [c]
      field_simp [hne]; ring
    exact ⟨hmeas, hnn, hint, h_eq1⟩
  · -- ∀ n x, 0 < G n x
    intro n x; simp only [G]; split_ifs
    · exact hη_pos n
    · linarith [hc_gt1 n]
  · -- UpperDomination unitIntervalMeasure (fun _ => 1) G
    refine ⟨c, ?_, fun n => ae_of_all _ (fun x => ?_)⟩
    · -- c n → 1
      have hεη : Tendsto (fun n => ε n * η n) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => mul_nonneg (hε_pos n).le (hη_pos n).le)
          (fun n => by nlinarith [hε_pos n, hη_lt1 n]) h_inv_tend
      have hnum : Tendsto (fun n => 1 - ε n * η n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hεη
      have hden : Tendsto (fun n => 1 - ε n) atTop (𝓝 1) := by
        simpa [ε] using tendsto_const_nhds.sub h_inv_tend
      have hdiv : Tendsto (fun n => (1 - ε n * η n) / (1 - ε n)) atTop (𝓝 (1 / 1)) :=
        hnum.div hden one_ne_zero
      simpa only [c, div_one] using hdiv
    · rw [mul_one]
      simp only [G]; split_ifs
      · exact (hη_lt_c n).le
      · exact le_rfl
  · -- ∀ n, Integrable (fun x => G n x ^ (1 - a n)) unitIntervalMeasure
    intro n
    have hmeas : Measurable (fun x => G n x ^ (1 - a n)) :=
      (Measurable.ite measurableSet_Iic measurable_const measurable_const).pow_const (1 - a n)
    let M := max (η n ^ (1 - a n)) (c n ^ (1 - a n))
    refine (integrable_const M).mono' hmeas.aestronglyMeasurable (ae_of_all _ (fun x => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by simp only [G]; split_ifs <;> linarith [hη_pos n, hc_gt1 n]) _)]
    simp only [G, M]; split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · -- Tendsto (renyiDivergence ...) atTop atTop
    have hlow : ∀ n : ℕ, ((n : ℝ) + 2) ^ 2 ≤ renyiDivergence unitIntervalMeasure (a n) (fun _ => 1) (G n) := by
      intro n
      unfold renyiDivergence
      have h1pow : ∀ x, (1 : ℝ) ^ a n * G n x ^ (1 - a n) = G n x ^ (1 - a n) := fun x => by
        rw [Real.one_rpow, one_mul]
      simp_rw [h1pow]
      have hcongr := integral_congr_ae (hG_eq_ind n (fun y => y ^ (1 - a n)))
      dsimp only [Pi.add_apply] at hcongr
      rw [hcongr, h_int_ind n (η n ^ (1 - a n)) (c n ^ (1 - a n))]
      have h1a : 1 - a n = -(1 / ((n : ℝ) + 2)) := by simp only [a]; ring
      have hη_pow : η n ^ (1 - a n) = Real.exp (((n : ℝ) + 2) ^ 2) := by
        simp only [η, h1a]
        rw [← Real.exp_mul]
        congr 1
        have hne : ((n : ℝ) + 2) ≠ 0 := (hn2_pos n).ne'
        field_simp [hne]
      have hterm2_nn : 0 ≤ (1 - ε n) * c n ^ (1 - a n) :=
        mul_nonneg (by linarith [hε_lt1 n]) (Real.rpow_nonneg (by linarith [hc_gt1 n]) _)
      have hprod_pos : 0 < ε n * Real.exp (((n : ℝ) + 2) ^ 2) :=
        mul_pos (hε_pos n) (Real.exp_pos _)
      have hlog_ge : Real.log (ε n * Real.exp (((n : ℝ) + 2) ^ 2)) ≤
          Real.log (ε n * η n ^ (1 - a n) + (1 - ε n) * c n ^ (1 - a n)) := by
        rw [hη_pow]
        exact Real.log_le_log hprod_pos (by linarith)
      have hlog_simp : Real.log (ε n * Real.exp (((n : ℝ) + 2) ^ 2)) =
          ((n : ℝ) + 2) ^ 2 - Real.log ((n : ℝ) + 2) := by
        rw [Real.log_mul (hε_pos n).ne' (Real.exp_pos _).ne', Real.log_exp]
        simp only [ε, one_div, Real.log_inv]; ring
      have hlog_le : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
        linarith [Real.log_le_sub_one_of_pos (hn2_pos n)]
      have hsub_pos : a n - 1 = 1 / ((n : ℝ) + 2) := by simp only [a]; ring
      rw [hsub_pos, one_div, div_inv_eq_mul]
      have hm : (n : ℝ) + 2 ≥ 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog_ge2 : (n : ℝ) + 2 ≤ Real.log (ε n * η n ^ (1 - a n) + (1 - ε n) * c n ^ (1 - a n)) := by
        nlinarith [hlog_ge, hlog_simp, hlog_le]
      nlinarith [hn2_pos n]
    refine tendsto_atTop_mono (fun n : ℕ => le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n] : (n : ℝ) ≤ ((n : ℝ) + 2) ^ 2) (hlow n))
      tendsto_natCast_atTop_atTop

end OMA.P_mo_196620

universe u

theorem OMA.solution : type_of% @OMA.S_mo_196620.main :=
  ⟨OMA.P_mo_196620.entropyStability_proof,
   OMA.P_mo_196620.firstArgumentStability_proof,
   OMA.P_mo_196620.secondArgumentCounterexample_proof⟩
