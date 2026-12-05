import OMAStatements.S_mo_377012

open Complex Real Filter Topology Set Finset
open scoped Interval

namespace MO377012Proof

open OMA.S_mo_377012

/-! ### Part 1: Existence, uniqueness, and exhaustiveness of Lambert W branches -/

private lemma hasDerivAt_mul_exp (u : ℝ) :
    HasDerivAt (fun t : ℝ => t * Real.exp t) ((1 + u) * Real.exp u) u := by
  have h := (hasDerivAt_id u).mul (Real.hasDerivAt_exp u)
  exact h.congr_deriv (by simp [id]; ring)

private lemma strictMonoOn_mul_exp :
    StrictMonoOn (fun t : ℝ => t * Real.exp t) (Icc (-1 : ℝ) 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 0)
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hasDerivAt_mul_exp t).deriv]
    exact mul_pos (by linarith [ht.1]) (Real.exp_pos t)

private lemma strictAntiOn_mul_exp :
    StrictAntiOn (fun t : ℝ => t * Real.exp t) (Iic (-1 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iic (-1 : ℝ))
  · exact (continuous_id.mul Real.continuous_exp).continuousOn
  · intro t ht
    rw [interior_Iic, Set.mem_Iio] at ht
    rw [(hasDerivAt_mul_exp t).deriv]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos t)

private lemma tendsto_mul_exp_atBot :
    Tendsto (fun t : ℝ => t * Real.exp t) atBot (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => -(y * Real.exp (-y))) atTop (𝓝 (-0)) := by
    refine Tendsto.neg ?_
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  rw [neg_zero] at h
  have h2 := h.comp tendsto_neg_atBot_atTop
  refine h2.congr (fun t => ?_)
  simp

private lemma exists_unique_real_zero {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    ∃! u : ℝ, u ∈ Ioo (-1 : ℝ) 0 ∧ u * Real.exp u = x := by
  have hcont : ContinuousOn (fun t : ℝ => t * Real.exp t) (Icc (-1 : ℝ) 0) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hiv := intermediate_value_Ioo (by norm_num : (-1 : ℝ) ≤ 0) hcont
  have hx_mem : x ∈ Ioo ((-1 : ℝ) * Real.exp (-1)) ((0 : ℝ) * Real.exp 0) := by
    simpa [neg_one_mul, zero_mul] using hx
  obtain ⟨u, hu, hu_eq⟩ := hiv hx_mem
  refine ⟨u, ⟨hu, hu_eq⟩, ?_⟩
  rintro u' ⟨hu', hu'_eq⟩
  exact strictMonoOn_mul_exp.injOn (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self hu)
    (hu'_eq.trans hu_eq.symm)

private lemma exists_unique_real_neg_one {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    ∃! u : ℝ, u < (-1 : ℝ) ∧ u * Real.exp u = x := by
  have ht := tendsto_mul_exp_atBot
  have hlt : ∀ᶠ t : ℝ in atBot, x < t * Real.exp t := (tendsto_order.1 ht).1 x hx.2
  rw [Filter.eventually_atBot] at hlt
  obtain ⟨M₀, hM₀⟩ := hlt
  set M : ℝ := min M₀ (-2)
  have hM1 : M < (-1 : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hM2 : x < M * Real.exp M := hM₀ M (min_le_left _ _)
  have hcont : ContinuousOn (fun t : ℝ => t * Real.exp t) (Icc M (-1 : ℝ)) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hiv := intermediate_value_Ioo' hM1.le hcont
  have hx_mem : x ∈ Ioo ((-1 : ℝ) * Real.exp (-1)) (M * Real.exp M) := by
    refine ⟨?_, hM2⟩
    simpa using hx.1
  obtain ⟨u, hu, hu_eq⟩ := hiv hx_mem
  refine ⟨u, ⟨hu.2, hu_eq⟩, ?_⟩
  rintro u' ⟨hu', hu'_eq⟩
  exact strictAntiOn_mul_exp.injOn hu'.le hu.2.le (hu'_eq.trans hu_eq.symm)

private lemma w_mul_exp_eq_iff (u v x : ℝ) :
    ((u : ℂ) + (v : ℂ) * I) * Complex.exp ((u : ℂ) + (v : ℂ) * I) = (x : ℂ) ↔
      Real.exp u * (u * Real.cos v - v * Real.sin v) = x ∧
      Real.exp u * (u * Real.sin v + v * Real.cos v) = 0 := by
  have hexp : Complex.exp ((u : ℂ) + (v : ℂ) * I) =
      (Real.exp u * Real.cos v : ℝ) + (Real.exp u * Real.sin v : ℝ) * I := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hexp, Complex.ext_iff]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one,
    add_zero, zero_add]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨hre, him⟩
    refine ⟨by linarith, by linarith⟩

private noncomputable def L (v : ℝ) : ℝ :=
  Real.log v - Real.log (Real.sin v) - v * (Real.cos v / Real.sin v)

private lemma exp_L_eq {v : ℝ} (hv : 0 < v) (hsin : 0 < Real.sin v) :
    Real.exp (L v) = (v / Real.sin v) * Real.exp (-v * (Real.cos v / Real.sin v)) := by
  unfold L
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hv, Real.exp_log hsin, neg_mul, Real.exp_neg,
    div_eq_mul_inv]

private lemma hasDerivAt_L {v : ℝ} (hv : 0 < v) (hsin : 0 < Real.sin v) :
    HasDerivAt L (((v - Real.sin v * Real.cos v) ^ 2 + (Real.sin v) ^ 4) / (v * (Real.sin v) ^ 2)) v := by
  have h1 : HasDerivAt Real.log (1 / v) v := by
    simpa [one_div] using Real.hasDerivAt_log hv.ne'
  have h2 : HasDerivAt (fun t => Real.log (Real.sin t)) (Real.cos v / Real.sin v) v := by
    have hs := (Real.hasDerivAt_sin v).log hsin.ne'
    simpa [div_eq_mul_inv] using hs
  have hcot : HasDerivAt (fun t => Real.cos t / Real.sin t) (-(1 / (Real.sin v) ^ 2)) v := by
    have hd := (Real.hasDerivAt_cos v).div (Real.hasDerivAt_sin v) hsin.ne'
    refine hd.congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq v
    field_simp [hsin.ne']
    linarith
  have h3 : HasDerivAt (fun t => t * (Real.cos t / Real.sin t))
      (1 * (Real.cos v / Real.sin v) + v * (-(1 / (Real.sin v) ^ 2))) v :=
    (hasDerivAt_id v).mul hcot
  have htot := (h1.sub h2).sub h3
  refine htot.congr_deriv ?_
  have hsc := Real.sin_sq_add_cos_sq v
  field_simp [hv.ne', hsin.ne']
  calc Real.sin v * (Real.sin v - v * Real.cos v) - v * (Real.cos v * Real.sin v + -v)
      = v ^ 2 - 2 * v * Real.cos v * Real.sin v +
          Real.sin v ^ 2 * (Real.sin v ^ 2 + Real.cos v ^ 2) := by rw [hsc]; ring
    _ = (v - Real.cos v * Real.sin v) ^ 2 + Real.sin v ^ 4 := by ring

private lemma continuousOn_L {a b : ℝ} (ha : 0 < a) (hsin : ∀ v ∈ Icc a b, 0 < Real.sin v) :
    ContinuousOn L (Icc a b) := by
  intro v hv
  have hvpos : 0 < v := lt_of_lt_of_le ha hv.1
  have hs : 0 < Real.sin v := hsin v hv
  exact (hasDerivAt_L hvpos hs).continuousAt.continuousWithinAt

private lemma strictMonoOn_L {a b : ℝ} (ha : 0 ≤ a) (hsin : ∀ v ∈ Ioo a b, 0 < Real.sin v) :
    StrictMonoOn L (Ioo a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo a b)
  · intro v hv
    have hvpos : 0 < v := lt_of_le_of_lt ha hv.1
    exact (hasDerivAt_L hvpos (hsin v hv)).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ioo] at hv
    have hvpos : 0 < v := lt_of_le_of_lt ha hv.1
    have hs := hsin v hv
    rw [(hasDerivAt_L hvpos hs).deriv]
    refine div_pos ?_ (mul_pos hvpos (pow_pos hs 2))
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hs 4)

private lemma sin_pos_on_band {k : ℕ} {v : ℝ}
    (hv : v ∈ Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi)) :
    0 < Real.sin v := by
  have hsub : v - 2 * (k : ℝ) * Real.pi ∈ Ioo 0 Real.pi := by
    constructor <;> linarith [hv.1, hv.2]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hsub.1 hsub.2
  have hper : Real.sin v = Real.sin (v - 2 * (k : ℝ) * Real.pi) := by
    have hv_eq : v = (v - 2 * (k : ℝ) * Real.pi) + (k : ℕ) * (2 * Real.pi) := by ring
    conv_lhs => rw [hv_eq]
    rw [Real.sin_add_nat_mul_two_pi]
  rw [hper]
  exact hsin

private lemma no_root_first_band {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {u v : ℝ} (hv : v ∈ Ioo 0 Real.pi)
    (hsol : ((u : ℂ) + (v : ℂ) * I) * Complex.exp ((u : ℂ) + (v : ℂ) * I) = (x : ℂ)) :
    False := by
  rw [w_mul_exp_eq_iff] at hsol
  have hsin : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv.1 hv.2
  have him : u * Real.sin v + v * Real.cos v = 0 := by
    rcases mul_eq_zero.mp hsol.2 with h | h
    · exact absurd h (Real.exp_pos u).ne'
    · exact h
  have hu : u = -v * (Real.cos v / Real.sin v) := by
    field_simp [hsin.ne']
    linarith
  have hre : Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v) = x := by
    rw [← hsol.1, hu]
    congr 1
    have hsc := Real.sin_sq_add_cos_sq v
    have hcalc : (-v * (Real.cos v / Real.sin v)) * Real.cos v - v * Real.sin v =
        -v / Real.sin v := by
      calc (-v * (Real.cos v / Real.sin v)) * Real.cos v - v * Real.sin v
          = (-v * (Real.sin v ^ 2 + Real.cos v ^ 2)) / Real.sin v := by
            field_simp [hsin.ne']; ring
        _ = -v / Real.sin v := by rw [hsc, mul_one]
    exact hcalc.symm
  have hexpL : Real.exp (L v) = -x := by
    rw [exp_L_eq hv.1 hsin, ← hre]
    ring
  have hsin_lt : Real.sin v < v := Real.sin_lt hv.1
  have hlog_pos : 0 < Real.log (v / Real.sin v) :=
    Real.log_pos (one_lt_div hsin |>.mpr hsin_lt)
  -- Show `sin v - v * cos v > 0` on `(0, π)` via derivative `v * sin v > 0`
  have hderiv : ∀ t ∈ Ico (0 : ℝ) v,
      HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have hc := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have hs := (Real.hasDerivAt_sin t).sub hc
    exact hs.congr_deriv (by simp [id])
  have hmono : StrictMonoOn (fun s => Real.sin s - s * Real.cos s) (Icc 0 v) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 v)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Ioo_subset_Ico_self ht)).deriv]
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hv.2))
  have h0v : (0 : ℝ) < Real.sin v - v * Real.cos v := by
    have := hmono (left_mem_Icc.mpr hv.1.le) (right_mem_Icc.mpr hv.1.le) hv.1
    simpa using this
  have hcot_lt : v * (Real.cos v / Real.sin v) < 1 := by
    rw [mul_div_assoc', div_lt_one hsin]
    linarith
  have hL_gt : -1 < L v := by
    have hL_eq : L v = Real.log (v / Real.sin v) - v * (Real.cos v / Real.sin v) := by
      unfold L
      rw [Real.log_div hv.1.ne' hsin.ne']
    linarith
  have hexp_gt : Real.exp (-1) < -x := by
    rw [← hexpL]
    exact Real.exp_lt_exp.mpr hL_gt
  linarith [hx.1]

private lemma exists_unique_pos_band {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x < 0) :
    ∃! v : ℝ, v ∈ Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi) ∧
      Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v) = x := by
  set a : ℝ := 2 * (k : ℝ) * Real.pi
  set b : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith [Real.pi_pos]
  have hsin_band : ∀ v ∈ Ioo a b, 0 < Real.sin v := fun v hv => sin_pos_on_band hv
  -- Lower witness near a: v₁ = a + δ with sin δ = sin v₁ small
  have h2pi : 6 < a := by
    dsimp [a]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_gt_three]
  set target : ℝ := Real.log (-x)
  -- Pick δ₁ ∈ (0, π / 4) so small that L(a + δ₁) < target
  have hex_low : ∃ v₁ ∈ Ioo a b, L v₁ < target := by
    have htop : Tendsto (fun δ : ℝ => (1 / 2) / δ) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
    have hδ_lt := (htop.eventually (eventually_gt_atTop (|target| + Real.log b + 2))).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4))
    obtain ⟨δ, hδ_big, hδ_pos, hδ_pi⟩ := hδ_lt.exists
    have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_pos]
    refine ⟨a + δ, ⟨by linarith, by dsimp [a, b]; linarith [Real.pi_pos]⟩, ?_⟩
    have hsin_v1 : Real.sin (a + δ) = Real.sin δ := by
      rw [show a + δ = δ + (k : ℕ) * (2 * Real.pi) by dsimp [a]; ring, Real.sin_add_nat_mul_two_pi]
    have hcos_v1 : Real.cos (a + δ) = Real.cos δ := by
      rw [show a + δ = δ + (k : ℕ) * (2 * Real.pi) by dsimp [a]; ring, Real.cos_add_nat_mul_two_pi]
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    have hsin_le : Real.sin δ ≤ δ := (Real.sin_lt hδ_pos).le
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
      have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← h1]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have hlog_sin : -Real.log (Real.sin δ) ≤ 1 / Real.sin δ := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsin_pos)
      rw [Real.log_inv] at h
      linarith [inv_eq_one_div (Real.sin δ)]
    have hlog_v1 : Real.log (a + δ) ≤ Real.log b := by
      apply Real.log_le_log (by linarith)
      dsimp [a, b]; linarith [Real.pi_pos]
    have hv1_ge : 6 < a + δ := by linarith
    have hnum : (a + δ) * Real.cos δ - 1 ≥ 1 / 2 := by nlinarith
    have hquot : 1 / (2 * δ) ≤ ((a + δ) * Real.cos δ - 1) / Real.sin δ := by
      rw [div_le_div_iff₀ (by positivity) hsin_pos]
      nlinarith
    have hL_bound : L (a + δ) ≤ Real.log b - 1 / (2 * δ) := by
      unfold L
      rw [hsin_v1, hcos_v1]
      have hsub2 : (a + δ) * (Real.cos δ / Real.sin δ) - 1 / Real.sin δ =
          ((a + δ) * Real.cos δ - 1) / Real.sin δ := by ring
      linarith [hlog_sin, hlog_v1, hquot, hsub2]
    have h12 : (1 / 2 : ℝ) / δ = 1 / (2 * δ) := by ring
    linarith [le_abs_self (-target), neg_abs_le target, hL_bound, h12]
  -- Upper witness near b: v₂ = b - δ with sin δ = sin v₂ small
  have hex_high : ∃ v₂ ∈ Ioo a b, target < L v₂ := by
    have htop : Tendsto (fun δ : ℝ => 3 / δ) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero
    have hδ_lt := (htop.eventually (eventually_gt_atTop (|target| + |Real.log a| + 2))).and
      (Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < Real.pi / 4))
    obtain ⟨δ, hδ_big, hδ_pos, hδ_pi⟩ := hδ_lt.exists
    have hδ_lt_pi : δ < Real.pi := by linarith [Real.pi_pos]
    refine ⟨b - δ, ⟨by dsimp [a, b]; linarith [Real.pi_pos], by linarith⟩, ?_⟩
    have hsin_v2 : Real.sin (b - δ) = Real.sin δ := by
      have : b - δ = (Real.pi - δ) + (k : ℕ) * (2 * Real.pi) := by dsimp [b]; ring
      rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
    have hcos_v2 : Real.cos (b - δ) = -Real.cos δ := by
      have : b - δ = (Real.pi - δ) + (k : ℕ) * (2 * Real.pi) := by dsimp [b]; ring
      rw [this, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
    have hsin_le : Real.sin δ ≤ δ := (Real.sin_lt hδ_pos).le
    have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos δ := by
      have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
      rw [← h1]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hδ_pos.le, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        (by linarith [Real.pi_pos])
    have hv2_ge : 6 < b - δ := by dsimp [b]; nlinarith [Real.pi_gt_three]
    have hlog_v2 : Real.log a ≤ Real.log (b - δ) := by
      apply Real.log_le_log ha_pos
      dsimp [a, b]; linarith [Real.pi_pos]
    -- Simpler: sin δ ≤ 1, so -log(sin δ) ≥ 0
    have hsin_le_one : Real.sin δ ≤ 1 := Real.sin_le_one δ
    have hneg_log_nonneg : 0 ≤ -Real.log (Real.sin δ) := by
      linarith [Real.log_nonpos hsin_pos.le hsin_le_one]
    have hquot : 3 / δ ≤ (b - δ) * Real.cos δ / Real.sin δ := by
      rw [div_le_div_iff₀ hδ_pos hsin_pos]
      have hprod : 3 ≤ (b - δ) * Real.cos δ := by nlinarith
      nlinarith [hprod, hsin_le, hδ_pos]
    have hL_bound : Real.log a + 3 / δ ≤ L (b - δ) := by
      unfold L
      rw [hsin_v2, hcos_v2]
      have heq : -((b - δ) * (-Real.cos δ / Real.sin δ)) = (b - δ) * Real.cos δ / Real.sin δ := by
        ring
      linarith [hneg_log_nonneg, hlog_v2, hquot, heq]
    linarith [le_abs_self target, neg_abs_le (Real.log a), hL_bound]
  -- Wait: use intermediate_value_Ioo on [v₁, v₂] if v₁ ≤ v₂, or deduce v₁ < v₂ from StrictMonoOn
  obtain ⟨v₁, hv₁_mem, hv₁_lt⟩ := hex_low
  obtain ⟨v₂, hv₂_mem, hv₂_gt⟩ := hex_high
  have hmono := strictMonoOn_L ha_pos.le hsin_band
  have hv12 : v₁ < v₂ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hmono hv₂_mem hv₁_mem hlt
      linarith
  have hcont : ContinuousOn L (Icc v₁ v₂) := by
    apply continuousOn_L (lt_trans ha_pos hv₁_mem.1)
    intro v hv
    exact hsin_band v ⟨lt_of_lt_of_le hv₁_mem.1 hv.1, lt_of_le_of_lt hv.2 hv₂_mem.2⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := intermediate_value_Ioo hv12.le hcont ⟨hv₁_lt, hv₂_gt⟩
  have hv_band : v ∈ Ioo a b :=
    ⟨lt_trans hv₁_mem.1 hv_mem.1, lt_trans hv_mem.2 hv₂_mem.2⟩
  have hv_sol : Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v) = x := by
    have h1 := exp_L_eq (lt_trans ha_pos hv_band.1) (hsin_band v hv_band)
    rw [hv_eq, Real.exp_log (neg_pos.mpr hx)] at h1
    calc Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v)
        = -(v / Real.sin v * Real.exp (-v * (Real.cos v / Real.sin v))) := by ring
      _ = -(-x) := by rw [← h1]
      _ = x := neg_neg x
  refine ⟨v, ⟨hv_band, hv_sol⟩, ?_⟩
  rintro v' ⟨hv'_band, hv'_sol⟩
  have hv'_L : L v' = target := by
    apply Real.exp_injective
    rw [exp_L_eq (lt_trans ha_pos hv'_band.1) (hsin_band v' hv'_band),
      Real.exp_log (neg_pos.mpr hx)]
    calc v' / Real.sin v' * Real.exp (-v' * (Real.cos v' / Real.sin v'))
        = -(Real.exp (-v' * (Real.cos v' / Real.sin v')) * (-v' / Real.sin v')) := by ring
      _ = -x := by rw [hv'_sol]
  exact hmono.injOn hv'_band hv_band (hv'_L.trans hv_eq.symm)

private lemma isLambertWBranch_conj {k : ℤ} {x : ℝ} {w : ℂ} (hk : k ≠ 0) (hk1 : k ≠ -1) :
    IsLambertWBranch k x w ↔ IsLambertWBranch (-k - 1) x (star w) := by
  have hmul : (star w * Complex.exp (star w) = (x : ℂ)) ↔ (w * Complex.exp w = (x : ℂ)) := by
    have h1 : star w * Complex.exp (star w) = star (w * Complex.exp w) := by
      simp only [Complex.star_def, map_mul, Complex.exp_conj]
    rw [h1]
    constructor
    · intro h
      have h2 := congrArg star h
      simpa [Complex.star_def, Complex.conj_ofReal] using h2
    · intro h
      rw [h]
      simp [Complex.conj_ofReal]
  unfold IsLambertWBranch
  rw [hmul]
  have h0' : -k - 1 ≠ 0 := by omega
  have h1' : -k - 1 ≠ -1 := by omega
  have him_star : (star w).im = -w.im := rfl
  simp only [hk, hk1, h0', h1', ↓reduceIte, him_star]
  by_cases hpos : 0 < k
  · have hneg : ¬ (0 < -k - 1) := by omega
    simp only [hpos, hneg, ↓reduceIte, Set.mem_Ioo]
    push_cast
    have hpi1 : (2 * (-(k : ℝ) - 1) + 1) * Real.pi = -((2 * (k : ℝ) + 1) * Real.pi) := by ring
    have hpi2 : (2 * (-(k : ℝ) - 1) + 2) * Real.pi = -(2 * (k : ℝ) * Real.pi) := by ring
    rw [hpi1, hpi2]
    constructor <;> rintro ⟨h1, h2a, h2b⟩ <;> refine ⟨h1, ⟨by linarith, by linarith⟩⟩
  · have hpos' : 0 < -k - 1 := by omega
    simp only [hpos, hpos', ↓reduceIte, Set.mem_Ioo]
    push_cast
    have hpi1 : 2 * (-(k : ℝ) - 1) * Real.pi = -((2 * (k : ℝ) + 2) * Real.pi) := by ring
    have hpi2 : (2 * (-(k : ℝ) - 1) + 1) * Real.pi = -((2 * (k : ℝ) + 1) * Real.pi) := by ring
    rw [hpi1, hpi2]
    constructor <;> rintro ⟨h1, h2a, h2b⟩ <;> refine ⟨h1, ⟨by linarith, by linarith⟩⟩

private lemma exists_unique_lambertW (k : ℤ) {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    ∃! w : ℂ, IsLambertWBranch k x w := by
  by_cases h0 : k = 0
  · subst h0
    obtain ⟨u, hu, hu_uniq⟩ := exists_unique_real_zero hx
    refine ⟨(u : ℂ), ?_, ?_⟩
    · refine ⟨?_, by simp [hu.1]⟩
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, hu.2]
    · rintro w ⟨hw_eq, him, hre⟩
      have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
      rw [hw] at hw_eq ⊢
      rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_inj] at hw_eq
      rw [hu_uniq w.re ⟨hre, hw_eq⟩]
  · by_cases h1 : k = -1
    · subst h1
      obtain ⟨u, hu, hu_uniq⟩ := exists_unique_real_neg_one hx
      refine ⟨(u : ℂ), ?_, ?_⟩
      · refine ⟨?_, by simp [hu.1]⟩
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, hu.2]
      · rintro w ⟨hw_eq, him, hre⟩
        have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using him)
        rw [hw] at hw_eq ⊢
        rw [← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_inj] at hw_eq
        rw [hu_uniq w.re ⟨hre, hw_eq⟩]
    · have hpos_case : ∀ n : ℕ, 1 ≤ n → ∃! w : ℂ, IsLambertWBranch (n : ℤ) x w := by
        intro n hn
        obtain ⟨v, hv, hv_uniq⟩ := exists_unique_pos_band hn hx.2
        have hsin : 0 < Real.sin v := sin_pos_on_band hv.1
        set u : ℝ := -v * (Real.cos v / Real.sin v)
        have hn0 : (n : ℤ) ≠ 0 := by omega
        have hn1 : (n : ℤ) ≠ -1 := by omega
        have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
        refine ⟨(u : ℂ) + (v : ℂ) * I, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · rw [w_mul_exp_eq_iff]
            refine ⟨?_, ?_⟩
            · have hsc := Real.sin_sq_add_cos_sq v
              have hre : u * Real.cos v - v * Real.sin v = -v / Real.sin v := by
                dsimp [u]
                calc (-v * (Real.cos v / Real.sin v)) * Real.cos v - v * Real.sin v
                    = (-v * (Real.sin v ^ 2 + Real.cos v ^ 2)) / Real.sin v := by
                      field_simp [hsin.ne']; ring
                  _ = -v / Real.sin v := by rw [hsc, mul_one]
              rw [hre]
              exact hv.2
            · have him : u * Real.sin v + v * Real.cos v = 0 := by
                dsimp [u]; field_simp [hsin.ne']; ring
              rw [him, mul_zero]
          · simp only [hn0, hn1, hn_pos, ↓reduceIte, Complex.add_im, Complex.ofReal_im,
              Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_one, mul_zero,
              add_zero, zero_add]
            simpa using hv.1
        · rintro w ⟨hw_eq, hw_im⟩
          simp only [hn0, hn1, hn_pos, ↓reduceIte] at hw_im
          have hw_split : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
          rw [hw_split, w_mul_exp_eq_iff] at hw_eq
          have hsin_w : 0 < Real.sin w.im := sin_pos_on_band (by simpa using hw_im)
          have him0 : w.re * Real.sin w.im + w.im * Real.cos w.im = 0 := by
            rcases mul_eq_zero.mp hw_eq.2 with h | h
            · exact absurd h (Real.exp_pos _).ne'
            · exact h
          have hu_w : w.re = -w.im * (Real.cos w.im / Real.sin w.im) := by
            field_simp [hsin_w.ne']; linarith
          have hv_w : Real.exp (-w.im * (Real.cos w.im / Real.sin w.im)) * (-w.im / Real.sin w.im) = x := by
            rw [← hw_eq.1, hu_w]
            congr 1
            have hsc := Real.sin_sq_add_cos_sq w.im
            have hcalc : (-w.im * (Real.cos w.im / Real.sin w.im)) * Real.cos w.im - w.im * Real.sin w.im =
                -w.im / Real.sin w.im := by
              calc (-w.im * (Real.cos w.im / Real.sin w.im)) * Real.cos w.im - w.im * Real.sin w.im
                  = (-w.im * (Real.sin w.im ^ 2 + Real.cos w.im ^ 2)) / Real.sin w.im := by
                    field_simp [hsin_w.ne']; ring
                _ = -w.im / Real.sin w.im := by rw [hsc, mul_one]
            exact hcalc.symm
          have hv_eq : w.im = v := hv_uniq w.im ⟨by simpa using hw_im, hv_w⟩
          rw [hw_split, hv_eq, hu_w, hv_eq]
      by_cases hpos : 0 < k
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpos.le
        exact hpos_case n (by omega)
      · have hpos' : 0 < -k - 1 := by omega
        obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos'.le
        have h1' := hpos_case n (by omega)
        rw [← hn] at h1'
        obtain ⟨w0, hw0, hw0_uniq⟩ := h1'
        refine ⟨star w0, (isLambertWBranch_conj h0 h1).mpr (by simpa using hw0), ?_⟩
        intro w hw
        have hw' := (isLambertWBranch_conj h0 h1).mp hw
        have := hw0_uniq (star w) hw'
        simpa using congrArg star this

private lemma lambertW_spec (k : ℤ) {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    IsLambertWBranch k x (lambertW k x) := by
  obtain ⟨w, hw, _⟩ := exists_unique_lambertW k hx
  exact Classical.epsilon_spec ⟨w, hw⟩

private lemma lambertW_eq_of_spec {k : ℤ} {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {w : ℂ} (hw : IsLambertWBranch k x w) : lambertW k x = w := by
  obtain ⟨w0, hw0, hw0_uniq⟩ := exists_unique_lambertW k hx
  exact (hw0_uniq (lambertW k x) (lambertW_spec k hx)).trans (hw0_uniq w hw).symm

private lemma lambertW_ne_neg_one (k : ℤ) {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    1 + lambertW k x ≠ 0 := by
  intro heq
  have hw : lambertW k x = -1 := by linear_combination heq
  have hspec := lambertW_spec k hx
  rw [hw] at hspec
  have hmul : (-1 : ℂ) * Complex.exp (-1 : ℂ) = (x : ℂ) := hspec.1
  have hreal : -Real.exp (-1) = x := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_exp] using hmul
  linarith [hx.1]

private lemma lambertW_inj {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    Function.Injective (fun k : ℤ => lambertW k x) := by
  intro k₁ k₂ heq
  dsimp only at heq
  have h1 := (lambertW_spec k₁ hx).2
  have h2 := (lambertW_spec k₂ hx).2
  rw [heq] at h1
  set w := lambertW k₂ x
  have him_ne_zero : ∀ {k : ℤ}, k ≠ 0 → k ≠ -1 →
      (if k = 0 then w.im = 0 ∧ w.re ∈ Set.Ioo (-1 : ℝ) 0
       else if k = -1 then w.im = 0 ∧ w.re < -1
       else if 0 < k then w.im ∈ Set.Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi)
       else w.im ∈ Set.Ioo ((2 * (k : ℝ) + 1) * Real.pi) ((2 * (k : ℝ) + 2) * Real.pi)) →
      w.im ≠ 0 := by
    intro k hk0 hk1 hk
    simp only [hk0, hk1, ↓reduceIte] at hk
    split_ifs at hk with hp
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
      have : 2 * Real.pi < w.im := by nlinarith [hk.1, Real.pi_pos]
      linarith [Real.pi_pos]
    · have : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
      have : w.im < -2 * Real.pi := by nlinarith [hk.2, Real.pi_pos]
      linarith [Real.pi_pos]
  by_cases h1_0 : k₁ = 0 <;> by_cases h2_0 : k₂ = 0
  · rw [h1_0, h2_0]
  · simp only [h1_0, ↓reduceIte] at h1
    by_cases h2_m1 : k₂ = -1
    · have hne : (-1 : ℤ) ≠ 0 := by decide
      simp only [h2_m1, hne, ↓reduceIte] at h2
      linarith [h1.2.1, h2.2]
    · exact False.elim (him_ne_zero h2_0 h2_m1 h2 h1.1)
  · simp only [h2_0, ↓reduceIte] at h2
    by_cases h1_m1 : k₁ = -1
    · have hne : (-1 : ℤ) ≠ 0 := by decide
      simp only [h1_m1, hne, ↓reduceIte] at h1
      linarith [h2.2.1, h1.2]
    · exact False.elim (him_ne_zero h1_0 h1_m1 h1 h2.1)
  · by_cases h1_m1 : k₁ = -1 <;> by_cases h2_m1 : k₂ = -1
    · rw [h1_m1, h2_m1]
    · simp only [h1_m1, ↓reduceIte] at h1
      exact False.elim (him_ne_zero h2_0 h2_m1 h2 h1.1)
    · simp only [h2_m1, ↓reduceIte] at h2
      exact False.elim (him_ne_zero h1_0 h1_m1 h1 h2.1)
    · simp only [h1_0, h2_0, h1_m1, h2_m1, ↓reduceIte] at h1 h2
      by_cases hp1 : 0 < k₁ <;> by_cases hp2 : 0 < k₂
      · simp only [hp1, hp2, ↓reduceIte] at h1 h2
        have hA : 2 * (k₁ : ℝ) < 2 * (k₂ : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) Real.pi_pos.le
        have hB : 2 * (k₂ : ℝ) < 2 * (k₁ : ℝ) + 1 :=
          lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) Real.pi_pos.le
        have : (2 * k₁ : ℤ) < 2 * k₂ + 1 := by exact_mod_cast hA
        have : (2 * k₂ : ℤ) < 2 * k₁ + 1 := by exact_mod_cast hB
        omega
      · simp only [hp1, hp2, ↓reduceIte] at h1 h2
        have hk1_1 : (1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hp1
        have hk2_2 : (k₂ : ℝ) ≤ -2 := by exact_mod_cast (by omega : k₂ ≤ -2)
        have : 2 * Real.pi < w.im := by nlinarith [h1.1, Real.pi_pos]
        have : w.im < -2 * Real.pi := by nlinarith [h2.2, Real.pi_pos]
        linarith [Real.pi_pos]
      · simp only [hp1, hp2, ↓reduceIte] at h1 h2
        have hk1_2 : (k₁ : ℝ) ≤ -2 := by exact_mod_cast (by omega : k₁ ≤ -2)
        have hk2_1 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hp2
        have : w.im < -2 * Real.pi := by nlinarith [h1.2, Real.pi_pos]
        have : 2 * Real.pi < w.im := by nlinarith [h2.1, Real.pi_pos]
        linarith [Real.pi_pos]
      · simp only [hp1, hp2, ↓reduceIte] at h1 h2
        have hA : 2 * (k₁ : ℝ) + 1 < 2 * (k₂ : ℝ) + 2 :=
          lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) Real.pi_pos.le
        have hB : 2 * (k₂ : ℝ) + 1 < 2 * (k₁ : ℝ) + 2 :=
          lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) Real.pi_pos.le
        have : (2 * k₁ + 1 : ℤ) < 2 * k₂ + 2 := by exact_mod_cast hA
        have : (2 * k₂ + 1 : ℤ) < 2 * k₁ + 2 := by exact_mod_cast hB
        omega

private lemma lambertW_exhaustive {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {w : ℂ} (hw : w * Complex.exp w = (x : ℂ)) :
    ∃ k : ℤ, w = lambertW k x := by
  have hw_split : w = (w.re : ℂ) + (w.im : ℂ) * I := (Complex.re_add_im w).symm
  by_cases him : w.im = 0
  · have hreal : w.re * Real.exp w.re = x := by
      have h := hw
      rw [hw_split, him] at h
      simp only [Complex.ofReal_zero, zero_mul, add_zero, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, Complex.ofReal_inj] at h
      exact h
    by_cases hgt : -1 < w.re
    · have hlt0 : w.re < 0 := by
        by_contra hge
        push Not at hge
        have : 0 ≤ w.re * Real.exp w.re := mul_nonneg hge (Real.exp_pos _).le
        linarith [hx.2]
      refine ⟨0, (lambertW_eq_of_spec hx ?_).symm⟩
      exact ⟨hw, by simp [him, hgt, hlt0]⟩
    · push Not at hgt
      have hne : w.re ≠ -1 := by
        intro heq
        rw [heq] at hreal
        linarith [hx.1]
      have hlt : w.re < -1 := lt_of_le_of_ne hgt hne
      refine ⟨-1, (lambertW_eq_of_spec hx ?_).symm⟩
      exact ⟨hw, by simp [him, hlt]⟩
  · have hsub : ∀ {u v : ℝ}, ((u : ℂ) + (v : ℂ) * I) * Complex.exp ((u : ℂ) + (v : ℂ) * I) = (x : ℂ) →
        v > 0 → ∃ k : ℕ, 1 ≤ k ∧ v ∈ Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi) := by
      intro u v huv hv_pos
      rw [w_mul_exp_eq_iff] at huv
      have him0 : u * Real.sin v + v * Real.cos v = 0 := by
        rcases mul_eq_zero.mp huv.2 with h | h
        · exact absurd h (Real.exp_pos _).ne'
        · exact h
      have hsin_ne : Real.sin v ≠ 0 := by
        intro hsin0
        rw [hsin0, mul_zero, zero_add] at him0
        have hcos2 : Real.cos v ^ 2 = 1 := by
          have := Real.sin_sq_add_cos_sq v
          rw [hsin0] at this; linarith
        have hcos_ne : Real.cos v ≠ 0 := by
          intro h0; rw [h0] at hcos2; norm_num at hcos2
        rcases mul_eq_zero.mp him0 with hv0 | hcos0
        · linarith
        · exact hcos_ne hcos0
      have hu : u = -v * (Real.cos v / Real.sin v) := by
        field_simp [hsin_ne]; linarith
      have hre : Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v) = x := by
        rw [← huv.1, hu]
        congr 1
        have hsc := Real.sin_sq_add_cos_sq v
        field_simp [hsin_ne]; nlinarith [hsc]
      have hsin_pos : 0 < Real.sin v := by
        by_contra hle
        push Not at hle
        have hsin_neg : Real.sin v < 0 := lt_of_le_of_ne hle hsin_ne
        have hpos_q : 0 < -v / Real.sin v := div_pos_of_neg_of_neg (by linarith) hsin_neg
        have : 0 < Real.exp (-v * (Real.cos v / Real.sin v)) * (-v / Real.sin v) :=
          mul_pos (Real.exp_pos _) hpos_q
        linarith [hx.2]
      -- Now v > 0 and sin v > 0, so ∃ k : ℕ, v ∈ Ioo (2kπ) ((2k+1)π)
      set m : ℤ := ⌊v / (2 * Real.pi)⌋
      have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr (div_nonneg hv_pos.le (by positivity))
      obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le hm_nonneg
      have hm_eq : (m : ℝ) = (k : ℝ) := by exact_mod_cast hk_eq
      have hm_le : (k : ℝ) ≤ v / (2 * Real.pi) := by
        rw [← hm_eq]; exact Int.floor_le _
      have hm_lt : v / (2 * Real.pi) < (k : ℝ) + 1 := by
        rw [← hm_eq]; exact Int.lt_floor_add_one _
      have hv_ge : 2 * (k : ℝ) * Real.pi ≤ v := by
        have := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hm_le
        linarith
      have hv_lt_next : v < (2 * (k : ℝ) + 2) * Real.pi := by
        have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hm_lt
        linarith
      have hv_ne_a : v ≠ 2 * (k : ℝ) * Real.pi := by
        intro heq; rw [heq] at hsin_pos
        have : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
          have : 2 * (k : ℝ) * Real.pi = 0 + (k : ℕ) * (2 * Real.pi) := by ring
          rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
        linarith
      have hv_lt_b : v < (2 * (k : ℝ) + 1) * Real.pi := by
        by_contra hge
        push Not at hge
        have hsub_ge : Real.pi ≤ v - 2 * (k : ℝ) * Real.pi := by linarith
        have hsub_lt : v - 2 * (k : ℝ) * Real.pi < 2 * Real.pi := by linarith
        have hper : Real.sin v = Real.sin (v - 2 * (k : ℝ) * Real.pi) := by
          have hv_eq : v = (v - 2 * (k : ℝ) * Real.pi) + (k : ℕ) * (2 * Real.pi) := by ring
          conv_lhs => rw [hv_eq]
          rw [Real.sin_add_nat_mul_two_pi]
        have hnonpos : Real.sin (v - 2 * (k : ℝ) * Real.pi) ≤ 0 := by
          rcases eq_or_lt_of_le hsub_ge with hpi_eq | hpi_lt
          · rw [← hpi_eq, Real.sin_pi]
          · have hpos_d : 0 < Real.sin ((v - 2 * (k : ℝ) * Real.pi) - Real.pi) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have hadd : v - 2 * (k : ℝ) * Real.pi = ((v - 2 * (k : ℝ) * Real.pi) - Real.pi) + Real.pi := by
              ring
            rw [hadd, Real.sin_add, Real.cos_pi, Real.sin_pi]
            linarith
        linarith
      have hv_band : v ∈ Ioo (2 * (k : ℝ) * Real.pi) ((2 * (k : ℝ) + 1) * Real.pi) :=
        ⟨lt_of_le_of_ne hv_ge hv_ne_a.symm, hv_lt_b⟩
      by_cases hk0 : k = 0
      · subst hk0
        exact False.elim (no_root_first_band hx (by simpa using hv_band) ((w_mul_exp_eq_iff u v x).mpr huv))
      · exact ⟨k, Nat.pos_of_ne_zero hk0, hv_band⟩
    rcases lt_or_gt_of_ne him with him_neg | him_pos
    · have hw_conj : (starRingEnd ℂ) w * Complex.exp ((starRingEnd ℂ) w) = (x : ℂ) := by
        rw [Complex.exp_conj, ← map_mul, hw, Complex.conj_ofReal]
      have hconj_split : (starRingEnd ℂ) w = (w.re : ℂ) + ((-w.im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hconj_split] at hw_conj
      obtain ⟨k, hk, hband⟩ := hsub (u := w.re) (v := -w.im) hw_conj (neg_pos.mpr him_neg)
      refine ⟨-(k : ℤ) - 1, ?_⟩
      apply (lambertW_eq_of_spec hx ?_).symm
      rw [isLambertWBranch_conj (by omega) (by omega)]
      have hneg_eq : -(-(k : ℤ) - 1) - 1 = (k : ℤ) := by omega
      rw [hneg_eq]
      refine ⟨?_, ?_⟩
      · rw [← hconj_split] at hw_conj; exact hw_conj
      · have hk0 : (k : ℤ) ≠ 0 := by omega
        have hk1 : (k : ℤ) ≠ -1 := by omega
        have hkpos : (0 : ℤ) < (k : ℤ) := by omega
        simp only [hk0, hk1, hkpos, ↓reduceIte]
        exact hband
    · have hw' := hw
      rw [hw_split] at hw'
      obtain ⟨k, hk, hband⟩ := hsub (u := w.re) (v := w.im) hw' him_pos
      refine ⟨(k : ℤ), ?_⟩
      apply (lambertW_eq_of_spec hx ?_).symm
      have hk0 : (k : ℤ) ≠ 0 := by omega
      have hk1 : (k : ℤ) ≠ -1 := by omega
      have hkpos : (0 : ℤ) < (k : ℤ) := by omega
      refine ⟨hw, ?_⟩
      simp only [hk0, hk1, hkpos, ↓reduceIte]
      exact hband

private lemma lambertW_re_neg (k : ℤ) {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    (lambertW k x).re < 0 := by
  have hspec := lambertW_spec k hx
  by_cases h0 : k = 0
  · subst h0; have := hspec.2; simp only [↓reduceIte] at this; exact this.2.2
  · by_cases h1 : k = -1
    · subst h1
      have := hspec.2
      have hne : (-1 : ℤ) ≠ 0 := by decide
      simp only [hne, ↓reduceIte] at this
      linarith [this.2]
    · have him_abs : 2 * Real.pi < |(lambertW k x).im| := by
        have := hspec.2
        simp only [h0, h1, ↓reduceIte] at this
        split_ifs at this with hp
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
          have hpi : 2 * Real.pi < (lambertW k x).im := by nlinarith [this.1, Real.pi_pos]
          exact hpi.trans_le (le_abs_self _)
        · have hk2 : (k : ℝ) ≤ -2 := by
            have : k ≤ -2 := by omega
            exact_mod_cast this
          have hpi : (lambertW k x).im < -2 * Real.pi := by nlinarith [this.2, Real.pi_pos]
          rw [abs_of_neg (by linarith [Real.pi_pos])]
          linarith
      have hnorm : 1 < ‖lambertW k x‖ := by
        have h1 : 2 * Real.pi < ‖lambertW k x‖ :=
          him_abs.trans_le (Complex.abs_im_le_norm _)
        linarith [Real.pi_gt_three]
      have hmul_norm : ‖lambertW k x‖ * Real.exp (lambertW k x).re = -x := by
        have := congrArg norm hspec.1
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonpos hx.2.le] at this
        exact this
      have hexp_lt : Real.exp (lambertW k x).re < 1 := by
        have hx1 : -x < 1 := by
          have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          linarith [hx.1]
        nlinarith [Real.exp_pos (lambertW k x).re]
      exact Real.exp_lt_one_iff.mp hexp_lt

private lemma no_root_outside_left {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {R : ℝ} (hR : 1 ≤ R) (hR_exp : 2 * R * Real.exp (-R) < -x)
    {w : ℂ} (hw : w * Complex.exp w = (x : ℂ))
    (him : |w.im| ≤ R) : -R < w.re := by
  by_contra hle
  push Not at hle
  have hnorm_w : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have hexp_w : Real.exp w.re ≤ Real.exp (-R) := Real.exp_le_exp.mpr hle
  have hmul : ‖w‖ * Real.exp w.re = -x := by
    have := congrArg norm hw
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonpos hx.2.le] at this
    exact this
  have hre_neg : w.re ≤ 0 := by linarith
  rw [abs_of_nonpos hre_neg] at hnorm_w
  -- For t ≥ R ≥ 1, t * exp(-t) ≤ R * exp(-R)
  have hmono : AntitoneOn (fun t : ℝ => t * Real.exp (-t)) (Ici 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
    · exact (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact (differentiable_id.mul (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      have hd : HasDerivAt (fun s : ℝ => s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t := by
        have h := (hasDerivAt_id t).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
        exact h.congr_deriv (by simp [id]; ring)
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have h1 : (-w.re) * Real.exp w.re ≤ R * Real.exp (-R) := by
    have h := hmono hR (by linarith : (1 : ℝ) ≤ -w.re) (by linarith)
    simpa using h
  have h2 : |w.im| * Real.exp w.re ≤ R * Real.exp (-R) :=
    mul_le_mul him hexp_w (Real.exp_pos _).le (by linarith)
  have h3 : ‖w‖ * Real.exp w.re ≤ 2 * R * Real.exp (-R) := by
    nlinarith [Real.exp_pos w.re]
  linarith

private lemma lambertW_in_rect_iff {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {N : ℕ} (hN : 1 ≤ N) (hR_exp : 2 * (2 * Real.pi * N) * Real.exp (-(2 * Real.pi * N)) < -x)
    (k : ℤ) :
    k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ) ↔
      lambertW k x ∈ Ioo (-(2 * Real.pi * N)) (2 * Real.pi * N) ×ℂ
        Ioo (-(2 * Real.pi * N)) (2 * Real.pi * N) := by
  set R : ℝ := 2 * Real.pi * N
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [R]; nlinarith [Real.pi_gt_three]
  have hspec := lambertW_spec k hx
  have hre_lt : (lambertW k x).re < R :=
    (lambertW_re_neg k hx).trans (by linarith)
  have him_iff : |(lambertW k x).im| < R ↔ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ) := by
    have hk_spec := hspec.2
    rw [Finset.mem_Ico]
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte] at hk_spec
      rw [hk_spec.1, abs_zero]
      constructor
      · intro _; exact ⟨by omega, by exact_mod_cast hN⟩
      · intro _; linarith
    · by_cases h1 : k = -1
      · subst h1
        simp only [h0, ↓reduceIte] at hk_spec
        rw [hk_spec.1, abs_zero]
        constructor
        · intro _; exact ⟨by omega, by omega⟩
        · intro _; linarith
      · simp only [h0, h1, ↓reduceIte] at hk_spec
        split_ifs at hk_spec with hp
        · have him_pos : 0 < (lambertW k x).im := by
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
            nlinarith [hk_spec.1, Real.pi_pos]
          rw [abs_of_pos him_pos]
          constructor
          · intro hlt
            refine ⟨by omega, ?_⟩
            have hlt2 : 2 * (k : ℝ) * Real.pi < 2 * Real.pi * N := lt_trans hk_spec.1 hlt
            have hkN : (k : ℝ) < N := by nlinarith [Real.pi_pos]
            exact_mod_cast hkN
          · rintro ⟨_, hkN⟩
            have hk1 : (k : ℝ) ≤ (N : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hkN
            have hpi : ((2 * (k : ℝ) + 1) * Real.pi) < R := by
              dsimp [R]; nlinarith [Real.pi_pos]
            exact lt_trans hk_spec.2 hpi
        · have hk2 : k ≤ -2 := by omega
          have him_neg : (lambertW k x).im < 0 := by
            have hk2r : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
            nlinarith [hk_spec.2, Real.pi_pos]
          rw [abs_of_neg him_neg]
          constructor
          · intro hlt
            refine ⟨?_, by omega⟩
            have hlt2 : -(2 * (k : ℝ) + 2) * Real.pi < 2 * Real.pi * N := by linarith [hk_spec.2]
            have : -(N : ℝ) < (k : ℝ) + 1 := by nlinarith [Real.pi_pos]
            have : -(N : ℤ) < k + 1 := by exact_mod_cast this
            omega
          · rintro ⟨hNk, _⟩
            have hk_ge : -(N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
            have hpi : -R < (2 * (k : ℝ) + 1) * Real.pi := by
              dsimp [R]; nlinarith [Real.pi_pos]
            linarith [hk_spec.1]
  rw [Complex.mem_reProdIm, Set.mem_Ioo, Set.mem_Ioo]
  constructor
  · intro hk_mem
    have him_lt : |(lambertW k x).im| < R := him_iff.mpr hk_mem
    have hre_gt : -R < (lambertW k x).re :=
      no_root_outside_left hx hR1 hR_exp hspec.1 him_lt.le
    exact ⟨⟨hre_gt, hre_lt⟩, abs_lt.mp him_lt⟩
  · rintro ⟨_, him⟩
    exact him_iff.mp (abs_lt.mpr him)

/-! ### Part 2: Boundary rectangle integral of `(z - c)⁻¹` -/

private noncomputable def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))

private lemma rectIntegral_sub_inv_zero {x₁ x₂ y₁ y₂ : ℝ}
    (hx₁ : x₁ < 0) (hx₂ : 0 < x₂) (hy₁ : y₁ < 0) (hy₂ : 0 < y₂) :
    rectIntegral (fun z : ℂ => z⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ = 2 * Real.pi * I := by
  unfold rectIntegral
  simp only
  -- Helper for horizontal integrals ∫ t in x₁..x₂, (t + y * I)⁻¹ when y ≠ 0
  have horiz : ∀ y : ℝ, y ≠ 0 →
      (∫ t : ℝ in x₁..x₂, ((t : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x₂ ^ 2 + y ^ 2) - 1 / 2 * Real.log (x₁ ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-(Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) : ℝ) : ℂ) * I := by
    intro y hy
    have hsplit : ∀ t : ℝ, ((t : ℂ) + (y : ℂ) * I)⁻¹ =
        ((t / (t ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (t ^ 2 + y ^ 2) : ℝ) : ℂ) * I := by
      intro t
      have hden : t ^ 2 + y ^ 2 ≠ 0 := by positivity
      have hdenC : ((t : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h0
        have := congrArg Complex.im h0
        simp at this
        exact hy this
      rw [inv_eq_one_div, div_eq_iff hdenC]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_im, mul_one, zero_add,
          Complex.one_re, add_zero]
        field_simp [hden]; ring
      · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_re, mul_one, zero_add,
          Complex.one_im, add_zero]
        field_simp [hden]; ring
    have hcont : Continuous (fun t : ℝ => ((t : ℂ) + (y : ℂ) * I)⁻¹) := by
      refine Continuous.inv₀ (continuous_ofReal.add continuous_const) fun t => ?_
      intro h0
      have := congrArg Complex.im h0
      simp at this
      exact hy this
    have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) x₁ x₂
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint
    have him_int := Complex.imCLM.intervalIntegral_comp_comm hint
    have hre_eq : (∫ t : ℝ in x₁..x₂, (((t : ℂ) + (y : ℂ) * I)⁻¹).re) =
        1 / 2 * Real.log (x₂ ^ 2 + y ^ 2) - 1 / 2 * Real.log (x₁ ^ 2 + y ^ 2) := by
      have hfn : ∀ t : ℝ, (((t : ℂ) + (y : ℂ) * I)⁻¹).re = t / (t ^ 2 + y ^ 2) := by
        intro t; rw [hsplit t]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
      simp_rw [hfn]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => 1 / 2 * Real.log (t ^ 2 + y ^ 2))
        (f' := fun t : ℝ => t / (t ^ 2 + y ^ 2))
        (fun t _ => by
          have hden : 0 < t ^ 2 + y ^ 2 := by positivity
          have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * t) t := by
            simpa using ((hasDerivAt_pow 2 t).add_const (y ^ 2))
          have h2 := (h1.log hden.ne').const_mul (1 / 2 : ℝ)
          exact h2.congr_deriv (by field_simp [hden.ne']))
        (Continuous.intervalIntegrable (continuous_id.div (by fun_prop) fun t => by positivity) _ _)
    have him_eq : (∫ t : ℝ in x₁..x₂, (((t : ℂ) + (y : ℂ) * I)⁻¹).im) =
        -(Real.arctan (x₂ / y) - Real.arctan (x₁ / y)) := by
      have hfn : ∀ t : ℝ, (((t : ℂ) + (y : ℂ) * I)⁻¹).im = -y / (t ^ 2 + y ^ 2) := by
        intro t; rw [hsplit t]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
      simp_rw [hfn]
      have hres : (∫ t : ℝ in x₁..x₂, -y / (t ^ 2 + y ^ 2)) =
          (-1 * Real.arctan (x₂ / y)) - (-1 * Real.arctan (x₁ / y)) := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => (-1 : ℝ) * Real.arctan (t / y))
          (f' := fun t : ℝ => -y / (t ^ 2 + y ^ 2))
          (fun t _ => by
            have h1 : HasDerivAt (fun s : ℝ => s / y) (1 / y) t :=
              (hasDerivAt_id t).div_const y
            have h2 := ((Real.hasDerivAt_arctan (t / y)).comp t h1).const_mul (-1 : ℝ)
            refine h2.congr_deriv ?_
            have hden : t ^ 2 + y ^ 2 ≠ 0 := by positivity
            have h1t : 1 + (t / y) ^ 2 ≠ 0 := by positivity
            field_simp [hy, hden, h1t]; ring)
          (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun t => by positivity) _ _)
      linarith
    simp only [Complex.reCLM_apply] at hre_int
    simp only [Complex.imCLM_apply] at him_int
    rw [hre_int] at hre_eq
    rw [him_int] at him_eq
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
      exact hre_eq
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
      exact him_eq
  -- Helper for vertical integrals I • ∫ s in y₁..y₂, (x + s * I)⁻¹ when x ≠ 0
  have vert : ∀ x : ℝ, x ≠ 0 →
      I • (∫ s : ℝ in y₁..y₂, ((x : ℂ) + (s : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + y₂ ^ 2) - 1 / 2 * Real.log (x ^ 2 + y₁ ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (y₂ / x) - Real.arctan (y₁ / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hsplit : ∀ s : ℝ, ((x : ℂ) + (s : ℂ) * I)⁻¹ =
        ((x / (x ^ 2 + s ^ 2) : ℝ) : ℂ) + ((-s / (x ^ 2 + s ^ 2) : ℝ) : ℂ) * I := by
      intro s
      have hden : x ^ 2 + s ^ 2 ≠ 0 := by positivity
      have hdenC : ((x : ℂ) + (s : ℂ) * I) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this
        exact hx this
      rw [inv_eq_one_div, div_eq_iff hdenC]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_im, mul_one, zero_add,
          Complex.one_re, add_zero]
        field_simp [hden]; ring
      · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_re, mul_one, zero_add,
          Complex.one_im, add_zero]
        field_simp [hden]; ring
    have hcont : Continuous (fun s : ℝ => ((x : ℂ) + (s : ℂ) * I)⁻¹) := by
      refine Continuous.inv₀ (continuous_const.add (continuous_ofReal.mul continuous_const)) fun s => ?_
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact hx this
    have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume) y₁ y₂
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint
    have him_int := Complex.imCLM.intervalIntegral_comp_comm hint
    have hre_eq : (∫ s : ℝ in y₁..y₂, (((x : ℂ) + (s : ℂ) * I)⁻¹).re) =
        Real.arctan (y₂ / x) - Real.arctan (y₁ / x) := by
      have hfn : ∀ s : ℝ, (((x : ℂ) + (s : ℂ) * I)⁻¹).re = x / (x ^ 2 + s ^ 2) := by
        intro s; rw [hsplit s]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
      simp_rw [hfn]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Real.arctan (s / x))
        (f' := fun s : ℝ => x / (x ^ 2 + s ^ 2))
        (fun s _ => by
          have h1 : HasDerivAt (fun t : ℝ => t / x) (1 / x) s := (hasDerivAt_id s).div_const x
          have h2 := (Real.hasDerivAt_arctan (s / x)).comp s h1
          refine h2.congr_deriv ?_
          have hden : x ^ 2 + s ^ 2 ≠ 0 := by positivity
          have h1s : 1 + (s / x) ^ 2 ≠ 0 := by positivity
          field_simp [hx, hden, h1s])
        (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun s => by positivity) _ _)
    have him_eq : (∫ s : ℝ in y₁..y₂, (((x : ℂ) + (s : ℂ) * I)⁻¹).im) =
        -(1 / 2 * Real.log (x ^ 2 + y₂ ^ 2) - 1 / 2 * Real.log (x ^ 2 + y₁ ^ 2)) := by
      have hfn : ∀ s : ℝ, (((x : ℂ) + (s : ℂ) * I)⁻¹).im = -s / (x ^ 2 + s ^ 2) := by
        intro s; rw [hsplit s]
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
      simp_rw [hfn]
      have hres : (∫ s : ℝ in y₁..y₂, -s / (x ^ 2 + s ^ 2)) =
          ((-1 / 2 : ℝ) * Real.log (x ^ 2 + y₂ ^ 2)) - ((-1 / 2 : ℝ) * Real.log (x ^ 2 + y₁ ^ 2)) := by
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => (-1 / 2 : ℝ) * Real.log (x ^ 2 + s ^ 2))
          (f' := fun s : ℝ => -s / (x ^ 2 + s ^ 2))
          (fun s _ => by
            have hden : 0 < x ^ 2 + s ^ 2 := by positivity
            have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * s) s := by
              simpa using ((hasDerivAt_pow 2 s).const_add (x ^ 2))
            have h2 := (h1.log hden.ne').const_mul (-1 / 2 : ℝ)
            refine h2.congr_deriv ?_
            field_simp [hden.ne'])
          (Continuous.intervalIntegrable (continuous_neg.div (by fun_prop) fun s => by positivity) _ _)
      linarith
    simp only [Complex.reCLM_apply] at hre_int
    simp only [Complex.imCLM_apply] at him_int
    rw [hre_int] at hre_eq
    rw [him_int] at him_eq
    apply Complex.ext
    · simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
      linarith [him_eq]
    · simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        add_zero, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re]
      linarith [hre_eq]
  rw [horiz y₁ hy₁.ne, horiz y₂ hy₂.ne', vert x₂ hx₂.ne', vert x₁ hx₁.ne]
  -- Now combine real and imaginary parts!
  have hq1 : Real.arctan (x₂ / y₂) + Real.arctan (y₂ / x₂) = Real.pi / 2 := by
    have hpos : 0 < x₂ / y₂ := div_pos hx₂ hy₂
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div] at h
    linarith
  have hq2 : -Real.arctan (x₁ / y₂) - Real.arctan (y₂ / x₁) = Real.pi / 2 := by
    have hpos : 0 < (-x₁) / y₂ := div_pos (neg_pos.mpr hx₁) hy₂
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div, neg_div, div_neg, Real.arctan_neg, Real.arctan_neg] at h
    linarith
  have hq3 : -Real.arctan (x₂ / y₁) - Real.arctan (y₁ / x₂) = Real.pi / 2 := by
    have hpos : 0 < x₂ / (-y₁) := div_pos hx₂ (neg_pos.mpr hy₁)
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div, div_neg, neg_div, Real.arctan_neg, Real.arctan_neg] at h
    linarith
  have hq4 : Real.arctan (x₁ / y₁) + Real.arctan (y₁ / x₁) = Real.pi / 2 := by
    have hpos : 0 < (-x₁) / (-y₁) := div_pos (neg_pos.mpr hx₁) (neg_pos.mpr hy₁)
    have h := Real.arctan_inv_of_pos hpos
    rw [inv_div, neg_div_neg_eq, neg_div_neg_eq] at h
    linarith
  have h2pi : (2 * (Real.pi : ℂ) * I) = ((2 * Real.pi : ℝ) : ℂ) * I := by push_cast; ring
  rw [h2pi]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_im, mul_one, sub_zero, add_zero]
    rw [add_comm (x₁ ^ 2) (y₁ ^ 2), add_comm (x₁ ^ 2) (y₂ ^ 2),
        add_comm (x₂ ^ 2) (y₁ ^ 2), add_comm (x₂ ^ 2) (y₂ ^ 2)]
    ring
  · simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, Complex.ofReal_re, mul_one, add_zero, zero_add]
    linarith

private lemma rectIntegral_sub_inv {c : ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : c.re ∈ Ioo x₁ x₂) (hy : c.im ∈ Ioo y₁ y₂) :
    rectIntegral (fun z : ℂ => (z - c)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ = 2 * Real.pi * I := by
  have hshift : rectIntegral (fun z : ℂ => (z - c)⁻¹) ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ =
      rectIntegral (fun z : ℂ => z⁻¹) ⟨x₁ - c.re, y₁ - c.im⟩ ⟨x₂ - c.re, y₂ - c.im⟩ := by
    unfold rectIntegral
    have h1 : ∀ y : ℝ, (∫ t : ℝ in x₁..x₂, ((t : ℂ) + (y : ℂ) * I - c)⁻¹) =
        ∫ t : ℝ in (x₁ - c.re)..(x₂ - c.re), ((t : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹ := by
      intro y
      rw [← intervalIntegral.integral_comp_sub_right (fun t : ℝ => ((t : ℂ) + ((y - c.im : ℝ) : ℂ) * I)⁻¹) c.re]
      congr 1; ext t
      congr 1
      apply Complex.ext <;> simp
    have h2 : ∀ x : ℝ, (∫ s : ℝ in y₁..y₂, ((x : ℂ) + (s : ℂ) * I - c)⁻¹) =
        ∫ s : ℝ in (y₁ - c.im)..(y₂ - c.im), (((x - c.re : ℝ) : ℂ) + (s : ℂ) * I)⁻¹ := by
      intro x
      rw [← intervalIntegral.integral_comp_sub_right (fun s : ℝ => (((x - c.re : ℝ) : ℂ) + (s : ℂ) * I)⁻¹) c.im]
      congr 1; ext s
      congr 1
      apply Complex.ext <;> simp
    rw [h1 y₁, h1 y₂, h2 x₂, h2 x₁]
  rw [hshift]
  exact rectIntegral_sub_inv_zero (sub_neg.mpr hx.1) (sub_pos.mpr hx.2)
    (sub_neg.mpr hy.1) (sub_pos.mpr hy.2)

/-! ### Part 3: Residue theorem on the rectangle `[-R, R] × [-R, R]` -/

private lemma rectIntegral_residue {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0)
    {N : ℕ} (hN : 1 ≤ N)
    (hR_exp : 2 * (2 * Real.pi * N) * Real.exp (-(2 * Real.pi * N)) < -x) :
    rectIntegral (fun w : ℂ => Complex.exp w / (w * Complex.exp w - (x : ℂ)))
      ⟨-(2 * Real.pi * N), -(2 * Real.pi * N)⟩ ⟨2 * Real.pi * N, 2 * Real.pi * N⟩ =
      2 * Real.pi * I * ∑ k ∈ Ico (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x) := by
  set R : ℝ := 2 * Real.pi * N
  have hR_pos : 0 < R := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    dsimp [R]; positivity
  have hR1 : 1 ≤ R := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp [R]; nlinarith [Real.pi_gt_three]
  set S : Finset ℤ := Ico (-(N : ℤ)) (N : ℤ)
  set F : ℂ → ℂ := fun w => Complex.exp w / (w * Complex.exp w - (x : ℂ))
  set G : ℂ → ℂ := fun w => w * Complex.exp w - (x : ℂ)
  have hG_diff : Differentiable ℂ G := (differentiable_id.mul Complex.differentiable_exp).sub_const _
  set poles : Finset ℂ := S.image (fun k => lambertW k x)
  -- For each k ∈ S, define Q_k(w) = exp w / dslope G (lambertW k x) w
  set Q : ℤ → ℂ → ℂ := fun k w => Complex.exp w / dslope G (lambertW k x) w
  -- And define the regularized function H on ℂ
  -- Note: outside poles, H w = F w - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (w - lambertW k x)⁻¹
  -- At lambertW k₀ x (for k₀ ∈ S), H (lambertW k₀ x) = deriv (Q k₀) (lambertW k₀ x) - ∑ j ∈ S.erase k₀, ...
  set H : ℂ → ℂ := fun w =>
    if h : ∃ k ∈ S, w = lambertW k x then
      let k₀ := Classical.choose h
      deriv (Q k₀) (lambertW k₀ x) -
        ∑ j ∈ S.erase k₀, (1 / (1 + lambertW j x)) * (w - lambertW j x)⁻¹
    else
      F w - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (w - lambertW k x)⁻¹
  have hG_zero : ∀ k, G (lambertW k x) = 0 := fun k => sub_eq_zero.mpr (lambertW_spec k hx).1
  have hG_deriv : ∀ w : ℂ, deriv G w = (1 + w) * Complex.exp w := by
    intro w
    have hd : HasDerivAt G ((1 + w) * Complex.exp w) w := by
      have h := ((hasDerivAt_id w).mul (Complex.hasDerivAt_exp w)).sub_const (x : ℂ)
      exact h.congr_deriv (by simp [id]; ring)
    exact hd.deriv
  have hdslope_ne : ∀ k, dslope G (lambertW k x) (lambertW k x) ≠ 0 := by
    intro k
    rw [dslope_same, hG_deriv]
    exact mul_ne_zero (lambertW_ne_neg_one k hx) (Complex.exp_ne_zero _)
  have hQ_diff : ∀ k, DifferentiableAt ℂ (Q k) (lambertW k x) := by
    intro k
    refine Complex.differentiableAt_exp.div ?_ (hdslope_ne k)
    exact ((Complex.differentiableOn_dslope univ_mem).mpr hG_diff.differentiableOn).differentiableAt univ_mem
  have hH_eq_off : ∀ w ∉ poles, H w = F w - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (w - lambertW k x)⁻¹ := by
    intro w hw
    have hnot : ¬ ∃ k ∈ S, w = lambertW k x := by
      rintro ⟨k, hk, rfl⟩
      exact hw (Finset.mem_image_of_mem _ hk)
    simp only [H, dif_neg hnot]
  -- Continuity of H near each pole lambertW k₀ x (k₀ ∈ S)
  have hH_cont_at_pole : ∀ k₀ ∈ S, ContinuousAt H (lambertW k₀ x) := by
    intro k₀ hk₀
    set w₀ := lambertW k₀ x
    -- Define local proxy Hloc w = dslope (Q k₀) w₀ w - ∑ j ∈ S.erase k₀, (1/(1 + W_j)) * (w - W_j)⁻¹
    set Hloc : ℂ → ℂ := fun w =>
      dslope (Q k₀) w₀ w - ∑ j ∈ S.erase k₀, (1 / (1 + lambertW j x)) * (w - lambertW j x)⁻¹
    have hHloc_cont : ContinuousAt Hloc w₀ := by
      refine ContinuousAt.sub (continuousAt_dslope_same.mpr (hQ_diff k₀)) ?_
      have hsum_cont : ∀ T : Finset ℤ, (∀ j ∈ T, w₀ ≠ lambertW j x) →
          ContinuousAt (fun w => ∑ j ∈ T, (1 / (1 + lambertW j x)) * (w - lambertW j x)⁻¹) w₀ := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp [continuousAt_const]
        | @insert j₀ T' hj₀ ih =>
          intro hT
          simp_rw [Finset.sum_insert hj₀]
          refine ContinuousAt.add ?_ (ih fun j hj => hT j (Finset.mem_insert_of_mem hj))
          refine ContinuousAt.mul continuousAt_const ?_
          refine ContinuousAt.inv₀ (continuousAt_id.sub continuousAt_const) ?_
          exact sub_ne_zero.mpr (hT j₀ (Finset.mem_insert_self _ _))
      exact hsum_cont (S.erase k₀) fun j hj heq =>
        (Finset.mem_erase.mp hj).1 (lambertW_inj hx heq.symm)
    -- Show H =ᶠ[𝓝 w₀] Hloc
    have hw₀_in : w₀ ∈ Ioo (-R) R ×ℂ Ioo (-R) R :=
      (lambertW_in_rect_iff hx hN hR_exp k₀).mp hk₀
    have hopen : IsOpen ((Ioo (-R) R ×ℂ Ioo (-R) R) \ ↑(poles.erase w₀)) :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).sdiff (poles.erase w₀).finite_toSet.isClosed
    have hw₀_mem : w₀ ∈ (Ioo (-R) R ×ℂ Ioo (-R) R) \ ↑(poles.erase w₀) :=
      ⟨hw₀_in, by simp⟩
    have hev : H =ᶠ[𝓝 w₀] Hloc := by
      filter_upwards [hopen.mem_nhds hw₀_mem] with w hw
      by_cases heq : w = w₀
      · subst heq
        have hex : ∃ k ∈ S, w₀ = lambertW k x := ⟨k₀, hk₀, rfl⟩
        have hch : Classical.choose hex = k₀ :=
          lambertW_inj hx (Classical.choose_spec hex).2.symm
        simp only [H, dif_pos hex, hch, Hloc, dslope_same, w₀]
      · have hw_not_pole : w ∉ poles := by
          intro hp
          exact hw.2 (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨heq, hp⟩))
        rw [hH_eq_off w hw_not_pole]
        have hG_ne : G w ≠ 0 := by
          intro hG0
          obtain ⟨k, rfl⟩ := lambertW_exhaustive hx (sub_eq_zero.mp hG0)
          have hk_in : k ∈ S := (lambertW_in_rect_iff hx hN hR_exp k).mpr hw.1
          exact hw_not_pole (Finset.mem_image_of_mem _ hk_in)
        -- Now compute dslope (Q k₀) w₀ w
        have hdsl_G : dslope G w₀ w = G w / (w - w₀) := by
          rw [dslope_of_ne G heq, slope_def_field, hG_zero, sub_zero]
        have hdsl_G_ne : dslope G w₀ w ≠ 0 := by
          rw [hdsl_G]
          exact div_ne_zero hG_ne (sub_ne_zero.mpr heq)
        have hQ_w0 : Q k₀ w₀ = 1 / (1 + w₀) := by
          dsimp [Q]
          rw [dslope_same, hG_deriv]
          dsimp only [w₀]
          have he0 : Complex.exp (lambertW k₀ x) ≠ 0 := Complex.exp_ne_zero _
          have h10 : 1 + lambertW k₀ x ≠ 0 := lambertW_ne_neg_one k₀ hx
          field_simp [he0, h10]
        have hdsl_Q : dslope (Q k₀) w₀ w =
            F w - (1 / (1 + w₀)) * (w - w₀)⁻¹ := by
          rw [dslope_of_ne (Q k₀) heq, slope_def_field, hQ_w0]
          dsimp [Q, F]
          rw [hdsl_G]
          dsimp [G]
          have hsub : w - w₀ ≠ 0 := sub_ne_zero.mpr heq
          have h10 : 1 + w₀ ≠ 0 := lambertW_ne_neg_one k₀ hx
          have hG_ne' : Complex.exp w * w - (x : ℂ) ≠ 0 := by
            dsimp [G] at hG_ne; rwa [mul_comm]
          field_simp [hsub, hG_ne, hG_ne', h10]
        dsimp [Hloc]
        rw [hdsl_Q, ← Finset.add_sum_erase S (fun j => (1 / (1 + lambertW j x)) * (w - lambertW j x)⁻¹) hk₀,
          sub_sub]
    exact hHloc_cont.congr hev.symm
  -- Show no roots of G lie on the closed rectangle boundary or outside poles
  have hG_ne_on_rect : ∀ w ∈ (Icc (-R) R ×ℂ Icc (-R) R) \ ↑poles, G w ≠ 0 := by
    rintro w ⟨hw_rect, hw_not_pole⟩ hG0
    obtain ⟨k, rfl⟩ := lambertW_exhaustive hx (sub_eq_zero.mp hG0)
    have him_le : |(lambertW k x).im| ≤ R := by
      rw [Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hw_rect
      exact abs_le.mpr hw_rect.2
    have hre_gt : -R < (lambertW k x).re :=
      no_root_outside_left hx hR1 hR_exp (sub_eq_zero.mp hG0) him_le
    have hre_lt : (lambertW k x).re < R :=
      (lambertW_re_neg k hx).trans (by linarith)
    -- Also |im| ≠ R because sin(±R) = sin(±2πN) = 0, and root with im ≠ 0 cannot have sin(im) = 0
    have him_lt : |(lambertW k x).im| < R := by
      refine lt_of_le_of_ne him_le ?_
      intro heq
      have hspec := (lambertW_spec k hx).2
      by_cases h0 : k = 0
      · simp only [h0, ↓reduceIte] at hspec; rw [h0, hspec.1, abs_zero] at heq; linarith
      · by_cases h1 : k = -1
        · simp only [h1, ↓reduceIte] at hspec; rw [h1, hspec.1, abs_zero] at heq; linarith
        · simp only [h0, h1, ↓reduceIte] at hspec
          split_ifs at hspec with hp
          · have hlt := hspec.2
            have him_pos : 0 < (lambertW k x).im := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
              nlinarith [hspec.1, Real.pi_pos]
            rw [abs_of_pos him_pos] at heq
            have hmod : (lambertW k x).im = (2 * (N : ℝ)) * Real.pi := by dsimp [R] at heq; linarith
            -- Compare with Ioo (2kπ) ((2k+1)π)
            have hA : 2 * (k : ℝ) < 2 * (N : ℝ) :=
              lt_of_mul_lt_mul_right (by linarith [hspec.1, hmod]) Real.pi_pos.le
            have hB : 2 * (N : ℝ) < 2 * (k : ℝ) + 1 :=
              lt_of_mul_lt_mul_right (by linarith [hspec.2, hmod]) Real.pi_pos.le
            have : (2 * k : ℤ) < 2 * N := by exact_mod_cast hA
            have : (2 * N : ℤ) < 2 * k + 1 := by exact_mod_cast hB
            omega
          · have him_neg : (lambertW k x).im < 0 := by
              have hk2 : (k : ℝ) ≤ -2 := by exact_mod_cast (by omega : k ≤ -2)
              nlinarith [hspec.2, Real.pi_pos]
            rw [abs_of_neg him_neg] at heq
            have hmod : (lambertW k x).im = -(2 * (N : ℝ)) * Real.pi := by dsimp [R] at heq; linarith
            have hA : 2 * (k : ℝ) + 1 < -(2 * (N : ℝ)) :=
              lt_of_mul_lt_mul_right (by linarith [hspec.1, hmod]) Real.pi_pos.le
            have hB : -(2 * (N : ℝ)) < 2 * (k : ℝ) + 2 :=
              lt_of_mul_lt_mul_right (by linarith [hspec.2, hmod]) Real.pi_pos.le
            have : (2 * k + 1 : ℤ) < -(2 * N) := by exact_mod_cast hA
            have : -(2 * N : ℤ) < 2 * k + 2 := by exact_mod_cast hB
            omega
    have hk_in : k ∈ S := (lambertW_in_rect_iff hx hN hR_exp k).mpr (by
      change (lambertW k x).re ∈ Ioo (-R) R ∧ (lambertW k x).im ∈ Ioo (-R) R
      exact ⟨⟨hre_gt, hre_lt⟩, abs_lt.mp him_lt⟩)
    exact hw_not_pole (Finset.mem_image_of_mem _ hk_in)
  -- Apply Cauchy-Goursat to H on [-R, R] × [-R, R]
  have hrect_zero : rectIntegral H ⟨-R, -R⟩ ⟨R, R⟩ = 0 := by
    unfold rectIntegral
    apply Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      H ⟨-R, -R⟩ ⟨R, R⟩ ↑poles poles.finite_toSet.countable
    · -- ContinuousOn H ([-R, R] × [-R, R])
      intro w hw
      have hw_rect : w ∈ Icc (-R) R ×ℂ Icc (-R) R := by
        simpa [uIcc_of_le (by linarith : -R ≤ R)] using hw
      by_cases hwp : w ∈ poles
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hwp
        exact (hH_cont_at_pole k₀ hk₀).continuousWithinAt
      · have hopen_compl : IsOpen (↑poles : Set ℂ)ᶜ := poles.finite_toSet.isClosed.isOpen_compl
        have hev : H =ᶠ[𝓝 w] fun z => F z - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (z - lambertW k x)⁻¹ := by
          filter_upwards [hopen_compl.mem_nhds hwp] with z hz
          exact hH_eq_off z hz
        have hcont_F : ContinuousAt (fun z => F z - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (z - lambertW k x)⁻¹) w := by
          refine ContinuousAt.sub ?_ ?_
          · refine Complex.continuous_exp.continuousAt.div hG_diff.continuous.continuousAt ?_
            exact hG_ne_on_rect w ⟨hw_rect, hwp⟩
          · have hsum_cont : ∀ T : Finset ℤ, (∀ k ∈ T, lambertW k x ≠ w) →
                ContinuousAt (fun z => ∑ k ∈ T, (1 / (1 + lambertW k x)) * (z - lambertW k x)⁻¹) w := by
              intro T
              induction T using Finset.induction_on with
              | empty => intro _; simp [continuousAt_const]
              | @insert k₀ T' hk₀ ih =>
                intro hT
                simp_rw [Finset.sum_insert hk₀]
                refine ContinuousAt.add ?_ (ih fun k hk => hT k (Finset.mem_insert_of_mem hk))
                refine ContinuousAt.mul continuousAt_const ?_
                refine ContinuousAt.inv₀ (continuousAt_id.sub continuousAt_const) ?_
                exact sub_ne_zero.mpr (Ne.symm (hT k₀ (Finset.mem_insert_self _ _)))
            exact hsum_cont S fun k hk heq => hwp (heq ▸ Finset.mem_image_of_mem _ hk)
        exact (hcont_F.congr hev.symm).continuousWithinAt
    · -- DifferentiableAt on open rect \ poles
      intro w hw
      have hw_open : w ∈ Ioo (-R) R ×ℂ Ioo (-R) R := by
        simpa [min_eq_left (by linarith : -R ≤ R), max_eq_right (by linarith : -R ≤ R)] using hw.1
      have hw_rect : w ∈ Icc (-R) R ×ℂ Icc (-R) R :=
        ⟨Ioo_subset_Icc_self hw_open.1, Ioo_subset_Icc_self hw_open.2⟩
      have hwp : w ∉ poles := hw.2
      have hopen_compl : IsOpen (↑poles : Set ℂ)ᶜ := poles.finite_toSet.isClosed.isOpen_compl
      have hev : H =ᶠ[𝓝 w] fun z => F z - ∑ k ∈ S, (1 / (1 + lambertW k x)) * (z - lambertW k x)⁻¹ := by
        filter_upwards [hopen_compl.mem_nhds hwp] with z hz
        exact hH_eq_off z hz
      rw [hev.differentiableAt_iff]
      refine DifferentiableAt.sub ?_ ?_
      · exact Complex.differentiable_exp.differentiableAt.div hG_diff.differentiableAt
          (hG_ne_on_rect w ⟨hw_rect, hwp⟩)
      · refine DifferentiableAt.fun_sum fun k hk => ?_
        refine DifferentiableAt.mul (differentiableAt_const _) ?_
        refine DifferentiableAt.inv (differentiableAt_id.sub_const _) ?_
        rw [sub_ne_zero]
        intro heq
        exact hwp (heq ▸ Finset.mem_image_of_mem _ hk)
  -- On the boundary of [-R, R] × [-R, R], H = F - ∑ k ∈ S, ...
  -- Show no pole lies on the boundary
  have hpoles_not_bdry :
      (∀ t ∈ uIcc (-R) R, (t : ℂ) + (-R : ℂ) * I ∉ poles) ∧
      (∀ t ∈ uIcc (-R) R, (t : ℂ) + (R : ℂ) * I ∉ poles) ∧
      (∀ s ∈ uIcc (-R) R, (R : ℂ) + (s : ℂ) * I ∉ poles) ∧
      (∀ s ∈ uIcc (-R) R, (-R : ℂ) + (s : ℂ) * I ∉ poles) := by
    have hin : ∀ k ∈ S, lambertW k x ∈ Ioo (-R) R ×ℂ Ioo (-R) R :=
      fun k hk => (lambertW_in_rect_iff hx hN hR_exp k).mp hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t _ hp; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hp
      have := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.neg_re, mul_one, mul_zero, add_zero, zero_add] at this
      linarith [(hin k hk).2.1]
    · intro t _ hp; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hp
      have := congrArg Complex.im heq
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add] at this
      linarith [(hin k hk).2.2]
    · intro s _ hp; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hp
      have := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, zero_mul] at this
      linarith [(hin k hk).1.2]
    · intro s _ hp; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hp
      have := congrArg Complex.re heq
      simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, zero_mul] at this
      linarith [(hin k hk).1.1]
  have hF_int :
      IntervalIntegrable (fun t : ℝ => F (t + (-R) * I)) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun t : ℝ => F (t + R * I)) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun s : ℝ => F (R + s * I)) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun s : ℝ => F (-R + s * I)) MeasureTheory.volume (-R) R := by
    have hcont_line : ∀ (f : ℝ → ℂ), Continuous f → (∀ t ∈ Icc (-R) R, f t ∈ Icc (-R) R ×ℂ Icc (-R) R \ ↑poles) →
        IntervalIntegrable (fun t => F (f t)) MeasureTheory.volume (-R) R := by
      intro f hf_cont hf_mem
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith : -R ≤ R)]
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      refine (Complex.continuous_exp.continuousAt.comp (hf_cont.continuousAt)).div
        (hG_diff.continuous.continuousAt.comp hf_cont.continuousAt) ?_
      exact hG_ne_on_rect (f t) (hf_mem t ht)
    refine ⟨hcont_line _ (continuous_ofReal.add continuous_const) (fun t ht => ?_),
      hcont_line _ (continuous_ofReal.add continuous_const) (fun t ht => ?_),
      hcont_line _ (continuous_const.add (continuous_ofReal.mul continuous_const)) (fun s hs => ?_),
      hcont_line _ (continuous_const.add (continuous_ofReal.mul continuous_const)) (fun s hs => ?_)⟩
    · refine ⟨⟨?_, ?_⟩, hpoles_not_bdry.1 t (by rwa [Set.uIcc_of_le (by linarith)])⟩ <;> simp [ht.1, ht.2, neg_le_self hR_pos.le]
    · refine ⟨⟨?_, ?_⟩, hpoles_not_bdry.2.1 t (by rwa [Set.uIcc_of_le (by linarith)])⟩ <;> simp [ht.1, ht.2, neg_le_self hR_pos.le]
    · refine ⟨⟨?_, ?_⟩, hpoles_not_bdry.2.2.1 s (by rwa [Set.uIcc_of_le (by linarith)])⟩ <;> simp [hs.1, hs.2, neg_le_self hR_pos.le]
    · refine ⟨⟨?_, ?_⟩, hpoles_not_bdry.2.2.2 s (by rwa [Set.uIcc_of_le (by linarith)])⟩ <;> simp [hs.1, hs.2, neg_le_self hR_pos.le]
  have hP_int : ∀ k ∈ S,
      IntervalIntegrable (fun t : ℝ => (1 / (1 + lambertW k x)) * (t + (-R) * I - lambertW k x)⁻¹) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun t : ℝ => (1 / (1 + lambertW k x)) * (t + R * I - lambertW k x)⁻¹) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun s : ℝ => (1 / (1 + lambertW k x)) * (R + s * I - lambertW k x)⁻¹) MeasureTheory.volume (-R) R ∧
      IntervalIntegrable (fun s : ℝ => (1 / (1 + lambertW k x)) * (-R + s * I - lambertW k x)⁻¹) MeasureTheory.volume (-R) R := by
    intro k hk
    have hkin := (lambertW_in_rect_iff hx hN hR_exp k).mp hk
    refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Continuous.intervalIntegrable ?_ _ _ <;>
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
    · intro h0; have := congrArg Complex.im h0; simp at this; linarith [hkin.2.1]
    · intro h0; have := congrArg Complex.im h0; simp at this; linarith [hkin.2.2]
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith [hkin.1.2]
    · intro h0; have := congrArg Complex.re h0; simp at this; linarith [hkin.1.1]
  -- Now equate rectIntegral H = rectIntegral F - ∑ k ∈ S, (1/(1+W_k)) * rectIntegral (fun w => (w - W_k)⁻¹)
  have hH_split : rectIntegral H ⟨-R, -R⟩ ⟨R, R⟩ =
      rectIntegral F ⟨-R, -R⟩ ⟨R, R⟩ -
        ∑ k ∈ S, (1 / (1 + lambertW k x)) * rectIntegral (fun w : ℂ => (w - lambertW k x)⁻¹) ⟨-R, -R⟩ ⟨R, R⟩ := by
    unfold rectIntegral
    simp only [Complex.ofReal_neg]
    have hP_sum_int : ∀ (T : Finset ℤ) (f : ℤ → ℝ → ℂ),
        (∀ k ∈ T, IntervalIntegrable (f k) MeasureTheory.volume (-R) R) →
        IntervalIntegrable (fun t => ∑ k ∈ T, f k t) MeasureTheory.volume (-R) R := by
      intro T f
      induction T using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact intervalIntegrable_const
      | @insert k₀ T' hk₀ ih =>
        intro hf
        simp_rw [Finset.sum_insert hk₀]
        exact (hf k₀ (Finset.mem_insert_self _ _)).add
          (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have e1 : (∫ t : ℝ in (-R)..R, H (t + (-R) * I)) =
        (∫ t : ℝ in (-R)..R, F (t + (-R) * I)) -
          ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ t : ℝ in (-R)..R, (t + (-R) * I - lambertW k x)⁻¹ := by
      rw [intervalIntegral.integral_congr (fun t ht => hH_eq_off _ (hpoles_not_bdry.1 t ht))]
      rw [intervalIntegral.integral_sub hF_int.1 (hP_sum_int S _ fun k hk => (hP_int k hk).1)]
      congr 1
      rw [intervalIntegral.integral_finsetSum fun k hk => (hP_int k hk).1]
      refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_const_mul _ _
    have e2 : (∫ t : ℝ in (-R)..R, H (t + R * I)) =
        (∫ t : ℝ in (-R)..R, F (t + R * I)) -
          ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ t : ℝ in (-R)..R, (t + R * I - lambertW k x)⁻¹ := by
      rw [intervalIntegral.integral_congr (fun t ht => hH_eq_off _ (hpoles_not_bdry.2.1 t ht))]
      rw [intervalIntegral.integral_sub hF_int.2.1 (hP_sum_int S _ fun k hk => (hP_int k hk).2.1)]
      congr 1
      rw [intervalIntegral.integral_finsetSum fun k hk => (hP_int k hk).2.1]
      refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_const_mul _ _
    have e3 : (∫ s : ℝ in (-R)..R, H (R + s * I)) =
        (∫ s : ℝ in (-R)..R, F (R + s * I)) -
          ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ s : ℝ in (-R)..R, (R + s * I - lambertW k x)⁻¹ := by
      rw [intervalIntegral.integral_congr (fun s hs => hH_eq_off _ (hpoles_not_bdry.2.2.1 s hs))]
      rw [intervalIntegral.integral_sub hF_int.2.2.1 (hP_sum_int S _ fun k hk => (hP_int k hk).2.2.1)]
      congr 1
      rw [intervalIntegral.integral_finsetSum fun k hk => (hP_int k hk).2.2.1]
      refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_const_mul _ _
    have e4 : (∫ s : ℝ in (-R)..R, H (-R + s * I)) =
        (∫ s : ℝ in (-R)..R, F (-R + s * I)) -
          ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ s : ℝ in (-R)..R, (-R + s * I - lambertW k x)⁻¹ := by
      rw [intervalIntegral.integral_congr (fun s hs => hH_eq_off _ (hpoles_not_bdry.2.2.2 s hs))]
      rw [intervalIntegral.integral_sub hF_int.2.2.2 (hP_sum_int S _ fun k hk => (hP_int k hk).2.2.2)]
      congr 1
      rw [intervalIntegral.integral_finsetSum fun k hk => (hP_int k hk).2.2.2]
      refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_const_mul _ _
    rw [e1, e2, e3, e4]
    have hsum3 : I • ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ s : ℝ in (-R)..R, (↑R + ↑s * I - lambertW k x)⁻¹ =
        ∑ k ∈ S, (1 / (1 + lambertW k x)) * (I • ∫ s : ℝ in (-R)..R, (↑R + ↑s * I - lambertW k x)⁻¹) := by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hsum4 : I • ∑ k ∈ S, (1 / (1 + lambertW k x)) * ∫ s : ℝ in (-R)..R, (-↑R + ↑s * I - lambertW k x)⁻¹ =
        ∑ k ∈ S, (1 / (1 + lambertW k x)) * (I • ∫ s : ℝ in (-R)..R, (-↑R + ↑s * I - lambertW k x)⁻¹) := by
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [smul_sub, smul_sub, hsum3, hsum4]
    simp only [smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hrect_zero] at hH_split
  have hrect_F : rectIntegral F ⟨-R, -R⟩ ⟨R, R⟩ =
      ∑ k ∈ S, (1 / (1 + lambertW k x)) * rectIntegral (fun w : ℂ => (w - lambertW k x)⁻¹) ⟨-R, -R⟩ ⟨R, R⟩ :=
    (sub_eq_zero.mp hH_split.symm)
  rw [hrect_F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hin := (lambertW_in_rect_iff hx hN hR_exp k).mp hk
  rw [rectIntegral_sub_inv hin.1 hin.2]
  ring

/-! ### Part 4: Contour integral asymptotics as `N → ∞` -/

private lemma exp_two_pi_nat_mul_I (N : ℕ) :
    Complex.exp ((2 * Real.pi * N : ℝ) * I) = 1 := by
  have h : ((2 * Real.pi * N : ℝ) : ℂ) * I = (N : ℕ) * (2 * Real.pi * I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private lemma exp_neg_two_pi_nat_mul_I (N : ℕ) :
    Complex.exp ((-(2 * Real.pi * N) : ℝ) * I) = 1 := by
  have h : ((-(2 * Real.pi * N) : ℝ) : ℂ) * I = -(((2 * Real.pi * N : ℝ) : ℂ) * I) := by
    push_cast; ring
  rw [h, Complex.exp_neg, exp_two_pi_nat_mul_I, inv_one]

private lemma tendsto_rectIntegral_asymptotic {x : ℝ} (hx : x ∈ Ioo (-Real.exp (-1)) 0) :
    Tendsto
      (fun N : ℕ =>
        rectIntegral (fun w : ℂ => Complex.exp w / (w * Complex.exp w - (x : ℂ)))
          ⟨-(2 * Real.pi * N), -(2 * Real.pi * N)⟩ ⟨2 * Real.pi * N, 2 * Real.pi * N⟩)
      atTop (𝓝 (Real.pi * I)) := by
  -- Use R = 2 * π * N; eventually 2 * R * exp(-R) ≤ (-x)/2 and R ≥ 1
  set F : ℂ → ℂ := fun w => Complex.exp w / (w * Complex.exp w - (x : ℂ))
  have hx_pos : 0 < -x := neg_pos.mpr hx.2
  have hR_tendsto : Tendsto (fun N : ℕ => 2 * Real.pi * (N : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  -- 1. Left edge → 0
  have hleft : Tendsto (fun N : ℕ =>
      I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (-(2 * Real.pi * N) + s * I))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : Tendsto (fun N : ℕ => 4 * (2 * Real.pi * N) * Real.exp (-(2 * Real.pi * N)) / (-x))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
        simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h1 : Tendsto (fun R : ℝ => 4 * (R * Real.exp (-R)) / (-x)) atTop (𝓝 (4 * 0 / (-x))) :=
        (h0.const_mul 4).div_const (-x)
      rw [mul_zero, zero_div] at h1
      exact (h1.comp hR_tendsto).congr (fun N => by dsimp; ring)
    refine squeeze_zero' ?_ ?_ hbound
    · exact Eventually.of_forall (fun _ => norm_nonneg _)
    · have hpow1 : Tendsto (fun R : ℝ => R * Real.exp (-R)) atTop (𝓝 0) := by
        simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      filter_upwards [hR_tendsto.eventually (eventually_ge_atTop 1),
        (hpow1.comp hR_tendsto).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < -x / 4))] with N hR1 hR_small
      set R : ℝ := 2 * Real.pi * N
      have hR_pos : 0 < R := by linarith
      have hR_exp : 2 * R * Real.exp (-R) < -x / 2 := by
        have : R * Real.exp (-R) < -x / 4 := hR_small
        linarith
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      have hint_le : ‖∫ s : ℝ in (-R)..R, F (-R + s * I)‖ ≤
          (2 * R / (-x / 2)) * Real.exp (-R) := by
        have hpt : ∀ s ∈ Ι (-R) R, ‖F ((-R : ℂ) + (s : ℝ) * I)‖ ≤ Real.exp (-R) / (-x / 2) := by
          intro s hs
          rw [uIoc_of_le (by linarith)] at hs
          have hrew : (-R : ℂ) + (s : ℝ) * I = ((-R : ℝ) : ℂ) + (s : ℝ) * I := by simp
          rw [hrew]
          have hnum : ‖Complex.exp ((-R : ℝ) + (s : ℝ) * I)‖ = Real.exp (-R) := by
            rw [Complex.norm_exp]; simp
          have hnorm_w : ‖((-R : ℝ) : ℂ) + (s : ℝ) * I‖ ≤ 2 * R := by
            have := Complex.norm_le_abs_re_add_abs_im (((-R : ℝ) : ℂ) + (s : ℝ) * I)
            have hre_abs : |((-R : ℝ) + (s : ℝ) * I).re| = R := by
              simp [abs_of_nonneg hR_pos.le]
            have him_abs : |((-R : ℝ) + (s : ℝ) * I).im| ≤ R := by
              simp [abs_le, hs.1.le, hs.2]
            linarith
          have hmul_le : ‖(((-R : ℝ) : ℂ) + (s : ℝ) * I) * Complex.exp ((-R : ℝ) + (s : ℝ) * I)‖ ≤ 2 * R * Real.exp (-R) := by
            rw [norm_mul, hnum]
            exact mul_le_mul_of_nonneg_right hnorm_w (Real.exp_pos _).le
          have hden_ge : -x / 2 ≤ ‖(((-R : ℝ) : ℂ) + (s : ℝ) * I) * Complex.exp ((-R : ℝ) + (s : ℝ) * I) - (x : ℂ)‖ := by
            have h1 := norm_le_norm_add_norm_sub' (x : ℂ)
              ((((-R : ℝ) : ℂ) + (s : ℝ) * I) * Complex.exp ((-R : ℝ) + (s : ℝ) * I))
            rw [norm_sub_rev] at h1
            have hnx : ‖(x : ℂ)‖ = -x := by
              rw [Complex.norm_real, Real.norm_of_nonpos hx.2.le]
            linarith
          dsimp [F]
          rw [norm_div, hnum]
          exact div_le_div₀ (Real.exp_pos _).le le_rfl (by linarith) hden_ge
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        have hlen : |R - (-R)| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
        rw [hlen] at hni
        exact hni.trans_eq (show Real.exp (-R) / (-x / 2) * (2 * R) =
          (2 * R / (-x / 2)) * Real.exp (-R) by ring)
      have hint_eq : (∫ s : ℝ in (-R)..R, F (-(2 * Real.pi * N) + s * I)) =
          ∫ s : ℝ in (-R)..R, F (-R + s * I) := by
        simp only [R, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      rw [hint_eq]
      exact hint_le.trans_eq (by ring)
  -- 2. Right edge → π * I / 2
  have hright : Tendsto (fun N : ℕ =>
      I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (2 * Real.pi * N + s * I))
      atTop (𝓝 (Real.pi * I / 2)) := by
    -- Compare F(R + sI) with (R + sI)⁻¹
    have hcomp : ∀ (R : ℝ), 0 < R →
        I • (∫ s : ℝ in (-R)..R, ((R : ℂ) + (s : ℂ) * I)⁻¹) = (Real.pi * I / 2 : ℂ) := by
      intro R hR
      -- Exactly the vertical helper from Part 2, or directly via log & arctan!
      have hsplit : ∀ s : ℝ, ((R : ℂ) + (s : ℂ) * I)⁻¹ =
          ((R / (R ^ 2 + s ^ 2) : ℝ) : ℂ) + ((-s / (R ^ 2 + s ^ 2) : ℝ) : ℂ) * I := by
        intro s
        have hden : R ^ 2 + s ^ 2 ≠ 0 := by positivity
        have hdenC : ((R : ℂ) + (s : ℂ) * I) ≠ 0 := by
          intro h0; have := congrArg Complex.re h0; simp at this; linarith
        rw [inv_eq_one_div, div_eq_iff hdenC]
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_im, mul_one, zero_add,
            Complex.one_re, add_zero]
          field_simp [hden]; ring
        · simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.mul_re,
            mul_one, zero_add, Complex.one_im, add_zero]
          field_simp [hden]; ring
      have hint : IntervalIntegrable (fun s : ℝ => ((R : ℂ) + (s : ℂ) * I)⁻¹) MeasureTheory.volume (-R) R := by
        refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun s h0 => ?_) _ _
        have := congrArg Complex.re h0; simp at this; linarith
      have hre_int := Complex.reCLM.intervalIntegral_comp_comm hint
      have him_int := Complex.imCLM.intervalIntegral_comp_comm hint
      have hre_eq : (∫ s : ℝ in (-R)..R, (((R : ℂ) + (s : ℂ) * I)⁻¹).re) = Real.pi / 2 := by
        have hfn : ∀ s : ℝ, (((R : ℂ) + (s : ℂ) * I)⁻¹).re = R / (R ^ 2 + s ^ 2) := by
          intro s; rw [hsplit s]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
        simp_rw [hfn]
        have hres : (∫ s : ℝ in (-R)..R, R / (R ^ 2 + s ^ 2)) =
            Real.arctan (R / R) - Real.arctan ((-R) / R) := by
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => Real.arctan (s / R))
            (f' := fun s : ℝ => R / (R ^ 2 + s ^ 2))
            (fun s _ => by
              have h1 : HasDerivAt (fun t : ℝ => t / R) (1 / R) s := (hasDerivAt_id s).div_const R
              have h2 := (Real.hasDerivAt_arctan (s / R)).comp s h1
              refine h2.congr_deriv ?_
              have hden : R ^ 2 + s ^ 2 ≠ 0 := by positivity
              have h1s : 1 + (s / R) ^ 2 ≠ 0 := by positivity
              field_simp [hR.ne', hden, h1s])
            (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun s => by positivity) _ _)
        rw [hres, div_self hR.ne', neg_div, div_self hR.ne', Real.arctan_neg, Real.arctan_one]
        ring
      have him_eq : (∫ s : ℝ in (-R)..R, (((R : ℂ) + (s : ℂ) * I)⁻¹).im) = 0 := by
        have hfn : ∀ s : ℝ, (((R : ℂ) + (s : ℂ) * I)⁻¹).im = -s / (R ^ 2 + s ^ 2) := by
          intro s; rw [hsplit s]
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
        simp_rw [hfn]
        have hres : (∫ s : ℝ in (-R)..R, -s / (R ^ 2 + s ^ 2)) =
            ((-1 / 2 : ℝ) * Real.log (R ^ 2 + R ^ 2)) - ((-1 / 2 : ℝ) * Real.log (R ^ 2 + (-R) ^ 2)) := by
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun s : ℝ => (-1 / 2 : ℝ) * Real.log (R ^ 2 + s ^ 2))
            (f' := fun s : ℝ => -s / (R ^ 2 + s ^ 2))
            (fun s _ => by
              have hden : 0 < R ^ 2 + s ^ 2 := by positivity
              have h1 : HasDerivAt (fun t : ℝ => R ^ 2 + t ^ 2) (2 * s) s := by
                simpa using ((hasDerivAt_pow 2 s).const_add (R ^ 2))
              have h2 := (h1.log hden.ne').const_mul (-1 / 2 : ℝ)
              refine h2.congr_deriv ?_
              field_simp [hden.ne'])
            (Continuous.intervalIntegrable (continuous_neg.div (by fun_prop) fun s => by positivity) _ _)
        rw [hres, neg_sq]
        ring
      simp only [Complex.reCLM_apply] at hre_int
      simp only [Complex.imCLM_apply] at him_int
      rw [hre_int] at hre_eq
      rw [him_int] at him_eq
      apply Complex.ext
      · simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          zero_sub, Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          zero_div]
        linarith [him_eq]
      · simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
          add_zero, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im, zero_add]
        linarith [hre_eq]
    have hdiff : Tendsto (fun N : ℕ =>
        I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N),
          (F (2 * Real.pi * N + s * I) - ((2 * Real.pi * N : ℂ) + s * I)⁻¹))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hbound : Tendsto (fun N : ℕ =>
          4 * (-x) * Real.exp (-(2 * Real.pi * N))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero
        have h1 := (h0.comp hR_tendsto).const_mul (4 * (-x))
        simpa using h1
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
      filter_upwards [hR_tendsto.eventually (eventually_ge_atTop 2),
        ((Real.tendsto_exp_neg_atTop_nhds_zero).comp hR_tendsto).eventually
          (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (-x)))] with N hR2 hR_small
      set R : ℝ := 2 * Real.pi * N
      have hR_pos : 0 < R := by linarith
      have hx_exp : (-x) * Real.exp (-R) < 1 := by
        have hlt : Real.exp (-R) < (-x)⁻¹ := by simpa [one_div, R] using hR_small
        exact (mul_lt_mul_of_pos_left hlt hx_pos).trans_eq (mul_inv_cancel₀ hx_pos.ne')
      rw [smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      have hpt : ∀ s ∈ Ι (-R) R,
          ‖F ((R : ℂ) + (s : ℝ) * I) - ((R : ℂ) + (s : ℝ) * I)⁻¹‖ ≤
            2 * (-x) * Real.exp (-R) / R := by
        intro s _
        set z : ℂ := (R : ℂ) + (s : ℝ) * I
        have hz_re : z.re = R := by simp [z]
        have hz_norm : R ≤ ‖z‖ := by
          have := Complex.abs_re_le_norm z
          rwa [hz_re, abs_of_pos hR_pos] at this
        have hz_ne : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz_norm; linarith
        have hexp_ne : Complex.exp z ≠ 0 := Complex.exp_ne_zero z
        have hden_ge : R / 2 ≤ ‖z - (x : ℂ) * Complex.exp (-z)‖ := by
          have hexp_neg : ‖(x : ℂ) * Complex.exp (-z)‖ = (-x) * Real.exp (-R) := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos hx.2.le, Complex.norm_exp]
            simp [z]
          have htri := norm_le_norm_add_norm_sub' z ((x : ℂ) * Complex.exp (-z))
          linarith
        have hden_ne : z * Complex.exp z - (x : ℂ) ≠ 0 := by
          intro h0
          have h1 : z - (x : ℂ) * Complex.exp (-z) =
              (z * Complex.exp z - (x : ℂ)) * Complex.exp (-z) := by
            rw [sub_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
          rw [h1, h0, zero_mul, norm_zero] at hden_ge
          linarith
        have heq_diff : F z - z⁻¹ = ((x : ℂ) * Complex.exp (-z)) / (z * (z - (x : ℂ) * Complex.exp (-z))) := by
          dsimp [F]
          have hden_ne' : Complex.exp z * z - (x : ℂ) ≠ 0 := by rwa [mul_comm]
          have hfac : z - (x : ℂ) * Complex.exp (-z) = (z * Complex.exp z - (x : ℂ)) / Complex.exp z := by
            rw [Complex.exp_neg]
            field_simp [hexp_ne]
          rw [hfac, Complex.exp_neg]
          field_simp [hz_ne, hexp_ne, hden_ne, hden_ne']
          ring
        rw [heq_diff, norm_div, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonpos hx.2.le, Complex.norm_exp]
        have hre_neg : (-z).re = -R := by simp [z]
        rw [hre_neg]
        calc (-x) * Real.exp (-R) / (‖z‖ * ‖z - (x : ℂ) * Complex.exp (-z)‖)
            ≤ (-x) * Real.exp (-R) / (R * (R / 2)) := by
              refine div_le_div_of_nonneg_left (mul_nonneg hx_pos.le (Real.exp_pos _).le)
                (by positivity) (mul_le_mul hz_norm hden_ge (by linarith) (norm_nonneg z))
          _ = (2 * (-x) * Real.exp (-R) / R) / R := by ring
          _ ≤ 2 * (-x) * Real.exp (-R) / R := by
              refine div_le_self (by positivity) (by linarith)
      have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      have hlen : |R - (-R)| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hlen] at hni
      have heqR : (R : ℂ) = 2 * Real.pi * N := by
        simp only [R, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      have hni' : ‖∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N),
          (F (2 * Real.pi * N + s * I) - ((2 * Real.pi * N : ℂ) + s * I)⁻¹)‖ ≤
          2 * (-x) * Real.exp (-R) / R * (2 * R) := by
        simp only [← heqR]
        exact hni
      have hN_ne : (N : ℝ) ≠ 0 := fun h0 => by simp [R, h0] at hR_pos
      refine hni'.trans_eq ?_
      dsimp only [R]
      field_simp [hR_pos.ne', hN_ne]
      ring
    -- Combine hcomp and hdiff!
    have hmain : ∀ᶠ N : ℕ in atTop,
        I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (2 * Real.pi * N + s * I) =
          (Real.pi * I / 2 : ℂ) +
          I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N),
            (F (2 * Real.pi * N + s * I) - ((2 * Real.pi * N : ℂ) + s * I)⁻¹) := by
      filter_upwards [hR_tendsto.eventually (eventually_gt_atTop 0)] with N hR_pos
      set R : ℝ := 2 * Real.pi * N
      have heqR : (R : ℂ) = 2 * Real.pi * N := by
        simp only [R, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      have hF_int : IntervalIntegrable (fun s : ℝ => F (R + s * I)) MeasureTheory.volume (-R) R := by
        refine Continuous.intervalIntegrable ?_ _ _
        refine (Complex.continuous_exp.comp (by fun_prop)).div (by fun_prop) fun s => ?_
        -- Wait: G (R + s * I) ≠ 0 because Re(R + sI) = R > 0 and all roots have Re < 0!
        intro h0
        obtain ⟨k, hk_eq⟩ := lambertW_exhaustive hx (sub_eq_zero.mp h0)
        have hre := congrArg Complex.re hk_eq
        simp at hre
        linarith [lambertW_re_neg k hx]
      have hI_int : IntervalIntegrable (fun s : ℝ => ((R : ℂ) + s * I)⁻¹) MeasureTheory.volume (-R) R := by
        refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun s h0 => ?_) _ _
        have := congrArg Complex.re h0; simp at this; linarith
      simp_rw [heqR] at hF_int hI_int
      rw [intervalIntegral.integral_sub hF_int hI_int, smul_sub, ← heqR, hcomp R hR_pos]
      ring
    have hlim : Tendsto (fun N : ℕ => (Real.pi * I / 2 : ℂ) +
        I • ∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N),
          (F (2 * Real.pi * N + s * I) - ((2 * Real.pi * N : ℂ) + s * I)⁻¹))
        atTop (𝓝 ((Real.pi * I / 2 : ℂ) + 0)) :=
      tendsto_const_nhds.add hdiff
    rw [add_zero] at hlim
    exact hlim.congr' (hmain.mono fun _ h => h.symm)
  -- 3. Bottom - Top edges → π * I / 2
  have hhoriz : Tendsto (fun N : ℕ =>
      (∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (u + (-(2 * Real.pi * N) : ℝ) * I)) -
      (∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (u + (2 * Real.pi * N : ℝ) * I)))
      atTop (𝓝 (Real.pi * I / 2)) := by
    let integrand : ℝ → ℝ → ℝ := fun R u =>
      2 * R * Real.exp (2 * u) / ((u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u))
    have hR_pos_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ (N : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop 1)
    have hdiff_eq : ∀ᶠ N : ℕ in atTop,
        (∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (u + (-(2 * Real.pi * N) : ℝ) * I)) -
        (∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (u + (2 * Real.pi * N : ℝ) * I)) =
          ((∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), integrand (2 * Real.pi * N) u : ℝ) : ℂ) * I := by
      filter_upwards [hR_pos_ev] with N hN1
      set R : ℝ := 2 * Real.pi * N
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hden_pos : ∀ u : ℝ, 0 < (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) := by
        intro u; positivity
      have hne_p : ∀ u : ℝ, ((u : ℂ) + (R : ℂ) * I) * Complex.exp ((u : ℂ) + (R : ℂ) * I) - (x : ℂ) ≠ 0 := by
        intro u h0
        have hexp_p : Complex.exp ((u : ℂ) + (R : ℂ) * I) = (Real.exp u : ℂ) := by
          rw [Complex.exp_add, exp_two_pi_nat_mul_I, mul_one, Complex.ofReal_exp]
        rw [hexp_p] at h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, sub_zero] at him
        have : R * Real.exp u ≠ 0 := mul_ne_zero hR_pos.ne' (Real.exp_pos u).ne'
        exact this him
      have hne_m : ∀ u : ℝ, ((u : ℂ) + (-R : ℝ) * I) * Complex.exp ((u : ℂ) + (-R : ℝ) * I) - (x : ℂ) ≠ 0 := by
        intro u h0
        have hexp_m : Complex.exp ((u : ℂ) + (-R : ℝ) * I) = (Real.exp u : ℂ) := by
          rw [Complex.exp_add, exp_neg_two_pi_nat_mul_I, mul_one, Complex.ofReal_exp]
        rw [hexp_m] at h0
        have him := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.I_im,
          Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add, sub_zero,
          Complex.ofReal_neg] at him
        have : (-R) * Real.exp u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hR_pos.ne') (Real.exp_pos u).ne'
        exact this him
      have hi1 : IntervalIntegrable (fun u : ℝ => F (u + (-R : ℝ) * I)) MeasureTheory.volume (-R) R :=
        Continuous.intervalIntegrable (Complex.continuous_exp.comp (by fun_prop) |>.div (by fun_prop) hne_m) (-R) R
      have hi2 : IntervalIntegrable (fun u : ℝ => F (u + (R : ℝ) * I)) MeasureTheory.volume (-R) R :=
        Continuous.intervalIntegrable (Complex.continuous_exp.comp (by fun_prop) |>.div (by fun_prop) hne_p) (-R) R
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hpt : ∀ u : ℝ, F (u + (-R : ℝ) * I) - F (u + (R : ℝ) * I) = (integrand R u : ℂ) * I := by
        intro u
        have hexp_p : Complex.exp ((u : ℂ) + (R : ℂ) * I) = (Real.exp u : ℂ) := by
          rw [Complex.exp_add, exp_two_pi_nat_mul_I, mul_one, Complex.ofReal_exp]
        have hexp_m : Complex.exp ((u : ℂ) + (-R : ℝ) * I) = (Real.exp u : ℂ) := by
          rw [Complex.exp_add, exp_neg_two_pi_nat_mul_I, mul_one, Complex.ofReal_exp]
        have hp' := hne_p u
        have hm' := hne_m u
        dsimp [F, integrand]
        rw [hexp_p] at hp' ⊢
        rw [hexp_m] at hm' ⊢
        have hD : ((u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) : ℂ) ≠ 0 := by
          exact_mod_cast (hden_pos u).ne'
        have hexp2 : Real.exp (2 * u) = Real.exp u * Real.exp u := by
          rw [two_mul, Real.exp_add]
        have hm_eq : ((u : ℂ) + ((-R : ℝ) : ℂ) * I) * (Real.exp u : ℂ) - (x : ℂ) =
            ((u * Real.exp u - x : ℝ) : ℂ) - (R * Real.exp u : ℂ) * I := by
          push_cast; ring
        have hp_eq : ((u : ℂ) + (R : ℂ) * I) * (Real.exp u : ℂ) - (x : ℂ) =
            ((u * Real.exp u - x : ℝ) : ℂ) + (R * Real.exp u : ℂ) * I := by
          push_cast; ring
        have hmul_den :
            (((u * Real.exp u - x : ℝ) : ℂ) - (R * Real.exp u : ℂ) * I) *
              (((u * Real.exp u - x : ℝ) : ℂ) + (R * Real.exp u : ℂ) * I) =
              ((u * Real.exp u - x : ℝ) : ℂ) ^ 2 + (R : ℂ) ^ 2 * ((Real.exp (2 * u) : ℝ) : ℂ) := by
          rw [hexp2]
          push_cast
          ring_nf
          simp only [Complex.I_sq]
          ring
        rw [div_sub_div _ _ hm' hp', hm_eq, hp_eq, hmul_den]
        have hnum :
            (Real.exp u : ℂ) * (((u * Real.exp u - x : ℝ) : ℂ) + (R * Real.exp u : ℂ) * I) -
              (((u * Real.exp u - x : ℝ) : ℂ) - (R * Real.exp u : ℂ) * I) * (Real.exp u : ℂ) =
              (2 * (R : ℂ) * ((Real.exp (2 * u) : ℝ) : ℂ)) * I := by
          rw [hexp2]
          push_cast
          ring
        rw [hnum]
        push_cast
        ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_mul_const, ← intervalIntegral.integral_ofReal]
    -- Now prove the real integral tends to π / 2!
    have hreal_lim : Tendsto (fun N : ℕ => ∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N),
        integrand (2 * Real.pi * N) u) atTop (𝓝 (Real.pi / 2)) := by
      -- Split into [-R, 0] → 0 and [0, R] → π / 2
      have hneg_part : Tendsto (fun N : ℕ => ∫ u : ℝ in (-(2 * Real.pi * N))..0,
          integrand (2 * Real.pi * N) u) atTop (𝓝 0) := by
        -- Upper bound by 4 / (x^2 * R^3) + 4 * log R / R
        have hlog_lim : Tendsto (fun R : ℝ => Real.log R / R) atTop (𝓝 0) :=
          Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        have hub : Tendsto (fun N : ℕ =>
            4 / (x ^ 2 * (2 * Real.pi * N) ^ 3) + 4 * (Real.log (2 * Real.pi * N) / (2 * Real.pi * N)))
            atTop (𝓝 (0 + 4 * 0)) := by
          refine Tendsto.add ?_ ((hlog_lim.comp hR_tendsto).const_mul 4)
          refine tendsto_const_nhds.div_atTop ?_
          exact ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hR_tendsto).const_mul_atTop (sq_pos_of_ne_zero hx.2.ne)
        rw [mul_zero, add_zero] at hub
        refine squeeze_zero' ?_ ?_ hub
        · filter_upwards [hR_tendsto.eventually (eventually_gt_atTop 0)] with N hR_pos
          apply intervalIntegral.integral_nonneg (by linarith)
          intro u _
          dsimp [integrand]; positivity
        · -- Bound on [-R, -2 log R] and [-2 log R, 0]
          filter_upwards [hR_tendsto.eventually (eventually_ge_atTop (max 8 (2 / (-x)))),
            (hlog_lim.comp hR_tendsto).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with N hR_big hlog_small
          set R : ℝ := 2 * Real.pi * N
          have hR8 : 8 ≤ R := le_trans (le_max_left _ _) hR_big
          have hR_pos : 0 < R := by linarith
          have hRx : 2 / (-x) ≤ R := le_trans (le_max_right _ _) hR_big
          have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
          have h2log_lt_R : 2 * Real.log R < R := by
            have : Real.log R / R < 1 / 4 := hlog_small
            rw [div_lt_iff₀ hR_pos] at this
            linarith
          set c : ℝ := -(2 * Real.log R)
          have hc_neg : c < 0 := by linarith
          have hc_gt : -R < c := by linarith
          have hint_neg : IntervalIntegrable (integrand R) MeasureTheory.volume (-R) c := by
            refine Continuous.intervalIntegrable ?_ _ _
            exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).div
              (by fun_prop) fun u => (by positivity : (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) ≠ 0)
          have hint_mid : IntervalIntegrable (integrand R) MeasureTheory.volume c 0 := by
            refine Continuous.intervalIntegrable ?_ _ _
            exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).div
              (by fun_prop) fun u => (by positivity : (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) ≠ 0)
          rw [← intervalIntegral.integral_add_adjacent_intervals hint_neg hint_mid]
          have hpart1 : ∫ u : ℝ in (-R)..c, integrand R u ≤ 4 / (x ^ 2 * R ^ 3) := by
            have hpt : ∀ u ∈ Icc (-R) c, integrand R u ≤ (8 * R / x ^ 2) * Real.exp (2 * u) := by
              intro u hu
              have hu_abs : |u| ≤ R := abs_le.mpr ⟨hu.1, hu.2.trans (hc_neg.le.trans hR_pos.le)⟩
              have hexp_sq : Real.exp u ≤ 1 / R ^ 2 := by
                have h1 : u ≤ -2 * Real.log R := by linarith [hu.2]
                have h2 := Real.exp_le_exp.mpr h1
                have h3 : Real.exp (-2 * Real.log R) = 1 / R ^ 2 := by
                  rw [show (-2 : ℝ) * Real.log R = (-Real.log R) + (-Real.log R) by ring,
                    Real.exp_add, Real.exp_neg, Real.exp_log hR_pos]
                  ring
                linarith
              have hue_abs : |u * Real.exp u| ≤ 1 / R := by
                rw [abs_mul, abs_of_pos (Real.exp_pos u)]
                calc |u| * Real.exp u ≤ R * (1 / R ^ 2) :=
                      mul_le_mul hu_abs hexp_sq (Real.exp_pos _).le hR_pos.le
                  _ = 1 / R := by field_simp [hR_pos.ne']
              have hue_le : |u * Real.exp u| ≤ (-x) / 2 := by
                have : 1 / R ≤ (-x) / 2 := by
                  rw [div_le_div_iff₀ hR_pos (by norm_num)]
                  have := (div_le_iff₀ hx_pos).mp hRx
                  linarith
                exact hue_abs.trans this
              have hsub_ge : (-x) / 2 ≤ |u * Real.exp u - x| := by
                have := abs_sub_abs_le_abs_sub x (u * Real.exp u)
                rw [abs_of_nonpos hx.2.le, abs_sub_comm] at this
                linarith
              have hden_ge : x ^ 2 / 4 ≤ (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) := by
                have h1 : x ^ 2 / 4 ≤ |u * Real.exp u - x| ^ 2 := by
                  nlinarith [sq_abs (u * Real.exp u - x)]
                rw [sq_abs] at h1
                linarith [mul_nonneg (sq_nonneg R) (Real.exp_pos (2 * u)).le]
              dsimp [integrand]
              have hnum_nonneg : 0 ≤ 2 * R * Real.exp (2 * u) := by positivity
              calc 2 * R * Real.exp (2 * u) / ((u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u))
                  ≤ 2 * R * Real.exp (2 * u) / (x ^ 2 / 4) :=
                    div_le_div_of_nonneg_left hnum_nonneg
                      (div_pos (sq_pos_of_ne_zero hx.2.ne) (by norm_num)) hden_ge
                _ = (8 * R / x ^ 2) * Real.exp (2 * u) := by ring
            have hmono1 : ∫ u : ℝ in (-R)..c, integrand R u ≤
                ∫ u : ℝ in (-R)..c, (8 * R / x ^ 2) * Real.exp (2 * u) := by
              apply intervalIntegral.integral_mono_on hc_gt.le hint_neg
              · exact Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))) _ _
              · exact hpt
            have hcalc1 : ∫ u : ℝ in (-R)..c, (8 * R / x ^ 2) * Real.exp (2 * u) =
                (4 * R / x ^ 2) * (Real.exp (2 * c) - Real.exp (2 * (-R))) := by
              rw [intervalIntegral.integral_const_mul]
              have hftc : ∫ u : ℝ in (-R)..c, Real.exp (2 * u) =
                  (1 / 2 * Real.exp (2 * c)) - (1 / 2 * Real.exp (2 * (-R))) := by
                exact intervalIntegral.integral_eq_sub_of_hasDerivAt
                  (f := fun u : ℝ => 1 / 2 * Real.exp (2 * u))
                  (f' := fun u : ℝ => Real.exp (2 * u))
                  (fun u _ => by
                    have h := ((Real.hasDerivAt_exp (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).const_mul (1 / 2 : ℝ)
                    exact h.congr_deriv (by ring))
                  (Continuous.intervalIntegrable (Real.continuous_exp.comp (by fun_prop)) _ _)
              rw [hftc]; ring
            have hexp_2c : Real.exp (2 * c) = 1 / R ^ 4 := by
              have h1 : 2 * c = (-Real.log R) + (-Real.log R) + (-Real.log R) + (-Real.log R) := by
                dsimp [c]; ring
              rw [h1, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hR_pos]
              ring
            have hle_final : (4 * R / x ^ 2) * (Real.exp (2 * c) - Real.exp (2 * (-R))) ≤
                4 / (x ^ 2 * R ^ 3) := by
              rw [hexp_2c]
              have hexp_pos : 0 < Real.exp (2 * (-R)) := Real.exp_pos _
              calc (4 * R / x ^ 2) * (1 / R ^ 4 - Real.exp (2 * (-R)))
                  ≤ (4 * R / x ^ 2) * (1 / R ^ 4) := by
                    apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = 4 / (x ^ 2 * R ^ 3) := by field_simp [hR_pos.ne', hx.2.ne]
            linarith
          have hpart2 : ∫ u : ℝ in c..0, integrand R u ≤ 4 * (Real.log R / R) := by
            have hpt : ∀ u ∈ Icc c 0, integrand R u ≤ 2 / R := by
              intro u _
              dsimp [integrand]
              have hden_ge : R ^ 2 * Real.exp (2 * u) ≤ (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) :=
                le_add_of_nonneg_left (sq_nonneg _)
              have h1 : 2 * R * Real.exp (2 * u) / ((u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u)) ≤
                  2 * R * Real.exp (2 * u) / (R ^ 2 * Real.exp (2 * u)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
              have h2 : 2 * R * Real.exp (2 * u) / (R ^ 2 * Real.exp (2 * u)) = 2 / R := by
                field_simp [hR_pos.ne', (Real.exp_pos (2 * u)).ne']
              linarith
            have hmono2 : ∫ u : ℝ in c..0, integrand R u ≤ ∫ _ : ℝ in c..0, (2 / R) :=
              intervalIntegral.integral_mono_on hc_neg.le hint_mid intervalIntegrable_const hpt
            rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub] at hmono2
            have heq : (-c) * (2 / R) = 4 * (Real.log R / R) := by dsimp [c]; ring
            linarith
          linarith
      have hpos_part : Tendsto (fun N : ℕ => ∫ u : ℝ in (0 : ℝ)..(2 * Real.pi * N),
          integrand (2 * Real.pi * N) u) atTop (𝓝 (Real.pi / 2)) := by
        -- Compare with ∫_0^R 2 * R / (u^2 + R^2) = 2 * arctan(1) = π / 2
        have hbase : ∀ R : ℝ, 0 < R →
            (∫ u : ℝ in (0 : ℝ)..R, 2 * R / (u ^ 2 + R ^ 2)) = Real.pi / 2 := by
          intro R hR
          have hres : (∫ u : ℝ in (0 : ℝ)..R, 2 * R / (u ^ 2 + R ^ 2)) =
              2 * Real.arctan (R / R) - 2 * Real.arctan (0 / R) := by
            exact intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun u : ℝ => 2 * Real.arctan (u / R))
              (f' := fun u : ℝ => 2 * R / (u ^ 2 + R ^ 2))
              (fun u _ => by
                have h1 : HasDerivAt (fun t : ℝ => t / R) (1 / R) u := (hasDerivAt_id u).div_const R
                have h2 := ((Real.hasDerivAt_arctan (u / R)).comp u h1).const_mul 2
                refine h2.congr_deriv ?_
                have hden : u ^ 2 + R ^ 2 ≠ 0 := by positivity
                have h1u : 1 + (u / R) ^ 2 ≠ 0 := by positivity
                field_simp [hR.ne', hden, h1u]; ring)
              (Continuous.intervalIntegrable (continuous_const.div (by fun_prop) fun u => by positivity) _ _)
          rw [hres, div_self hR.ne', zero_div, Real.arctan_one, Real.arctan_zero]
          ring
        have hdiff_pos : Tendsto (fun N : ℕ =>
            (∫ u : ℝ in (0 : ℝ)..(2 * Real.pi * N), integrand (2 * Real.pi * N) u) -
            (∫ u : ℝ in (0 : ℝ)..(2 * Real.pi * N), 2 * (2 * Real.pi * N) / (u ^ 2 + (2 * Real.pi * N) ^ 2)))
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hub : Tendsto (fun N : ℕ =>
              2 * (2 * (2 * Real.pi * N) * (-x) + x ^ 2) / (2 * Real.pi * N) ^ 3) atTop (𝓝 0) := by
            have h1 : Tendsto (fun R : ℝ => 4 * (-x) / R ^ 2 + 2 * x ^ 2 / R ^ 3) atTop (𝓝 (0 + 0)) := by
              refine Tendsto.add ?_ ?_
              · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
              · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
            rw [add_zero] at h1
            exact (h1.comp hR_tendsto).congr (fun N => by
              set R : ℝ := 2 * Real.pi * N
              have : 2 * (2 * R * (-x) + x ^ 2) / R ^ 3 = 4 * (-x) / R ^ 2 + 2 * x ^ 2 / R ^ 3 := by
                by_cases hR0 : R = 0
                · simp [hR0]
                · field_simp [hR0]; ring
              exact this.symm)
          refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hub
          filter_upwards [hR_tendsto.eventually (eventually_gt_atTop 0)] with N hR_pos
          set R : ℝ := 2 * Real.pi * N
          have hi_int : IntervalIntegrable (integrand R) MeasureTheory.volume 0 R :=
            Continuous.intervalIntegrable
              ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).div
                (by fun_prop) fun u => by positivity) _ _
          have hi_base : IntervalIntegrable (fun u : ℝ => 2 * R / (u ^ 2 + R ^ 2)) MeasureTheory.volume 0 R :=
            Continuous.intervalIntegrable
              (continuous_const.div (by fun_prop) fun u => by positivity) _ _
          rw [← intervalIntegral.integral_sub hi_int hi_base]
          have hnorm_le : ‖∫ u : ℝ in (0 : ℝ)..R, (integrand R u - 2 * R / (u ^ 2 + R ^ 2))‖ ≤
              ∫ u : ℝ in (0 : ℝ)..R, (2 * (2 * R * (-x) + x ^ 2) / R ^ 3) * Real.exp (-u) := by
            have hpt : ∀ u ∈ Icc 0 R,
                |integrand R u - 2 * R / (u ^ 2 + R ^ 2)| ≤
                  (2 * (2 * R * (-x) + x ^ 2) / R ^ 3) * Real.exp (-u) := by
              intro u hu
              have hu0 : 0 ≤ u := hu.1
              have huR : u ≤ R := hu.2
              have he2 : Real.exp (2 * u) ≠ 0 := (Real.exp_pos (2 * u)).ne'
              have he_sq : Real.exp (2 * u) = Real.exp u * Real.exp u := by
                rw [two_mul, Real.exp_add]
              have he_neg : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
              have hrew : integrand R u = 2 * R / ((u - x * Real.exp (-u)) ^ 2 + R ^ 2) := by
                dsimp [integrand]
                rw [he_neg]
                have : (u * Real.exp u - x) ^ 2 + R ^ 2 * Real.exp (2 * u) =
                    ((u - x * (Real.exp u)⁻¹) ^ 2 + R ^ 2) * Real.exp (2 * u) := by
                  rw [he_sq]
                  calc (u * Real.exp u - x) ^ 2 + R ^ 2 * (Real.exp u * Real.exp u)
                      = (Real.exp u * (u - x * (Real.exp u)⁻¹)) ^ 2 + R ^ 2 * (Real.exp u * Real.exp u) := by
                        congr 2; rw [mul_sub, mul_comm (Real.exp u) u, mul_left_comm (Real.exp u) x _,
                          mul_inv_cancel₀ (Real.exp_pos u).ne', mul_one]
                    _ = ((u - x * (Real.exp u)⁻¹) ^ 2 + R ^ 2) * (Real.exp u * Real.exp u) := by ring
                rw [this, mul_div_mul_right _ _ he2]
              rw [hrew]
              have hd1 : 0 < (u - x * Real.exp (-u)) ^ 2 + R ^ 2 := by positivity
              have hd2 : 0 < u ^ 2 + R ^ 2 := by positivity
              rw [div_sub_div _ _ hd1.ne' hd2.ne']
              have hnum_eq : 2 * R * (u ^ 2 + R ^ 2) - ((u - x * Real.exp (-u)) ^ 2 + R ^ 2) * (2 * R) =
                  2 * R * (2 * u * x * Real.exp (-u) - x ^ 2 * Real.exp (-2 * u)) := by
                rw [show (-2 : ℝ) * u = (-u) + (-u) by ring, Real.exp_add]
                ring
              rw [hnum_eq, abs_div, abs_of_pos (mul_pos hd1 hd2)]
              have hnum_abs : |2 * R * (2 * u * x * Real.exp (-u) - x ^ 2 * Real.exp (-2 * u))| ≤
                  2 * R * (2 * R * (-x) + x ^ 2) * Real.exp (-u) := by
                rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * R)]
                have he2u_le : Real.exp (-2 * u) ≤ Real.exp (-u) :=
                  Real.exp_le_exp.mpr (by linarith)
                have htri := abs_sub (2 * u * x * Real.exp (-u)) (x ^ 2 * Real.exp (-2 * u))
                have ha1 : |2 * u * x * Real.exp (-u)| ≤ 2 * R * (-x) * Real.exp (-u) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hu0,
                    abs_of_nonpos hx.2.le, abs_of_pos (Real.exp_pos _)]
                  gcongr
                have ha2 : |x ^ 2 * Real.exp (-2 * u)| ≤ x ^ 2 * Real.exp (-u) := by
                  rw [abs_mul, abs_of_nonneg (sq_nonneg x), abs_of_pos (Real.exp_pos _)]
                  exact mul_le_mul_of_nonneg_left he2u_le (sq_nonneg x)
                nlinarith
              have hden_ge : R ^ 4 ≤ ((u - x * Real.exp (-u)) ^ 2 + R ^ 2) * (u ^ 2 + R ^ 2) := by
                have h1 : R ^ 2 ≤ (u - x * Real.exp (-u)) ^ 2 + R ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                have h2 : R ^ 2 ≤ u ^ 2 + R ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
                nlinarith [sq_nonneg R]
              calc |2 * R * (2 * u * x * Real.exp (-u) - x ^ 2 * Real.exp (-2 * u))| /
                    (((u - x * Real.exp (-u)) ^ 2 + R ^ 2) * (u ^ 2 + R ^ 2))
                  ≤ (2 * R * (2 * R * (-x) + x ^ 2) * Real.exp (-u)) / R ^ 4 :=
                    div_le_div₀ (by positivity) hnum_abs (by positivity) hden_ge
                _ = (2 * (2 * R * (-x) + x ^ 2) / R ^ 3) * Real.exp (-u) := by
                    field_simp [hR_pos.ne']
            calc ‖∫ u : ℝ in (0 : ℝ)..R, (integrand R u - 2 * R / (u ^ 2 + R ^ 2))‖
                ≤ ∫ u : ℝ in (0 : ℝ)..R, ‖integrand R u - 2 * R / (u ^ 2 + R ^ 2)‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hR_pos.le
              _ ≤ ∫ u : ℝ in (0 : ℝ)..R, (2 * (2 * R * (-x) + x ^ 2) / R ^ 3) * Real.exp (-u) := by
                  apply intervalIntegral.integral_mono_on hR_pos.le
                  · exact (hi_int.sub hi_base).norm
                  · exact Continuous.intervalIntegrable (continuous_const.mul (Real.continuous_exp.comp continuous_neg)) _ _
                  · intro u hu; exact hpt u hu
          have hint_exp : ∫ u : ℝ in (0 : ℝ)..R, (2 * (2 * R * (-x) + x ^ 2) / R ^ 3) * Real.exp (-u) ≤
              2 * (2 * R * (-x) + x ^ 2) / R ^ 3 := by
            rw [intervalIntegral.integral_const_mul]
            have hftc : ∫ u : ℝ in (0 : ℝ)..R, Real.exp (-u) = 1 - Real.exp (-R) := by
              have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
                (f := fun u : ℝ => -Real.exp (-u)) (f' := fun u : ℝ => Real.exp (-u))
                (fun u _ => by
                  have hd := ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).neg
                  exact hd.congr_deriv (by ring))
                (Continuous.intervalIntegrable (Real.continuous_exp.comp continuous_neg) 0 R)
              rw [h, neg_zero, Real.exp_zero]; ring
            rw [hftc]
            have : 1 - Real.exp (-R) ≤ 1 := by linarith [Real.exp_pos (-R)]
            exact mul_le_of_le_one_right (by positivity) this
          exact hnorm_le.trans hint_exp
        have hlim2 : Tendsto (fun N : ℕ =>
            (Real.pi / 2) +
              ((∫ u : ℝ in (0 : ℝ)..(2 * Real.pi * N), integrand (2 * Real.pi * N) u) -
               (∫ u : ℝ in (0 : ℝ)..(2 * Real.pi * N), 2 * (2 * Real.pi * N) / (u ^ 2 + (2 * Real.pi * N) ^ 2))))
            atTop (𝓝 (Real.pi / 2 + 0)) := tendsto_const_nhds.add hdiff_pos
        rw [add_zero] at hlim2
        refine hlim2.congr' ?_
        filter_upwards [hR_tendsto.eventually (eventually_gt_atTop 0)] with N hR_pos
        rw [hbase _ hR_pos]; ring
      -- Combine [-R, 0] and [0, R]!
      have htot_real := hneg_part.add hpos_part
      rw [zero_add] at htot_real
      refine htot_real.congr' ?_
      filter_upwards [hR_pos_ev] with N hN1
      set R : ℝ := 2 * Real.pi * N
      have hi1 : IntervalIntegrable (integrand R) MeasureTheory.volume (-R) 0 :=
        Continuous.intervalIntegrable
          ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).div
            (by fun_prop) fun u => by positivity) _ _
      have hi2 : IntervalIntegrable (integrand R) MeasureTheory.volume 0 R :=
        Continuous.intervalIntegrable
          ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).div
            (by fun_prop) fun u => by positivity) _ _
      exact intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hcomplex_lim : Tendsto (fun N : ℕ =>
        ((∫ u : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), integrand (2 * Real.pi * N) u : ℝ) : ℂ) * I)
        atTop (𝓝 (((Real.pi / 2 : ℝ) : ℂ) * I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim).mul tendsto_const_nhds
    have heq_target : (((Real.pi / 2 : ℝ) : ℂ) * I) = (Real.pi * I / 2 : ℂ) := by
      push_cast; ring
    rw [heq_target] at hcomplex_lim
    exact hcomplex_lim.congr' (hdiff_eq.mono fun _ h => h.symm)
  -- Combine left, right, horiz!
  have htot := (hhoriz.add hright).sub hleft
  have hpi : (Real.pi * I / 2 : ℂ) + Real.pi * I / 2 - 0 = Real.pi * I := by ring
  rw [hpi] at htot
  refine htot.congr (fun N => ?_)
  unfold rectIntegral
  simp only [smul_eq_mul]
  have e3 : (∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (2 * Real.pi * N + s * I)) =
      ∫ y : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F ((2 * Real.pi * N : ℝ) + y * I) :=
    intervalIntegral.integral_congr fun _ _ => congrArg F (by push_cast; ring)
  have e4 : (∫ s : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F (-(2 * Real.pi * N) + s * I)) =
      ∫ y : ℝ in (-(2 * Real.pi * N))..(2 * Real.pi * N), F ((-(2 * Real.pi * N) : ℝ) + y * I) :=
    intervalIntegral.integral_congr fun _ _ => congrArg F (by push_cast; ring)
  rw [e3, e4]

end MO377012Proof

open Filter Topology MO377012Proof OMA.S_mo_377012 in
theorem OMA.solution : type_of% @OMA.S_mo_377012.main := by
  intro x hx
  have hR_tendsto : Filter.Tendsto (fun N : ℕ => 2 * Real.pi * (N : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have hR_small : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (2 * Real.pi * N) * Real.exp (-(2 * Real.pi * N)) < -x := by
    have h0_base : Filter.Tendsto (fun R : ℝ => R * Real.exp (-R)) Filter.atTop (nhds 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h0 : Filter.Tendsto (fun R : ℝ => 2 * (R * Real.exp (-R))) Filter.atTop (nhds (2 * 0)) :=
      h0_base.const_mul 2
    rw [mul_zero] at h0
    have h1 := (h0.comp hR_tendsto).eventually (Iio_mem_nhds (neg_pos.mpr hx.2))
    filter_upwards [h1] with N hN
    simpa [mul_assoc] using hN
  have h_ico : Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x))
      Filter.atTop (nhds ((1 : ℂ) / 2)) := by
    have hres_eq : ∀ᶠ N : ℕ in Filter.atTop,
        ∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x) =
          (2 * Real.pi * Complex.I)⁻¹ *
            MO377012Proof.rectIntegral
              (fun w : ℂ => Complex.exp w / (w * Complex.exp w - (x : ℂ)))
              ⟨-(2 * Real.pi * N), -(2 * Real.pi * N)⟩ ⟨2 * Real.pi * N, 2 * Real.pi * N⟩ := by
      filter_upwards [Filter.eventually_ge_atTop 1, hR_small] with N hN1 hRs
      rw [MO377012Proof.rectIntegral_residue hx hN1 hRs]
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [inv_mul_cancel_left₀ h2pi]
    have hlim := (MO377012Proof.tendsto_rectIntegral_asymptotic hx).const_mul ((2 * Real.pi * Complex.I)⁻¹)
    have hval : (2 * Real.pi * Complex.I : ℂ)⁻¹ * (Real.pi * Complex.I) = (1 : ℂ) / 2 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, Complex.I_ne_zero]
    rw [hval] at hlim
    exact hlim.congr' (hres_eq.mono fun _ h => h.symm)
  -- Add the `k = N` term, which tends to 0!
  have h_top_term : Filter.Tendsto (fun N : ℕ => (1 : ℂ) / (1 + lambertW (N : ℤ) x))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_lim : Filter.Tendsto (fun N : ℕ => (2 * Real.pi * (N : ℝ) - 1)⁻¹)
        Filter.atTop (nhds 0) :=
      (tendsto_inv_atTop_zero.comp (hR_tendsto.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))).congr
        (fun N => by simp [sub_eq_add_neg])
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hnorm_lim
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hspec := (MO377012Proof.lambertW_spec (N : ℤ) hx).2
    have hN0 : (N : ℤ) ≠ 0 := by omega
    have hN1' : (N : ℤ) ≠ -1 := by omega
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    simp only [hN0, hN1', hNpos, ↓reduceIte] at hspec
    have him_ge : 2 * (N : ℝ) * Real.pi ≤ (lambertW (N : ℤ) x).im := hspec.1.le
    have hR1 : 1 < 2 * (N : ℝ) * Real.pi := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      nlinarith [Real.pi_gt_three]
    have h1_norm : 2 * Real.pi * (N : ℝ) - 1 ≤ ‖1 + lambertW (N : ℤ) x‖ := by
      have him_abs : 2 * Real.pi * (N : ℝ) ≤ |(1 + lambertW (N : ℤ) x).im| := by
        simp only [Complex.add_im, Complex.one_im, zero_add]
        exact (by linarith : 2 * Real.pi * (N : ℝ) ≤ (lambertW (N : ℤ) x).im).trans (le_abs_self _)
      have hre := Complex.abs_im_le_norm (1 + lambertW (N : ℤ) x)
      linarith
    rw [one_div, norm_inv]
    exact inv_anti₀ (by linarith) h1_norm
  have h_sum_eq : ∀ᶠ N : ℕ in Filter.atTop,
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x) =
        (∑ k ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (1 : ℂ) / (1 + lambertW k x)) +
          (1 : ℂ) / (1 + lambertW (N : ℤ) x) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hle : -(N : ℤ) ≤ (N : ℤ) := by omega
    rw [← Finset.Ico_insert_right hle, Finset.sum_insert (Finset.right_notMem_Ico)]
    ring
  have htot := h_ico.add h_top_term
  rw [add_zero] at htot
  exact htot.congr' (h_sum_eq.mono fun _ h => h.symm)
