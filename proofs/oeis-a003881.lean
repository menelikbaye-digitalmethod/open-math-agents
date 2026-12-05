import OMAStatements.S_oeis_a003881

-- Problem: A003881: Decimal expansion of Pi/4.
-- Upstream: statements/oeis-a003881.lean (declaration OMA.S_oeis_a003881.main)
-- Credit: @astralisxx (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
--
-- Proof sketch. Let s n be the n-th coefficient of (cos - sin)⁻¹, so springer n = n! * s n.
-- (1) |s n| <= 2^n, so Σ s n z^n converges for |z| < 1/4 and equals F z = 1/(cos z - sin z).
-- (2) With D = cos - sin, Q = dslope D (π/4), K = Q⁻¹ and G = dslope K (π/4), G is holomorphic on
--     |z| < 3π/4 (the zeros of D are π/4 + kπ), and F z = (1/√2)/(π/4 - z) + G z.
-- (3) Uniqueness of power series gives s n = (1/√2)(4/π)^(n+1) + g n, where the Cauchy estimate
--     on the circle |z| = π/2 bounds |g n| <= A (2/π)^n.
-- (4) Hence s n (π/4)^(n+1) → 1/√2, so n * springer (n-1) / springer n = s (n-1) / s n → π/4.

namespace A003881Proof

open Filter Topology Finset

/-! ### Formal power series part -/

/-- coefficients of `cos - sin` over `ℚ` -/
noncomputable def c (n : ℕ) : ℚ := PowerSeries.coeff n (PowerSeries.cos ℚ - PowerSeries.sin ℚ)

/-- coefficients of `(cos - sin)⁻¹` over `ℚ` -/
noncomputable def s (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((PowerSeries.cos ℚ - PowerSeries.sin ℚ)⁻¹)

lemma c_even (k : ℕ) : c (2 * k) = (-1) ^ k / ((2 * k).factorial : ℚ) := by
  have h2 : 2 * k / 2 = k := by omega
  simp [c, PowerSeries.cos, PowerSeries.sin, PowerSeries.coeff_mk, h2]

lemma c_odd (k : ℕ) : c (2 * k + 1) = -((-1) ^ k / ((2 * k + 1).factorial : ℚ)) := by
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [c, PowerSeries.cos, PowerSeries.sin, PowerSeries.coeff_mk, h2]

lemma c_zero : c 0 = 1 := by simpa using c_even 0

lemma abs_c_le (n : ℕ) : |c n| ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [c_even, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      (by positivity)
  · rw [c_odd, abs_neg, abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
      (by positivity)

lemma constCoeff_ne : PowerSeries.constantCoeff (PowerSeries.cos ℚ - PowerSeries.sin ℚ) ≠ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  change c 0 ≠ 0
  rw [c_zero]; exact one_ne_zero

/-- the convolution identity `(cos - sin) * (cos - sin)⁻¹ = 1`, coefficientwise -/
lemma conv (n : ℕ) : ∑ p ∈ antidiagonal n, c p.1 * s p.2 = if n = 0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff n) (PowerSeries.mul_inv_cancel _ constCoeff_ne)
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one] at h
  simpa [c, s] using h

lemma conv_range (n : ℕ) :
    ∑ k ∈ range (n + 1), c k * s (n - k) = if n = 0 then 1 else 0 := by
  rw [← conv n, Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma s_zero : s 0 = 1 := by
  have := conv_range 0
  simpa [c_zero] using this

lemma s_succ (n : ℕ) : s (n + 1) = -∑ k ∈ range (n + 1), c (k + 1) * s (n - k) := by
  have h := conv_range (n + 1)
  rw [sum_range_succ'] at h
  simp only [c_zero, one_mul, Nat.sub_zero, if_neg (Nat.succ_ne_zero n)] at h
  have e : ∀ k ∈ range (n + 1), c (k + 1) * s (n + 1 - (k + 1)) = c (k + 1) * s (n - k) := by
    intro k _; rw [Nat.add_sub_add_right]
  rw [sum_congr rfl e] at h
  linarith

lemma geom_two (n : ℕ) : ∑ k ∈ range n, (2 : ℚ) ^ k = 2 ^ n - 1 := by
  induction n with
  | zero => norm_num
  | succ m ihm => rw [sum_range_succ, ihm]; ring

lemma abs_s_le (n : ℕ) : |s n| ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [s_zero]
    · rw [s_succ, abs_neg]
      calc |∑ k ∈ range (n + 1), c (k + 1) * s (n - k)|
          ≤ ∑ k ∈ range (n + 1), |c (k + 1) * s (n - k)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range (n + 1), (2 : ℚ) ^ (n - k) := by
            apply sum_le_sum; intro k hk
            rw [abs_mul]
            have hk' : n - k < n + 1 := by omega
            calc |c (k + 1)| * |s (n - k)| ≤ 1 * 2 ^ (n - k) :=
                  mul_le_mul (abs_c_le _) (ih _ hk') (abs_nonneg _) zero_le_one
              _ = 2 ^ (n - k) := one_mul _
        _ = ∑ k ∈ range (n + 1), (2 : ℚ) ^ k := by
            rw [← sum_range_reflect (fun k => (2 : ℚ) ^ k) (n + 1)]
            apply sum_congr rfl
            intro k hk
            simp only [Nat.add_sub_cancel]
        _ ≤ 2 ^ (n + 1) := by rw [geom_two]; linarith

/-! ### Complex-analytic part -/

/-- `ρ = π / 4`, the pole of `1 / (cos z - sin z)` closest to `0` -/
noncomputable def ρ : ℂ := ((Real.pi / 4 : ℝ) : ℂ)

noncomputable def D (z : ℂ) : ℂ := Complex.cos z - Complex.sin z

noncomputable def F (z : ℂ) : ℂ := (D z)⁻¹

lemma norm_ρ : ‖ρ‖ = Real.pi / 4 := by
  rw [ρ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma D_ρ : D ρ = 0 := by
  rw [D, ρ, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four, sub_self]

lemma hasDerivAt_D (z : ℂ) : HasDerivAt D (-Complex.sin z - Complex.cos z) z :=
  (Complex.hasDerivAt_cos z).sub (Complex.hasDerivAt_sin z)

lemma differentiable_D : Differentiable ℂ D := fun z => (hasDerivAt_D z).differentiableAt

lemma deriv_D_ρ : deriv D ρ = -((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [(hasDerivAt_D ρ).deriv, ρ, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

/-- `cos z - sin z = √2 cos (z + π/4)` -/
lemma D_eq (z : ℂ) : D z = ((Real.sqrt 2 : ℝ) : ℂ) * Complex.cos (z + ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [D, Complex.cos_add, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (-(Complex.cos z - Complex.sin z) / 2) * h2

/-- the zeros of `cos - sin` are `π/4 + kπ`; inside `|z| < 3π/4` only `ρ` -/
lemma D_ne_zero {z : ℂ} (hz : ‖z‖ < 3 * Real.pi / 4) (hne : z ≠ ρ) : D z ≠ 0 := by
  intro h0
  rw [D_eq, mul_eq_zero] at h0
  rcases h0 with h0 | h0
  · have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact this (by exact_mod_cast h0)
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h0
  have hz' : z = (((k : ℝ) * Real.pi + Real.pi / 4 : ℝ) : ℂ) := by
    have : z = (2 * (k : ℂ) + 1) * Real.pi / 2 - ((Real.pi / 4 : ℝ) : ℂ) := by
      rw [← hk]; ring
    rw [this]; push_cast; ring
  rw [hz', Complex.norm_real, Real.norm_eq_abs] at hz
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk0
    rw [abs_of_neg (by nlinarith [Real.pi_pos])] at hz
    nlinarith [Real.pi_pos]
  · subst hk0
    exact hne (by rw [hz', ρ]; push_cast; ring)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    rw [abs_of_pos (by nlinarith [Real.pi_pos])] at hz
    nlinarith [Real.pi_pos]

lemma hasSum_D (y : ℂ) : HasSum (fun n => (c n : ℂ) * y ^ n) (D y) := by
  have he : HasSum (fun k => (c (2 * k) : ℂ) * y ^ (2 * k)) (Complex.cos y) := by
    have e : (fun k => (c (2 * k) : ℂ) * y ^ (2 * k)) =
        fun n : ℕ => (-1) ^ n * y ^ (2 * n) / ((2 * n).factorial : ℂ) := by
      funext k; rw [c_even]; push_cast; ring
    rw [e]; exact Complex.hasSum_cos y
  have ho : HasSum (fun k => (c (2 * k + 1) : ℂ) * y ^ (2 * k + 1)) (-Complex.sin y) := by
    have e : (fun k => (c (2 * k + 1) : ℂ) * y ^ (2 * k + 1)) =
        fun n : ℕ => -((-1) ^ n * y ^ (2 * n + 1) / ((2 * n + 1).factorial : ℂ)) := by
      funext k; rw [c_odd]; push_cast; ring
    rw [e]; exact (Complex.hasSum_sin y).neg
  have := HasSum.even_add_odd (f := fun n => (c n : ℂ) * y ^ n) he ho
  simpa [D, sub_eq_add_neg] using this

/-- `Σ s_n y^n = 1 / (cos y - sin y)` for `|y| < 1/2` -/
lemma hasSum_F {y : ℂ} (hy : ‖y‖ < 1 / 2) : HasSum (fun n => (s n : ℂ) * y ^ n) (F y) := by
  have hf : Summable fun n => ‖(c n : ℂ) * y ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg y) (by linarith))
    rw [norm_mul, norm_pow, Complex.norm_ratCast]
    calc |(c n : ℝ)| * ‖y‖ ^ n ≤ 1 * ‖y‖ ^ n := by
          gcongr; exact_mod_cast abs_c_le n
      _ = ‖y‖ ^ n := one_mul _
  have hg : Summable fun n => ‖(s n : ℂ) * y ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 2 * ‖y‖) (by linarith))
    rw [norm_mul, norm_pow, Complex.norm_ratCast, mul_pow]
    gcongr; exact_mod_cast abs_s_le n
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  have hinner : ∀ n, ∑ kl ∈ antidiagonal n, (c kl.1 : ℂ) * y ^ kl.1 * ((s kl.2 : ℂ) * y ^ kl.2)
      = if n = 0 then 1 else 0 := by
    intro n
    have e : ∀ kl ∈ antidiagonal n, (c kl.1 : ℂ) * y ^ kl.1 * ((s kl.2 : ℂ) * y ^ kl.2)
        = ((c kl.1 * s kl.2 : ℚ) : ℂ) * y ^ n := by
      intro kl hkl
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]; push_cast; ring
    rw [sum_congr rfl e, ← sum_mul, ← Rat.cast_sum, conv]
    split_ifs with hn <;> simp [hn]
  simp_rw [hinner] at hprod
  rw [tsum_ite_eq, (hasSum_D y).tsum_eq] at hprod
  have hF : ∑' n, (s n : ℂ) * y ^ n = F y := by
    rw [F]; exact (eq_inv_of_mul_eq_one_right hprod)
  rw [← hF]
  exact hg.of_norm.hasSum

/-- `Q = dslope D ρ`, so that `D z = (z - ρ) Q z` -/
noncomputable def Q : ℂ → ℂ := dslope D ρ

noncomputable def K (z : ℂ) : ℂ := (Q z)⁻¹

/-- `G = dslope K ρ`: the regular part of `F` at the pole `ρ` -/
noncomputable def G : ℂ → ℂ := dslope K ρ

lemma differentiable_Q : Differentiable ℂ Q := by
  have := (Complex.differentiableOn_dslope (f := D) (c := ρ) (s := Set.univ) Filter.univ_mem).mpr
    differentiable_D.differentiableOn
  exact fun z => (this z (Set.mem_univ z)).differentiableAt Filter.univ_mem

lemma Q_ρ : Q ρ = -((Real.sqrt 2 : ℝ) : ℂ) := by
  rw [Q, dslope_same, deriv_D_ρ]

lemma Q_of_ne {z : ℂ} (h : z ≠ ρ) : Q z = (z - ρ)⁻¹ * D z := by
  rw [Q, dslope_of_ne _ h, slope_def_module, D_ρ, sub_zero, smul_eq_mul]

lemma Q_ne_zero {z : ℂ} (hz : ‖z‖ < 3 * Real.pi / 4) : Q z ≠ 0 := by
  by_cases h : z = ρ
  · rw [h, Q_ρ, neg_ne_zero]
    have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  · rw [Q_of_ne h]
    exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr h)) (D_ne_zero hz h)

lemma differentiableOn_K : DifferentiableOn ℂ K (Metric.ball 0 (3 * Real.pi / 4)) := by
  intro z hz
  have hz' : ‖z‖ < 3 * Real.pi / 4 := by simpa using hz
  exact ((differentiable_Q z).inv (Q_ne_zero hz')).differentiableWithinAt

lemma ρ_mem_ball : ρ ∈ Metric.ball (0 : ℂ) (3 * Real.pi / 4) := by
  rw [Metric.mem_ball, dist_zero_right, norm_ρ]; linarith [Real.pi_pos]

lemma differentiableOn_G : DifferentiableOn ℂ G (Metric.ball 0 (3 * Real.pi / 4)) :=
  (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds ρ_mem_ball)).mpr differentiableOn_K

/-- the partial-fraction decomposition `F z = (1/√2)/(ρ - z) + G z` away from the zeros of `D` -/
lemma F_decomp {z : ℂ} (hz : z ≠ ρ) (hD : D z ≠ 0) :
    F z = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ / (ρ - z) + G z := by
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  have hρz : ρ - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    have : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [G, dslope_of_ne _ hz, slope_def_module, smul_eq_mul, K, K, Q_ρ, Q_of_ne hz, F]
  field_simp
  ring

/-! ### Power series -/

open FormalMultilinearSeries in
lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum (a : ℕ → ℂ) (f : ℂ → ℂ) (r : NNReal) (hr : 0 < r)
    (C : ℝ) (hb : ∀ n, ‖a n‖ * (r : ℝ) ^ n ≤ C)
    (hs : ∀ y : ℂ, ‖y‖ < r → HasSum (fun n => a n * y ^ n) (f y)) :
    HasFPowerSeriesOnBall f (ofScalars ℂ a) 0 r where
  r_le := by
    apply (ofScalars ℂ a).le_radius_of_bound C
    intro n
    rw [ofScalars_norm]; exact hb n
  r_pos := ENNReal.coe_pos.mpr hr
  hasSum := by
    intro y hy
    have hy' : ‖y‖ < r := by simpa using hy
    simpa [ofScalars_apply_eq, smul_eq_mul, mul_comm] using hs y hy'

noncomputable def r0 : NNReal := ⟨1 / 4, by norm_num⟩

@[simp] lemma r0_coe : (r0 : ℝ) = 1 / 4 := rfl

lemma r0_pos : 0 < r0 := by rw [← NNReal.coe_pos, r0_coe]; norm_num

lemma S_series :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ fun n => (s n : ℂ)) 0 r0 := by
  apply hasFPowerSeriesOnBall_ofScalars_of_hasSum _ _ r0 r0_pos 1
  · intro n
    rw [Complex.norm_ratCast, r0_coe]
    calc |(s n : ℝ)| * (1 / 4 : ℝ) ^ n ≤ 2 ^ n * (1 / 4) ^ n := by
          gcongr; exact_mod_cast abs_s_le n
      _ = (1 / 2) ^ n := by rw [← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  · intro y hy
    rw [r0_coe] at hy
    exact hasSum_F (by linarith)

lemma pi_ge_two : 2 ≤ Real.pi := Real.two_le_pi

/-- coefficients of the pole part `(1/√2)/(ρ - z)` -/
noncomputable def geo (n : ℕ) : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ⁻¹ ^ (n + 1)

lemma norm_geo (n : ℕ) : ‖geo n‖ = (Real.sqrt 2)⁻¹ * (Real.pi / 4)⁻¹ ^ (n + 1) := by
  rw [geo, norm_mul, norm_pow, norm_inv, norm_inv, norm_ρ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

lemma geo_series :
    HasFPowerSeriesOnBall (fun z => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ / (ρ - z))
      (FormalMultilinearSeries.ofScalars ℂ geo) 0 r0 := by
  have hρ0 : ρ ≠ 0 := by
    intro h; have := norm_ρ; rw [h, norm_zero] at this; linarith [Real.pi_pos]
  apply hasFPowerSeriesOnBall_ofScalars_of_hasSum _ _ r0 r0_pos
    ((Real.sqrt 2)⁻¹ * (Real.pi / 4)⁻¹)
  · intro n
    rw [norm_geo, r0_coe, pow_succ]
    have h1 : (Real.pi / 4)⁻¹ * (1 / 4 : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith [pi_ge_two]
    have h0 : 0 ≤ (Real.pi / 4)⁻¹ * (1 / 4 : ℝ) := by positivity
    calc (Real.sqrt 2)⁻¹ * ((Real.pi / 4)⁻¹ ^ n * (Real.pi / 4)⁻¹) * (1 / 4 : ℝ) ^ n
        = (Real.sqrt 2)⁻¹ * (Real.pi / 4)⁻¹ * ((Real.pi / 4)⁻¹ * (1 / 4 : ℝ)) ^ n := by
          rw [mul_pow]; ring
      _ ≤ (Real.sqrt 2)⁻¹ * (Real.pi / 4)⁻¹ * 1 := by
          gcongr; exact pow_le_one₀ h0 h1
      _ = (Real.sqrt 2)⁻¹ * (Real.pi / 4)⁻¹ := mul_one _
  · intro y hy
    rw [r0_coe] at hy
    have hy' : ‖y / ρ‖ < 1 := by
      rw [norm_div, norm_ρ, div_lt_one (by positivity)]
      linarith [pi_ge_two]
    have hρy : ρ - y ≠ 0 := by
      intro h
      have : ‖y‖ = ‖ρ‖ := by rw [sub_eq_zero.mp h]
      rw [norm_ρ] at this
      linarith [pi_ge_two]
    have := (hasSum_geometric_of_norm_lt_one hy').mul_left (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ⁻¹)
    have e1 : (fun n => geo n * y ^ n) =
        fun i => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ⁻¹ * (y / ρ) ^ i := by
      funext n; rw [geo, div_pow, pow_succ, inv_pow]; field_simp
    have e2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ / (ρ - y) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ρ⁻¹ * (1 - y / ρ)⁻¹ := by
      rw [one_sub_div hρ0, inv_div]; field_simp
    rw [e1, e2]; exact this

noncomputable def bigR : NNReal := ⟨Real.pi / 2, by positivity⟩

@[simp] lemma bigR_coe : (bigR : ℝ) = Real.pi / 2 := rfl

lemma bigR_pos : 0 < bigR := by rw [← NNReal.coe_pos, bigR_coe]; positivity

lemma G_series : HasFPowerSeriesOnBall G (cauchyPowerSeries G 0 bigR) 0 bigR := by
  apply DifferentiableOn.hasFPowerSeriesOnBall _ bigR_pos
  apply differentiableOn_G.mono
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [Metric.mem_ball, dist_zero_right]
  rw [bigR_coe] at hz
  linarith [Real.pi_pos]

/-- the key coefficient identity `s n = (1/√2) ρ^-(n+1) + g n` -/
lemma s_eq (n : ℕ) : (s n : ℂ) = geo n + (cauchyPowerSeries G 0 bigR).coeff n := by
  have h1 := S_series.hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt F
      (FormalMultilinearSeries.ofScalars ℂ geo + cauchyPowerSeries G 0 bigR) 0 := by
    refine (geo_series.hasFPowerSeriesAt.add G_series.hasFPowerSeriesAt).congr ?_
    have hball : Metric.ball (0 : ℂ) (1 / 4) ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [hball] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzρ : z ≠ ρ := by
      intro h; rw [h, norm_ρ] at hz; linarith [pi_ge_two]
    have hD : D z ≠ 0 := D_ne_zero (by linarith [pi_ge_two]) hzρ
    simp only [Pi.add_apply]
    rw [F_decomp hzρ hD]
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) (h1.eq_formalMultilinearSeries h2)
  have hadd : (FormalMultilinearSeries.ofScalars ℂ geo + cauchyPowerSeries G 0 bigR).coeff n
      = (FormalMultilinearSeries.ofScalars ℂ geo).coeff n + (cauchyPowerSeries G 0 bigR).coeff n :=
    rfl
  rw [hadd, FormalMultilinearSeries.coeff_ofScalars, FormalMultilinearSeries.coeff_ofScalars] at this
  exact this

noncomputable def Aconst : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..2 * Real.pi, ‖G (circleMap 0 bigR θ)‖

/-- Cauchy estimate for the regular part -/
lemma g_bound (n : ℕ) : ‖(cauchyPowerSeries G 0 bigR).coeff n‖ ≤ Aconst * (Real.pi / 2)⁻¹ ^ n := by
  rw [← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have h := norm_cauchyPowerSeries_le G 0 bigR n
  have e : |((bigR : NNReal) : ℝ)|⁻¹ = (Real.pi / 2)⁻¹ := by
    rw [bigR_coe, abs_of_pos (by positivity)]
  rw [e] at h
  exact h

/-! ### The limit -/

noncomputable def a (n : ℕ) : ℝ := (s n : ℝ) * (Real.pi / 4) ^ (n + 1)

lemma a_tendsto : Tendsto a atTop (𝓝 (Real.sqrt 2)⁻¹) := by
  set A := Aconst with hA
  have hbound : ∀ n, |a n - (Real.sqrt 2)⁻¹| ≤ A * (Real.pi / 4) * (1 / 2) ^ n := by
    intro n
    have hc : ((a n : ℝ) : ℂ) - (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        = (cauchyPowerSeries G 0 bigR).coeff n * ρ ^ (n + 1) := by
      have hρ0 : ρ ≠ 0 := by
        intro h; have := norm_ρ; rw [h, norm_zero] at this; linarith [Real.pi_pos]
      rw [a]; push_cast
      rw [s_eq n, geo]
      have : ((Real.pi : ℂ) / 4) = ρ := by rw [ρ]; push_cast; ring
      rw [this, inv_pow]
      field_simp
      ring
    have hc' : (((a n - (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) =
        (cauchyPowerSeries G 0 bigR).coeff n * ρ ^ (n + 1) := by
      rw [Complex.ofReal_sub]; exact hc
    have := congrArg norm hc'
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_ρ] at this
    rw [this]
    calc ‖(cauchyPowerSeries G 0 bigR).coeff n‖ * (Real.pi / 4) ^ (n + 1)
        ≤ A * (Real.pi / 2)⁻¹ ^ n * (Real.pi / 4) ^ (n + 1) := by
          gcongr; exact g_bound n
      _ = A * (Real.pi / 4) * (1 / 2) ^ n := by
          rw [pow_succ]
          have : (Real.pi / 2)⁻¹ ^ n * (Real.pi / 4) ^ n = (1 / 2) ^ n := by
            rw [← mul_pow]; congr 1; field_simp; ring
          calc A * (Real.pi / 2)⁻¹ ^ n * ((Real.pi / 4) ^ n * (Real.pi / 4))
              = A * (Real.pi / 4) * ((Real.pi / 2)⁻¹ ^ n * (Real.pi / 4) ^ n) := by ring
            _ = A * (Real.pi / 4) * (1 / 2) ^ n := by rw [this]
  have hlim : Tendsto (fun n => A * (Real.pi / 4) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (A * (Real.pi / 4))
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hbound n)
    hlim

lemma ratio_eq (m : ℕ) :
    ((m + 1 : ℕ) : ℝ) * (OMA.S_oeis_a003881.springer m : ℝ) /
      (OMA.S_oeis_a003881.springer (m + 1) : ℝ) = Real.pi / 4 * (a m / a (m + 1)) := by
  simp only [OMA.S_oeis_a003881.springer]
  push_cast
  change ((m : ℝ) + 1) * ((m.factorial : ℝ) * (s m : ℝ)) /
      (((m + 1).factorial : ℝ) * (s (m + 1) : ℝ)) = _
  rw [Nat.factorial_succ]
  push_cast
  have hf : ((m : ℝ) + 1) * (m.factorial : ℝ) ≠ 0 := by positivity
  have hq : (Real.pi / 4) ≠ 0 := by positivity
  rw [show ((m : ℝ) + 1) * ((m.factorial : ℝ) * (s m : ℝ)) =
      (((m : ℝ) + 1) * (m.factorial : ℝ)) * (s m : ℝ) by ring,
    show (((m : ℝ) + 1) * (m.factorial : ℝ)) * (s (m + 1) : ℝ) =
      (((m : ℝ) + 1) * (m.factorial : ℝ)) * (s (m + 1) : ℝ) by ring,
    mul_div_mul_left _ _ hf, a, a, mul_div_mul_comm, pow_succ (Real.pi / 4) (m + 1)]
  rw [div_mul_cancel_left₀ (pow_ne_zero _ hq)]
  field_simp

end A003881Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a003881.main := by
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 := by positivity
  have h1 : Filter.Tendsto (fun n : ℕ => A003881Proof.a (n - 1 + 1)) Filter.atTop
      (nhds (Real.sqrt 2)⁻¹) := by
    refine A003881Proof.a_tendsto.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Nat.sub_add_cancel hn]
  have h0 : Filter.Tendsto (fun n : ℕ => A003881Proof.a (n - 1)) Filter.atTop (nhds (Real.sqrt 2)⁻¹) :=
    A003881Proof.a_tendsto.comp (Filter.tendsto_sub_atTop_nat 1)
  have hr : Filter.Tendsto (fun n : ℕ => Real.pi / 4 * (A003881Proof.a (n - 1) / A003881Proof.a (n - 1 + 1)))
      Filter.atTop (nhds (Real.pi / 4 * ((Real.sqrt 2)⁻¹ / (Real.sqrt 2)⁻¹))) :=
    (h0.div h1 hs).const_mul _
  rw [div_self hs, mul_one] at hr
  refine hr.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [← A003881Proof.ratio_eq m]
