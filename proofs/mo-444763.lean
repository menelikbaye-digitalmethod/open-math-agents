import OMAStatements.S_mo_444763

/-!
Proof for MathOverflow 444763.

Use the branch `W z = exp(-i π/4) (4 z + i)^(1/2)` of `√(1 - 4 i z)`. It is holomorphic on the
open right half-plane, continuous up to the imaginary axis away from `z = -i/4`, agrees with the
principal root on `[0, ∞)`, and equals `√(1 - 4y)` at `z = -i y` (`0 ≤ y ≤ 1/4`) and
`-i √(4y - 1)` at `z = -i y` (`y ≥ 1/4`). From `-z / W = (i/4)(1/W - W)` and `Im W ≤ 0` we get
`|g z| ≤ exp(Im z + Im W / 4) ≤ exp(Im z)` for `g z = exp(-i z - z / W z)`, and `Im W ≤ -√(2 Re z - 1)`.
Cauchy's theorem on the rectangle `[1/R, R] × [-R, 0]` and `R → ∞` (dominated convergence on the
left edge) give `∫_0^∞ g = -i ∫_{-∞}^0 g(i y) dy`. On `y ≤ -1/4` the integrand is real, and on
`[-1/4, 0]` it is the right-hand integrand after `y ↦ -y`, so taking real parts gives the identity.
-/

open OMA.S_mo_444763

namespace OMA.P_mo_444763

open Complex MeasureTheory Set Filter Topology

/-- A branch of `√(1 - 4 i z)` that is continuous on the closed right half-plane. -/
noncomputable def W (z : ℂ) : ℂ := cexp (-(↑Real.pi / 4 * I)) * (4 * z + I) ^ (1 / 2 : ℂ)

/-- The holomorphic extension of the left integrand. -/
noncomputable def g (z : ℂ) : ℂ := cexp (-(I * z) - z / W z)

lemma half_cpow_sq (u : ℂ) : (u ^ (1 / 2 : ℂ)) ^ 2 = u := by
  rw [one_div]; exact cpow_ofNat_inv_pow u 2

lemma W_sq (z : ℂ) : W z ^ 2 = 1 - 4 * I * z := by
  unfold W
  rw [mul_pow, half_cpow_sq, ← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (-(↑Real.pi / 4 * I)) = -(↑Real.pi / 2 * I) := by push_cast; ring
  rw [h, Complex.exp_neg, exp_pi_div_two_mul_I, inv_I]
  linear_combination (-1 : ℂ) * I_sq

lemma W_re_im {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (W z).re ∧ (W z).im ≤ 0 := by
  by_cases hu : 4 * z + I = 0
  · simp [W, hu]
  have hre : 0 ≤ (4 * z + I).re := by simp; linarith
  have harg := abs_le.1 (abs_arg_le_pi_div_two_iff.2 hre)
  have hW : W z = cexp (-(↑Real.pi / 4 * I) + log (4 * z + I) * (1 / 2)) := by
    unfold W; rw [cpow_def_of_ne_zero hu, ← Complex.exp_add]
  rw [hW, exp_re, exp_im]
  have him : (-(↑Real.pi / 4 * I) + log (4 * z + I) * (1 / 2)).im =
      (4 * z + I).arg / 2 - Real.pi / 4 := by
    simp [log_im]; ring
  rw [him]
  refine ⟨mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩),
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)⟩ <;> linarith [Real.pi_pos]

lemma cpow_half_re_nonneg (u : ℂ) : 0 ≤ (u ^ (1 / 2 : ℂ)).re := by
  by_cases hu : u = 0
  · simp [hu]
  rw [cpow_def_of_ne_zero hu, exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have h : (log u * (1 / 2)).im = u.arg / 2 := by simp [log_im]; ring
  rw [h]
  constructor <;> linarith [neg_pi_lt_arg u, arg_le_pi u]

lemma sqrt_unique {w s u : ℂ} (hw : w ^ 2 = u) (hs : s ^ 2 = u) (hwr : 0 ≤ w.re)
    (hsr : 0 ≤ s.re) (hu : 0 < u.re) : w = s := by
  have h : (w - s) * (w + s) = 0 := by linear_combination hw - hs
  rcases mul_eq_zero.1 h with h | h
  · exact sub_eq_zero.1 h
  · exfalso
    have h1 : w.re + s.re = 0 := by simpa using congrArg Complex.re h
    have h2 : w.re = 0 := by linarith
    have h3 : u.re = w.re * w.re - w.im * w.im := by rw [← hw, sq, mul_re]
    nlinarith [mul_self_nonneg w.im]

lemma W_ofReal {k : ℝ} (hk : 0 ≤ k) : W k = (1 - 4 * I * k) ^ (1 / 2 : ℂ) :=
  sqrt_unique (W_sq k) (half_cpow_sq _) (W_re_im (by simpa using hk)).1
    (cpow_half_re_nonneg _) (by simp)

lemma g_ofReal {k : ℝ} (hk : 0 ≤ k) : g k = lhsIntegrand k := by
  unfold g lhsIntegrand; rw [W_ofReal hk]

lemma W_negI {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) :
    W (↑(-y) * I) = (Real.sqrt (1 - 4 * y) : ℂ) := by
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    simp [W]
  · refine sqrt_unique (W_sq _) ?_ (W_re_im (by simp)).1 (by simp [Real.sqrt_nonneg])
      (by simp; linarith)
    rw [← ofReal_pow, Real.sq_sqrt (by linarith)]
    push_cast
    linear_combination (-4 * (y : ℂ)) * I_sq

lemma g_negI {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 4) : g (↑(-y) * I) = rhsIntegrand y := by
  unfold g rhsIntegrand
  rw [W_negI hy0 hy]
  congr 1
  push_cast
  linear_combination (y : ℂ) * I_sq

lemma g_posI {y : ℝ} (hy : y ≤ -1 / 4) :
    g (↑y * I) = ((Real.exp (y + y / Real.sqrt (-4 * y - 1)) : ℝ) : ℂ) := by
  set s := Real.sqrt (-4 * y - 1) with hs_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = -4 * y - 1 := Real.sq_sqrt (by linarith)
  have hWv : W (↑y * I) = -I * s := by
    have h : (W (↑y * I) - -I * s) * (W (↑y * I) + -I * s) = 0 := by
      have e1 := W_sq (↑y * I)
      have e2 : ((s : ℂ)) ^ 2 = -4 * y - 1 := by rw [← ofReal_pow, hs2]; push_cast; ring
      linear_combination e1 + (-I ^ 2) * e2 + I_sq
    rcases mul_eq_zero.1 h with h | h
    · exact sub_eq_zero.1 h
    · have hW : W (↑y * I) = I * s := by linear_combination h
      have him := (W_re_im (z := ↑y * I) (by simp)).2
      rw [hW] at him
      simp at him
      have : s = 0 := le_antisymm him hs0
      rw [hW, this]; simp
  unfold g
  rw [hWv]
  push_cast
  congr 1
  have hinv : (-I * (s : ℂ))⁻¹ = I * (s : ℂ)⁻¹ := by rw [mul_inv, inv_neg, inv_I]; ring
  rw [div_eq_mul_inv _ (-I * (s : ℂ)), hinv, div_eq_mul_inv]
  linear_combination (-(y : ℂ) - (y : ℂ) * (s : ℂ)⁻¹) * I_sq

lemma g_bound {z : ℂ} (hz : 0 ≤ z.re) : ‖g z‖ ≤ Real.exp (z.im + (W z).im / 4) := by
  have hwi := (W_re_im hz).2
  have hzw : z = I / 4 * (W z ^ 2 - 1) := by
    rw [W_sq]; linear_combination z * I_sq
  set w := W z with hw
  have key : z / w = I / 4 * (w - w⁻¹) := by
    by_cases h0 : w = 0
    · rw [h0] at hzw ⊢; simp
    · rw [hzw]; field_simp
  unfold g
  rw [← hw, Complex.norm_exp, key]
  apply Real.exp_le_exp.2
  have hre : (-(I * z) - I / 4 * (w - w⁻¹)).re = z.im + (w.im - w⁻¹.im) / 4 := by
    simp [mul_re]; ring
  rw [hre, inv_im]
  have : -w.im / normSq w ≥ 0 := div_nonneg (by linarith) (normSq_nonneg w)
  linarith

lemma W_im_le {z : ℂ} (hz0 : 0 < z.re) (hzi : z.im ≤ 0) :
    (W z).im ≤ -Real.sqrt (2 * z.re - 1) := by
  have hsq := W_sq z
  obtain ⟨ha, hb⟩ := W_re_im hz0.le
  set w := W z
  have e1 : w.re * w.re - w.im * w.im = 1 + 4 * z.im := by
    have := congrArg Complex.re hsq; simp [sq, mul_re] at this; linarith
  have e2 : w.re * w.im = -2 * z.re := by
    have := congrArg Complex.im hsq; simp [sq, mul_im] at this; linarith
  have h1 : 2 * z.re - 1 ≤ w.im ^ 2 := by
    by_contra hc0
    have hc := not_le.1 hc0
    have hA : w.re * w.re ≤ 1 + w.im * w.im := by linarith
    have hB : (w.re * w.im) ^ 2 = 4 * z.re ^ 2 := by rw [e2]; ring
    have hC : (w.re * w.im) ^ 2 ≤ (1 + w.im * w.im) * (w.im * w.im) := by
      rw [mul_pow]; nlinarith [mul_self_nonneg w.im]
    nlinarith [mul_self_nonneg w.im]
  have h2 : Real.sqrt (2 * z.re - 1) ≤ |w.im| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1
  rw [abs_of_nonpos hb] at h2
  linarith

lemma g_diff {z : ℂ} (hu : 4 * z + I ∈ slitPlane) : DifferentiableAt ℂ g z := by
  have hW : DifferentiableAt ℂ W z :=
    (differentiableAt_const _).mul
      (((differentiableAt_const (4 : ℂ)).mul differentiableAt_id).add_const I |>.cpow_const hu)
  have hW0 : W z ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => slitPlane_ne_zero hu h.1
  exact ((differentiableAt_id.const_mul I).neg.sub (differentiableAt_id.div hW hW0)).cexp

lemma g_measurable : Measurable g := by
  unfold g W; fun_prop

lemma g_norm_le_one {z : ℂ} (hz : 0 ≤ z.re) (hzi : z.im ≤ 0) : ‖g z‖ ≤ 1 := by
  have h := g_bound hz
  have := (W_re_im hz).2
  calc ‖g z‖ ≤ Real.exp (z.im + (W z).im / 4) := h
    _ ≤ Real.exp 0 := Real.exp_le_exp.2 (by linarith)
    _ = 1 := Real.exp_zero

lemma g_norm_le_exp {z : ℂ} (hz : 0 ≤ z.re) : ‖g z‖ ≤ Real.exp z.im := by
  have h := g_bound hz
  have := (W_re_im hz).2
  exact h.trans (Real.exp_le_exp.2 (by linarith))

lemma g_real_integrable : IntegrableOn (fun k : ℝ => g k) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun k : ℝ => g k) volume :=
    (g_measurable.comp measurable_ofReal).aestronglyMeasurable
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun k hk => ?_)
    exact g_norm_le_one (by simpa using hk.1.le) (by simp)
  · refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).const_mul
      6144).mono' hmeas.restrict ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun k hk => ?_)
    have hk1 : (1 : ℝ) < k := hk
    have hb := g_bound (z := (k : ℂ)) (by simp; linarith)
    have hw := W_im_le (z := (k : ℂ)) (by simp; linarith) (by simp)
    simp only [ofReal_re, ofReal_im, zero_add] at hb hw
    set s := Real.sqrt (2 * k - 1) / 4 with hs
    have hs0 : 0 ≤ s := by positivity
    have hs4 : s ^ 4 = (2 * k - 1) ^ 2 / 256 := by
      rw [hs, div_pow, show Real.sqrt (2 * k - 1) ^ 4 = (Real.sqrt (2 * k - 1) ^ 2) ^ 2 by ring,
        Real.sq_sqrt (by linarith)]
      norm_num
    have hexp := Real.pow_div_factorial_le_exp s hs0 4
    norm_num [Nat.factorial] at hexp
    have hk2 : k ^ (-2 : ℝ) = (k ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hk2]
    calc ‖g k‖ ≤ Real.exp ((W k).im / 4) := hb
      _ ≤ Real.exp (-s) := Real.exp_le_exp.2 (by rw [hs]; linarith)
      _ = (Real.exp s)⁻¹ := Real.exp_neg s
      _ ≤ (s ^ 4 / 24)⁻¹ := by
          apply inv_anti₀ (by rw [hs4]; nlinarith) hexp
      _ ≤ 6144 * (k ^ 2)⁻¹ := by
          rw [hs4, inv_div, div_div_eq_mul_div, ← div_eq_mul_inv]
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith

lemma g_imag_integrable : IntegrableOn (fun y : ℝ => g (↑y * I)) (Iic 0) := by
  refine (integrableOn_exp_Iic 0).mono' ?_ ?_
  · exact ((g_measurable.comp ((measurable_ofReal).mul_const I))).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Iic).2 (ae_of_all _ fun y _ => ?_)
    have := g_norm_le_exp (z := ↑y * I) (by simp)
    simpa using this

end OMA.P_mo_444763

open OMA.P_mo_444763 Complex MeasureTheory Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_444763.main := by
  have hint_l : IntegrableOn lhsIntegrand (Ioi 0) :=
    g_real_integrable.congr_fun (fun k hk => g_ofReal (le_of_lt hk)) measurableSet_Ioi
  have hint_r : IntervalIntegrable rhsIntegrand volume 0 (1 / 4) := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (by unfold rhsIntegrand; fun_prop : Measurable rhsIntegrand).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun k hk => ?_)
    rw [uIoc_of_le (by norm_num)] at hk
    unfold rhsIntegrand
    dsimp only
    rw [Complex.norm_exp, norm_one]
    apply Real.exp_le_one_iff.2
    simp [div_ofReal_re]
    linarith [hk.1]
  refine ⟨hint_l, hint_r, ?_⟩
  set L := ∫ k in Ioi (0 : ℝ), g k with hL
  have hLeq : (∫ k in Ioi (0 : ℝ), lhsIntegrand k) = L :=
    setIntegral_congr_fun measurableSet_Ioi (fun k hk => (g_ofReal (le_of_lt hk)).symm)
  set V := ∫ y in Iic (0 : ℝ), g (↑y * I) with hV
  have hrect : ∀ R : ℝ, 1 ≤ R → (∫ x in (1 / R)..R, g ↑x) =
      (∫ x in (1 / R)..R, g (↑x + ↑(-R) * I)) + I * (∫ y in (-R)..0, g (↑R + ↑y * I)) -
        I * (∫ y in (-R)..0, g (↑(1 / R) + ↑y * I)) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g ⟨1 / R, -R⟩ ⟨R, 0⟩
      (by
        intro p hp
        rw [mem_reProdIm] at hp
        have hpos : 0 < p.re := by
          rcases Set.mem_uIcc.1 hp.1 with h | h
          · have := h.1; dsimp only at this
            exact lt_of_lt_of_le (by positivity) this
          · have := h.1; dsimp only at this; linarith
        exact (g_diff (mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))).differentiableWithinAt)
    dsimp only at h
    simp only [ofReal_zero, zero_mul, add_zero, smul_eq_mul] at h
    linear_combination -h
  have hA : Tendsto (fun R : ℝ => ∫ x in (1 / R)..R, g ↑x) atTop (𝓝 L) := by
    have h1 : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, g ↑x) atTop (𝓝 L) :=
      intervalIntegral_tendsto_integral_Ioi 0 g_real_integrable tendsto_id
    have h2 : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..(1 / R), g ↑x) atTop (𝓝 0) := by
      have hlim : Tendsto (fun R : ℝ => 1 * |1 / R - 0|) atTop (𝓝 0) := by
        have := (tendsto_inv_atTop_zero (𝕜 := ℝ)).abs
        simpa [one_div] using this
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop 0] with R hR
      refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
      rw [uIoc_of_le (by positivity)] at hx
      exact g_norm_le_one (by simpa using hx.1.le) (by simp)
    have hii : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ => g ↑x) volume 0 c := fun c hc =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hc).2
        (g_real_integrable.mono_set Ioc_subset_Ioi_self)
    refine ((h1.sub h2).congr' ?_).trans (by rw [sub_zero])
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact intervalIntegral.integral_interval_sub_left (hii R hR.le) (hii (1 / R) (by positivity))
  have hB : Tendsto (fun R : ℝ => ∫ x in (1 / R)..R, g (↑x + ↑(-R) * I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    have h1R : 1 / R ≤ 1 := by rw [div_le_one hR0]; exact hR
    calc ‖∫ x in (1 / R)..R, g (↑x + ↑(-R) * I)‖ ≤ Real.exp (-R) * |R - 1 / R| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
          rw [uIoc_of_le (by linarith)] at hx
          have hx0 : 0 < x := lt_trans (by positivity) hx.1
          have := g_norm_le_exp (z := ↑x + ↑(-R) * I) (by simp; linarith)
          simpa using this
      _ ≤ R ^ 1 * Real.exp (-R) := by
          rw [abs_of_nonneg (by linarith), pow_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) < 1 / R by positivity])
            (Real.exp_pos _).le
  have hRt : Tendsto (fun R : ℝ => ∫ y in (-R)..0, g (↑R + ↑y * I)) atTop (𝓝 0) := by
    have hC : Tendsto (fun R : ℝ => Real.exp (-(Real.sqrt (2 * R - 1) / 4))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => 2 * R - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) (tendsto_id.const_mul_atTop two_pos) |>.congr
          (fun R => by simp [sub_eq_add_neg])
      have h2 := (Real.tendsto_sqrt_atTop.comp h1).atTop_div_const (by norm_num : (0 : ℝ) < 4)
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2
    refine squeeze_zero_norm' ?_ hC
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : 0 < R := by linarith
    set C := Real.exp (-(Real.sqrt (2 * R - 1) / 4))
    calc ‖∫ y in (-R)..0, g (↑R + ↑y * I)‖ ≤ ∫ y in (-R)..0, Real.exp y * C := by
          refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
            (ae_of_all _ fun y hy => ?_)
            ((Real.continuous_exp.mul continuous_const).intervalIntegrable _ _)
          have hb := g_bound (z := ↑R + ↑y * I) (by simp; linarith)
          have hw := W_im_le (z := ↑R + ↑y * I) (by simp; linarith) (by simp; exact hy.2)
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add] at hb hw
          calc ‖g (↑R + ↑y * I)‖ ≤ Real.exp (y + (W (↑R + ↑y * I)).im / 4) := hb
            _ ≤ Real.exp (y + -(Real.sqrt (2 * R - 1) / 4)) := Real.exp_le_exp.2 (by linarith)
            _ = Real.exp y * C := Real.exp_add _ _
      _ = (Real.exp 0 - Real.exp (-R)) * C := by
          rw [intervalIntegral.integral_mul_const, integral_exp]
      _ ≤ C := by
          rw [Real.exp_zero]
          have := Real.exp_pos (-R)
          have : 0 < C := Real.exp_pos _
          nlinarith
  have hVt : Tendsto (fun R : ℝ => ∫ y in (-R)..0, g (↑(1 / R) + ↑y * I)) atTop (𝓝 V) := by
    have key : Tendsto (fun R : ℝ => ∫ y, (Ioc (-R) 0).indicator
        (fun y : ℝ => g (↑(1 / R) + ↑y * I)) y) atTop
        (𝓝 (∫ y, (Iic 0).indicator (fun y : ℝ => g (↑y * I)) y)) := by
      refine tendsto_integral_filter_of_dominated_convergence ((Iic 0).indicator Real.exp)
        ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun R => ((g_measurable.comp
          (measurable_const.add (measurable_ofReal.mul_const I))).indicator
            measurableSet_Ioc).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop 0] with R hR
        refine ae_of_all _ fun y => ?_
        by_cases hy : y ∈ Ioc (-R) 0
        · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ Iic 0 from hy.2)]
          have := g_norm_le_exp (z := ↑(1 / R) + ↑y * I) (by simp; positivity)
          simpa using this
        · rw [indicator_of_notMem hy, norm_zero]
          exact indicator_nonneg (fun _ _ => (Real.exp_pos _).le) y
      · exact (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
      · have h1 : ∀ᵐ y : ℝ, y ≠ 0 := by simp [ae_iff, measure_singleton]
        have h2 : ∀ᵐ y : ℝ, y ≠ -1 / 4 := by simp [ae_iff, measure_singleton]
        filter_upwards [h1, h2] with y hy0 hy4
        rcases lt_or_gt_of_ne hy0 with hneg | hpos
        · rw [indicator_of_mem (show y ∈ Iic 0 from hneg.le)]
          have hslit : 4 * (↑y * I) + I ∈ slitPlane := by
            refine mem_slitPlane_iff.2 (Or.inr ?_)
            simp
            intro h
            apply hy4
            linarith
          have hcont : ContinuousAt g (↑y * I) := (g_diff hslit).continuousAt
          have hlim : Tendsto (fun R : ℝ => (↑(1 / R) + ↑y * I : ℂ)) atTop (𝓝 (↑y * I)) := by
            have h0 : Tendsto (fun R : ℝ => (1 / R : ℝ)) atTop (𝓝 0) := by
              simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
            have h' := ((continuous_ofReal.tendsto 0).comp h0).add_const (↑y * I)
            simpa using h'
          refine (hcont.tendsto.comp hlim).congr' ?_
          filter_upwards [eventually_gt_atTop (-y)] with R hR
          exact (indicator_of_mem (show y ∈ Ioc (-R) 0 from ⟨by linarith, hneg.le⟩)
            (fun y : ℝ => g (↑(1 / R) + ↑y * I))).symm
        · rw [indicator_of_notMem (show y ∉ Iic 0 from not_le.2 hpos)]
          refine tendsto_const_nhds.congr' (Eventually.of_forall fun R => ?_)
          exact (indicator_of_notMem
            (show y ∉ Ioc (-R) 0 from fun h => absurd h.2 (not_le.2 hpos))
            (fun y : ℝ => g (↑(1 / R) + ↑y * I))).symm
    rw [integral_indicator measurableSet_Iic] at key
    refine key.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]
  have hlim2 := (hB.add (hRt.const_mul I)).sub (hVt.const_mul I)
  have hA' : Tendsto (fun R : ℝ => (∫ x in (1 / R)..R, g (↑x + ↑(-R) * I)) +
      I * (∫ y in (-R)..0, g (↑R + ↑y * I)) - I * (∫ y in (-R)..0, g (↑(1 / R) + ↑y * I)))
      atTop (𝓝 L) := by
    refine hA.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    exact hrect R hR
  have hLV : L = -(I * V) := by
    have := tendsto_nhds_unique hA' hlim2
    rw [this]; ring
  have hsplit : V = (∫ y in Iic (-1 / 4 : ℝ), g (↑y * I)) + ∫ y in (-1 / 4 : ℝ)..0, g (↑y * I) := by
    rw [← intervalIntegral.integral_Iic_sub_Iic
      (g_imag_integrable.mono_set (Iic_subset_Iic.2 (by norm_num))) g_imag_integrable]
    ring
  have hreal : (∫ y in Iic (-1 / 4 : ℝ), g (↑y * I)).im = 0 := by
    rw [setIntegral_congr_fun measurableSet_Iic (fun y hy => g_posI hy), integral_complex_ofReal]
    simp
  have hseg : (∫ y in (-1 / 4 : ℝ)..0, g (↑y * I)) = ∫ k in (0 : ℝ)..(1 / 4), rhsIntegrand k := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := 1 / 4) (fun y : ℝ => g (↑y * I))
    rw [neg_zero, show -(1 / 4 : ℝ) = -1 / 4 by norm_num] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num)] at hy
    exact g_negI hy.1 hy.2
  rw [hLeq, hLV]
  simp only [neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg]
  rw [hsplit, add_im, hreal, zero_add, hseg]
