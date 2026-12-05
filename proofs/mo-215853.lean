import OMAStatements.S_mo_215853

/-!
Proof for MathOverflow 215853: the answer is yes.

The radicand `D(t, x)` is strictly concave in `x` and vanishes at `x = 0, 1`, which gives
`D(t, x) ≥ 2 D(t, 1/2) min(x, 1 - x)` with `D(t, 1/2) > 0`. A uniform-continuity estimate for
`∂ₓD` extends this to a lower bound on `Re D(z, x)` for complex `z` near `t₀`, so the complexified
integrand `exp(c z x) D(z, x)^(-1/2)` is holomorphic in `z` and dominated by
`C (x^(-1/2) + (1 - x)^(-1/2))`. Cauchy's estimate bounds its `z`-derivative, differentiation
under the integral sign makes the complexified integral holomorphic near `t₀`, and its real part
on the real axis is `F`.
-/

open OMA.S_mo_215853 Real

namespace OMA.P_mo_215853

lemma exp_conv {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    exp (p * u + q * v) ≤ p * exp u + q * exp v := by
  have := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v) hp hq hpq
  simpa [smul_eq_mul] using this

lemma radicand_half_pos {a b t : ℝ} (ha : a < 0) (hb : 0 < b) (ht : 0 < t) :
    0 < radicand a b t (1 / 2) := by
  have hu : exp (a * t * (1 / 2)) < 1 := by simpa using exp_lt_exp.2 (show a * t * (1 / 2) < 0 by nlinarith)
  have hv : 1 < exp (b * t * (1 / 2)) := by simpa using exp_lt_exp.2 (show (0:ℝ) < b * t * (1 / 2) by nlinarith)
  have hu2 : exp (a * t) = exp (a * t * (1 / 2)) ^ 2 := by
    rw [← exp_nat_mul]; ring_nf
  have hv2 : exp (b * t) = exp (b * t * (1 / 2)) ^ 2 := by
    rw [← exp_nat_mul]; ring_nf
  have key : radicand a b t (1 / 2) = (1 - exp (a * t * (1 / 2))) *
      (exp (b * t * (1 / 2)) - 1) * (exp (b * t * (1 / 2)) - exp (a * t * (1 / 2))) := by
    unfold radicand; rw [hu2, hv2]; ring
  rw [key]
  apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

lemma radicand_lb {a b t x : ℝ} (ha : a < 0) (hb : 0 < b) (ht : 0 < t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    2 * min x (1 - x) * radicand a b t (1 / 2) ≤ radicand a b t x := by
  have hA : 0 ≤ exp (b * t) - 1 := by
    have := exp_lt_exp.2 (mul_pos hb ht); rw [exp_zero] at this; linarith
  have hB : 0 ≤ 1 - exp (a * t) := by
    have := exp_lt_exp.2 (mul_neg_of_neg_of_pos ha ht); rw [exp_zero] at this; linarith
  unfold radicand
  rcases le_total x (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    have e1 := exp_conv (u := 0) (v := a * t * (1 / 2)) (p := 1 - 2 * x) (q := 2 * x)
      (by linarith) (by linarith) (by ring)
    have e2 := exp_conv (u := 0) (v := b * t * (1 / 2)) (p := 1 - 2 * x) (q := 2 * x)
      (by linarith) (by linarith) (by ring)
    have r1 : (1 - 2 * x) * 0 + 2 * x * (a * t * (1 / 2)) = a * t * x := by ring
    have r2 : (1 - 2 * x) * 0 + 2 * x * (b * t * (1 / 2)) = b * t * x := by ring
    rw [r1, exp_zero] at e1
    rw [r2, exp_zero] at e2
    nlinarith [mul_le_mul_of_nonneg_left e1 hA, mul_le_mul_of_nonneg_left e2 hB]
  · rw [min_eq_right (by linarith)]
    have e1 := exp_conv (u := a * t * (1 / 2)) (v := a * t) (p := 2 - 2 * x) (q := 2 * x - 1)
      (by linarith) (by linarith) (by ring)
    have e2 := exp_conv (u := b * t * (1 / 2)) (v := b * t) (p := 2 - 2 * x) (q := 2 * x - 1)
      (by linarith) (by linarith) (by ring)
    have r1 : (2 - 2 * x) * (a * t * (1 / 2)) + (2 * x - 1) * (a * t) = a * t * x := by ring
    have r2 : (2 - 2 * x) * (b * t * (1 / 2)) + (2 * x - 1) * (b * t) = b * t * x := by ring
    rw [r1] at e1
    rw [r2] at e2
    nlinarith [mul_le_mul_of_nonneg_left e1 hA, mul_le_mul_of_nonneg_left e2 hB]


open Complex Metric MeasureTheory Set

noncomputable def Dc (a b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (cexp (b * z) - 1) * (1 - cexp (a * z * x)) - (1 - cexp (a * z)) * (cexp (b * z * x) - 1)

noncomputable def Dx (a b : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  -((cexp (b * z) - 1) * (cexp (a * z * y) * (a * z))) -
    (1 - cexp (a * z)) * (cexp (b * z * y) * (b * z))

noncomputable def Dz (a b : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  cexp (b * z) * b * (1 - cexp (a * z * x)) - (cexp (b * z) - 1) * (cexp (a * z * x) * (a * x)) -
    (-(cexp (a * z) * a) * (cexp (b * z * x) - 1) + (1 - cexp (a * z)) * (cexp (b * z * x) * (b * x)))

noncomputable def fc (a b c : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  cexp (c * z * x) * Dc a b z x ^ (((-1 / 2 : ℝ)) : ℂ)

noncomputable def fc' (a b c : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  cexp (c * z * x) * (c * x) * Dc a b z x ^ (((-1 / 2 : ℝ)) : ℂ) +
    cexp (c * z * x) * ((((-1 / 2 : ℝ)) : ℂ) * Dc a b z x ^ ((((-1 / 2 : ℝ)) : ℂ) - 1) * Dz a b z x)

variable {a b c : ℝ}

lemma Dc_zero (z : ℂ) : Dc a b z 0 = 0 := by simp [Dc]

lemma Dc_one (z : ℂ) : Dc a b z 1 = 0 := by simp [Dc]; ring

lemma Dc_ofReal (t x : ℝ) : Dc a b t x = (radicand a b t x : ℂ) := by
  simp only [Dc, radicand]; push_cast; ring

lemma hasDerivAt_Dc_x (z : ℂ) (y : ℝ) :
    HasDerivAt (fun y : ℝ => Dc a b z y) (Dx a b z y) y := by
  have e1 : HasDerivAt (fun w : ℂ => cexp (a * z * w)) (cexp (a * z * y) * (a * z)) (y : ℂ) := by
    exact ((hasDerivAt_id (y : ℂ)).const_mul ((a : ℂ) * z)).cexp.congr_deriv (by simp)
  have e2 : HasDerivAt (fun w : ℂ => cexp (b * z * w)) (cexp (b * z * y) * (b * z)) (y : ℂ) := by
    exact ((hasDerivAt_id (y : ℂ)).const_mul ((b : ℂ) * z)).cexp.congr_deriv (by simp)
  have h := (((e1.const_sub 1).const_mul (cexp (b * z) - 1)).sub
    ((e2.sub_const 1).const_mul (1 - cexp (a * z)))).comp_ofReal
  exact h.congr_deriv (by simp only [Dx]; ring)

lemma hasDerivAt_Dc_z (x : ℝ) (w : ℂ) : HasDerivAt (fun w => Dc a b w x) (Dz a b w x) w := by
  have e1 : HasDerivAt (fun w : ℂ => cexp (b * w)) (cexp (b * w) * b) w := by
    exact ((hasDerivAt_id w).const_mul (b : ℂ)).cexp.congr_deriv (by simp)
  have e2 : HasDerivAt (fun w : ℂ => cexp (a * w)) (cexp (a * w) * a) w := by
    exact ((hasDerivAt_id w).const_mul (a : ℂ)).cexp.congr_deriv (by simp)
  have e3 : HasDerivAt (fun w : ℂ => cexp (a * w * x)) (cexp (a * w * x) * (a * x)) w := by
    exact (((hasDerivAt_id w).const_mul (a : ℂ)).mul_const (x : ℂ)).cexp.congr_deriv (by simp)
  have e4 : HasDerivAt (fun w : ℂ => cexp (b * w * x)) (cexp (b * w * x) * (b * x)) w := by
    exact (((hasDerivAt_id w).const_mul (b : ℂ)).mul_const (x : ℂ)).cexp.congr_deriv (by simp)
  have h := ((e1.sub_const 1).mul (e3.const_sub 1)).sub ((e2.const_sub 1).mul (e4.sub_const 1))
  exact h.congr_deriv (by simp only [Dz]; ring)

lemma hasDerivAt_fc {x : ℝ} {w : ℂ} (hw : Dc a b w x ∈ slitPlane) :
    HasDerivAt (fun w => fc a b c w x) (fc' a b c w x) w := by
  have e1 : HasDerivAt (fun w : ℂ => cexp (c * w * x)) (cexp (c * w * x) * (c * x)) w := by
    exact (((hasDerivAt_id w).const_mul (c : ℂ)).mul_const (x : ℂ)).cexp.congr_deriv (by simp)
  have h := e1.mul ((hasDerivAt_Dc_z (a := a) (b := b) x w).cpow_const
    (c := (((-1 / 2 : ℝ)) : ℂ)) hw)
  exact h

lemma Dx_unif (t0 : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ ∀ z : ℂ, dist z t0 < δ →
    ∀ y ∈ Icc (0 : ℝ) 1, ‖Dx a b z y - Dx a b t0 y‖ < ε := by
  have hK : IsCompact (closedBall (t0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hc : Continuous (fun p : ℂ × ℝ => Dx a b p.1 p.2) := by unfold Dx; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hc.continuousOn) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun z hz y hy => ?_⟩
  have hz1 : dist z t0 < δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hz2 : dist z t0 ≤ 1 := (lt_of_lt_of_le hz (min_le_right _ _)).le
  have := h (z, y) ⟨hz2, hy⟩ ((t0 : ℂ), y) ⟨mem_closedBall_self zero_le_one, hy⟩
    (by rw [Prod.dist_eq]; simpa using hz1)
  rwa [dist_eq_norm] at this

lemma Dc_diff_le {t0 ε δ : ℝ} (hε : 0 ≤ ε)
    (h : ∀ z : ℂ, dist z t0 < δ → ∀ y ∈ Icc (0 : ℝ) 1, ‖Dx a b z y - Dx a b t0 y‖ < ε)
    {z : ℂ} (hz : dist z t0 < δ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖Dc a b z x - Dc a b t0 x‖ ≤ ε * min x (1 - x) := by
  have hg : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun y : ℝ => Dc a b z y - Dc a b t0 y)
      (Dx a b z y - Dx a b t0 y) (Icc 0 1) y := fun y _ =>
    ((hasDerivAt_Dc_x z y).sub (hasDerivAt_Dc_x (t0 : ℂ) y)).hasDerivWithinAt
  have hb : ∀ y ∈ Icc (0 : ℝ) 1, ‖Dx a b z y - Dx a b t0 y‖ ≤ ε := fun y hy => (h z hz y hy).le
  have h0 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (left_mem_Icc.2 zero_le_one) hx
  have h1 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg hb
    (right_mem_Icc.2 zero_le_one) hx
  simp only [Dc_zero, Dc_one, sub_zero, Real.norm_eq_abs] at h0 h1
  rw [mul_min_of_nonneg _ _ hε]
  refine le_min ?_ ?_
  · rwa [abs_of_nonneg hx.1] at h0
  · rwa [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])] at h1

lemma re_lb (ha : a < 0) (hb : 0 < b) {t0 : ℝ} (ht0 : 0 < t0) : ∃ δ > 0, δ ≤ 1 ∧
    ∀ z : ℂ, dist z t0 < δ → ∀ x ∈ Icc (0 : ℝ) 1,
      radicand a b t0 (1 / 2) * min x (1 - x) ≤ (Dc a b z x).re := by
  have hr := radicand_half_pos ha hb ht0
  obtain ⟨δ, hδ, hδ1, h⟩ := Dx_unif (a := a) (b := b) t0 hr
  refine ⟨δ, hδ, hδ1, fun z hz x hx => ?_⟩
  have h1 := Dc_diff_le hr.le h hz hx
  have h2 := radicand_lb ha hb ht0 hx.1 hx.2
  have h3 : (Dc a b z x).re = radicand a b t0 x + (Dc a b z x - Dc a b t0 x).re := by
    rw [sub_re, Dc_ofReal, ofReal_re]; ring
  have h4 := abs_re_le_norm (Dc a b z x - Dc a b t0 x)
  rw [h3]
  nlinarith [neg_abs_le (Dc a b z x - Dc a b t0 x).re]


lemma norm_cexp_le {z : ℂ} {R x : ℝ} (hz : ‖z‖ ≤ R) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖cexp (c * z * x)‖ ≤ Real.exp (|c| * R) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have h1 : ((c : ℂ) * z * x).re = c * z.re * x := by
    simp only [mul_re, ofReal_re, ofReal_im]; ring
  rw [h1]
  have h2 : |z.re| ≤ R := (abs_re_le_norm z).trans hz
  have h3 : |c * z.re * x| ≤ |c| * R := by
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    calc |c| * |z.re| * x ≤ |c| * R * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg c)) hx.2 hx.1
            (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans h2))
      _ = |c| * R := mul_one _
  exact (le_abs_self _).trans h3

lemma fc_norm_le {r m R x : ℝ} {z : ℂ} (hr : 0 < r) (hm : 0 < m)
    (hre : r * m ≤ (Dc a b z x).re) (hz : ‖z‖ ≤ R) (hx : x ∈ Icc (0 : ℝ) 1) :
    ‖fc a b c z x‖ ≤ Real.exp (|c| * R) * (r * m) ^ (-1 / 2 : ℝ) := by
  unfold fc
  rw [norm_mul, norm_cpow_real]
  have hpos : 0 < r * m := mul_pos hr hm
  have hD : r * m ≤ ‖Dc a b z x‖ := hre.trans (re_le_norm _)
  exact mul_le_mul (norm_cexp_le hz hx) (rpow_le_rpow_of_nonpos hpos hD (by norm_num))
    (by positivity) (by positivity)

lemma rpow_min_le {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (min x (1 - x)) ^ (-1 / 2 : ℝ) ≤ x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ) := by
  rcases le_total x (1 - x) with h | h
  · rw [min_eq_left h]
    have := rpow_nonneg (sub_nonneg.2 hx.2.le) (-1 / 2 : ℝ); linarith
  · rw [min_eq_right h]
    have := rpow_nonneg hx.1.le (-1 / 2 : ℝ); linarith

lemma key (ha : a < 0) (hb : 0 < b) {t0 : ℝ} (ht0 : 0 < t0) : ∃ ρ > 0,
    (∀ z ∈ ball (t0 : ℂ) ρ, IntervalIntegrable (fc a b c z) volume 0 1) ∧
    DifferentiableOn ℂ (fun z => ∫ x in (0 : ℝ)..1, fc a b c z x) (ball (t0 : ℂ) ρ) := by
  obtain ⟨δ, hδ, hδ1, hlb⟩ := re_lb ha hb ht0
  have hr : 0 < radicand a b t0 (1 / 2) := radicand_half_pos ha hb ht0
  set r := radicand a b t0 (1 / 2) with hr_def
  obtain ⟨R, hR⟩ : ∃ R, R = |t0| + 1 := ⟨_, rfl⟩
  set B : ℝ → ℝ := fun x => Real.exp (|c| * R) * r ^ (-1 / 2 : ℝ) *
    (x ^ (-1 / 2 : ℝ) + (1 - x) ^ (-1 / 2 : ℝ)) with hBdef
  have hBint : IntervalIntegrable B volume 0 1 := by
    have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-1 / 2 : ℝ)) volume 0 1 := by
      have := (intervalIntegral.intervalIntegrable_rpow' (a := 1) (b := 0) (r := -1 / 2)
        (by norm_num)).comp_sub_left 1
      simpa using this
    exact (h1.add h2).const_mul _
  have hgood : ∀ z ∈ ball (t0 : ℂ) δ, ∀ x ∈ Ioo (0 : ℝ) 1,
      Dc a b z x ∈ slitPlane ∧ ‖fc a b c z x‖ ≤ B x := by
    intro z hz x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    have hm : 0 < min x (1 - x) := lt_min hx.1 (by linarith [hx.2])
    have hre := hlb z hz x hxI
    have hzR : ‖z‖ ≤ R := by
      have h1 := norm_le_norm_add_norm_sub' z (t0 : ℂ)
      have h2 : ‖z - t0‖ < δ := by rwa [mem_ball, dist_eq_norm] at hz
      have h3 : ‖(t0 : ℂ)‖ = |t0| := by simp
      linarith
    refine ⟨mem_slitPlane_iff.2 (Or.inl (lt_of_lt_of_le (mul_pos hr hm) hre)), ?_⟩
    calc ‖fc a b c z x‖ ≤ Real.exp (|c| * R) * (r * min x (1 - x)) ^ (-1 / 2 : ℝ) :=
          fc_norm_le hr hm hre hzR hxI
      _ = Real.exp (|c| * R) * r ^ (-1 / 2 : ℝ) * (min x (1 - x)) ^ (-1 / 2 : ℝ) := by
          rw [Real.mul_rpow hr.le hm.le]; ring
      _ ≤ B x := mul_le_mul_of_nonneg_left (rpow_min_le hx)
          (mul_nonneg (Real.exp_pos _).le (rpow_nonneg hr.le _))
  have hderiv : ∀ z ∈ ball (t0 : ℂ) δ, ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun w => fc a b c w x) (fc' a b c z x) z :=
    fun z hz x hx => hasDerivAt_fc (hgood z hz x hx).1
  have hd'bound : ∀ z ∈ ball (t0 : ℂ) (δ / 2), ∀ x ∈ Ioo (0 : ℝ) 1,
      ‖fc' a b c z x‖ ≤ B x / (δ / 2) := by
    intro z hz x hx
    have hsub : closedBall z (δ / 2) ⊆ ball (t0 : ℂ) δ := by
      intro w hw
      rw [mem_closedBall] at hw
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle w z t0]
    have hdiff : DifferentiableOn ℂ (fun w => fc a b c w x) (closedBall z (δ / 2)) :=
      fun w hw => (hderiv w (hsub hw) x hx).differentiableAt.differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun w => fc a b c w x) (ball z (δ / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rwa [closure_ball _ (half_pos hδ).ne']
    have := norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hδ) hdc
      (fun w hw => (hgood w (hsub (sphere_subset_closedBall hw)) x hx).2)
    rwa [(hderiv z (ball_subset_ball (by linarith) hz) x hx).deriv] at this
  have hmeas : ∀ z, Measurable (fc a b c z) := by
    intro z; unfold fc Dc; fun_prop
  have hmeas' : ∀ z, Measurable (fc' a b c z) := by
    intro z; unfold fc' Dc Dz; fun_prop
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simp [ae_iff, measure_singleton]
  have hIoo : ∀ x : ℝ, x ≠ 1 → x ∈ Set.uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx1 hx
    rw [uIoc_of_le zero_le_one] at hx
    exact ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  have hint : ∀ z ∈ ball (t0 : ℂ) δ, IntervalIntegrable (fc a b c z) volume 0 1 := by
    intro z hz
    refine hBint.mono_fun (hmeas z).aestronglyMeasurable ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with x hx1 hx
    have hx' := hIoo x hx1 hx
    have hB0 : 0 ≤ B x := by
      have := rpow_nonneg hx'.1.le (-1 / 2 : ℝ)
      have := rpow_nonneg (sub_nonneg.2 hx'.2.le) (-1 / 2 : ℝ)
      have := rpow_nonneg hr.le (-1 / 2 : ℝ)
      simp only [hBdef]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hB0]
    exact (hgood z hz x hx').2
  refine ⟨δ / 2, half_pos hδ, fun z hz => hint z (ball_subset_ball (by linarith) hz), ?_⟩
  intro z0 hz0
  have hs : ball (t0 : ℂ) (δ / 2) ∈ nhds z0 := isOpen_ball.mem_nhds hz0
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (bound := fun x => B x / (δ / 2)) (F' := fc' a b c) hs
    (Filter.Eventually.of_forall fun z => (hmeas z).aestronglyMeasurable)
    (hint z0 (ball_subset_ball (by linarith) hz0)) (hmeas' z0).aestronglyMeasurable
    (by
      filter_upwards [hae] with x hx1 hx z hz
      exact hd'bound z hz x (hIoo x hx1 hx))
    (hBint.div_const _)
    (by
      filter_upwards [hae] with x hx1 hx z hz
      exact hderiv z (ball_subset_ball (by linarith) hz) x (hIoo x hx1 hx))
  exact h.2.differentiableAt.differentiableWithinAt

lemma fc_ofReal {t x : ℝ} (hD : 0 ≤ radicand a b t x) :
    fc a b c t x = (integrand a b c t x : ℂ) := by
  have h1 : integrand a b c t x = Real.exp (c * t * x) * radicand a b t x ^ (-1 / 2 : ℝ) := by
    unfold integrand
    rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hD,
      div_eq_mul_inv (Real.exp (c * t * x))]
  unfold fc
  rw [h1, Dc_ofReal, ← ofReal_cpow hD]
  push_cast
  ring

end OMA.P_mo_215853

open OMA.P_mo_215853 in
theorem OMA.solution : type_of% @OMA.S_mo_215853.main := by
  intro a b c ha hb _
  have hrad : ∀ t, 0 < t → ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ radicand a b t x := by
    intro t ht x hx
    refine le_trans ?_ (radicand_lb ha hb ht hx.1 hx.2)
    exact mul_nonneg (mul_nonneg zero_le_two (le_min hx.1 (by linarith [hx.2])))
      (radicand_half_pos ha hb ht).le
  have hFG : ∀ t, 0 < t → F a b c t = (∫ x in (0 : ℝ)..1, fc a b c (t : ℂ) x).re := by
    intro t ht
    have : (∫ x in (0 : ℝ)..1, fc a b c (t : ℂ) x) = ((F a b c t : ℝ) : ℂ) := by
      unfold F
      rw [← intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      exact fc_ofReal (hrad t ht x hx)
    rw [this, Complex.ofReal_re]
  refine ⟨fun t ht => ?_, fun t0 ht0 => ?_⟩
  · obtain ⟨ρ, hρ, hint, -⟩ := key (c := c) ha hb ht
    have h := hint t (Metric.mem_ball_self hρ)
    rw [intervalIntegrable_iff] at h ⊢
    refine MeasureTheory.IntegrableOn.congr_fun h.norm (fun x hx => ?_) measurableSet_uIoc
    rw [Set.uIoc_of_le zero_le_one] at hx
    have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hx
    have h0 : 0 ≤ integrand a b c t x := div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
    rw [fc_ofReal (hrad t ht x hxI), Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  · obtain ⟨ρ, hρ, -, hdiff⟩ := key (c := c) ha hb ht0
    have hG : AnalyticAt ℂ (fun z => ∫ x in (0 : ℝ)..1, fc a b c z x) (t0 : ℂ) :=
      hdiff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ))
    have h3 : AnalyticAt ℝ (fun z => ∫ x in (0 : ℝ)..1, fc a b c z x) (t0 : ℂ) :=
      hG.restrictScalars
    have h4 := h3.comp (Complex.ofRealCLM.analyticAt t0)
    have h2 : AnalyticAt ℝ (fun t : ℝ => (∫ x in (0 : ℝ)..1, fc a b c (t : ℂ) x).re) t0 :=
      (Complex.reCLM.analyticAt _).comp h4
    refine h2.congr ?_
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact (hFG t ht).symm
