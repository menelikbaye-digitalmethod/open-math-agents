import OMAStatements.S_mo_389201

/-!
# Proof of MathOverflow 389201: Reversed Bernstein (Bohr-Favard) inequality on `ℝ / ℤ`

We prove `OMA.S_mo_389201.main` with explicit constant `C = 1 / 40`:
1. For any `1`-periodic `C^1` function `f : ℝ → ℂ` with `f̂(j) = 0` for `|j| < n` (`n ≥ 1`),
   integration by parts against `B1 y = 1 / 2 - Int.fract y` gives
   `f x = ∫ y in (-1/2)..(1/2), deriv f (x - y) * (B1 y : ℂ)`, and `deriv f (x - ·)` is orthogonal
   to every `exp (2π i j y)` with `|j| < n`.
2. For `1 ≤ n ≤ 3`, taking kernel `K = B1` already satisfies `∫ |B1| = 1 / 4 ≤ 40 / n`.
3. For `n ≥ 4`, taking `m = n / 2 ≥ 2` and the normalized Jackson kernel `J_m = c_m F_m^2`,
   `J_m * B1` is a trigonometric polynomial of frequencies `|j| ≤ 2m - 2 < n`, while
   `∫_{-1/2}^{1/2} |y| J_m(y) dy ≤ 5 / m` yields `∫_{-1/2}^{1/2} |B1 - J_m * B1| ≤ 15 / m ≤ 40 / n`.
4. Applying Minkowski's convolution inequality (`p = ⊤`, `p = 1`, and Hölder for `1 < p < ∞`)
   yields `eLpNorm f p ≤ ENNReal.ofReal (40 / n) * eLpNorm (deriv f) p`.
-/

namespace OMA.P_mo_389201

open MeasureTheory Set
open scoped ENNReal

private noncomputable def B1 (y : ℝ) : ℝ := 1 / 2 - Int.fract y

private lemma periodic_B1 : Function.Periodic B1 1 := fun y => by
  simp [B1, Int.fract_add_one]

private lemma measurable_B1 : Measurable B1 := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋ : ℝ)) := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  have hfract : Measurable Int.fract := measurable_id.sub hmono.measurable
  exact measurable_const.sub hfract

private lemma abs_B1_le (y : ℝ) : |B1 y| ≤ 1 / 2 := by
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have h1 : Int.fract y < 1 := Int.fract_lt_one y
  rw [B1, abs_le]
  constructor <;> linarith

private lemma intervalIntegrable_B1 (a b : ℝ) :
    IntervalIntegrable B1 volume a b := by
  refine intervalIntegrable_iff.mpr (IntegrableOn.of_bound (s := uIoc a b) measure_Ioc_lt_top
    measurable_B1.aestronglyMeasurable (1 / 2) ?_)
  filter_upwards with y
  exact abs_B1_le y

private lemma periodic_deriv {f : ℝ → ℂ} (hf : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := fun x => by
  have hfun : (fun t => f (t + 1)) = f := funext hf
  have hd : deriv (fun t => f (t + 1)) x = deriv f (x + 1) := deriv_comp_add_const f 1 x
  rw [hfun] at hd
  exact hd.symm

private lemma hasDerivAt_of_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiable one_ne_zero).differentiableAt).hasDerivAt

private lemma ibp_bernoulli {f : ℝ → ℂ} (hfper : Function.Periodic f 1)
    (hf : ContDiff ℝ 1 f) (hf0 : ∫ x in (0 : ℝ)..1, f x = 0) (x : ℝ) :
    f x = ∫ y in (-1 / 2 : ℝ)..(1 / 2), deriv f (x - y) * (B1 y : ℂ) := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hper_d : Function.Periodic (deriv f) 1 := periodic_deriv hfper
  have hper_prod : Function.Periodic (fun y => deriv f (x - y) * (B1 y : ℂ)) 1 := fun y => by
    have hd : deriv f (x - (y + 1)) = deriv f (x - y) := by
      have h1 : x - (y + 1) + 1 = x - y := by ring
      simpa [h1] using (hper_d (x - (y + 1))).symm
    have hb : B1 (y + 1) = B1 y := periodic_B1 y
    dsimp only
    rw [hd, hb]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  have h2 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [← h1, hper_prod.intervalIntegral_add_eq (-1 / 2) 0, h2]
  have hae : EqOn (fun y => deriv f (x - y) * (B1 y : ℂ))
      (fun y => deriv f (x - y) * (((1 / 2 - y : ℝ) : ℂ))) (Ioo 0 1) := by
    intro y hy
    have hfr : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy.1.le, hy.2⟩
    simp [B1, hfr]
  have hint_eq : ∫ y in (0 : ℝ)..1, deriv f (x - y) * (B1 y : ℂ) =
      ∫ y in (0 : ℝ)..1, deriv f (x - y) * (((1 / 2 - y : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo hae
  rw [hint_eq]
  let u : ℝ → ℂ := fun y => ((1 / 2 - y : ℝ) : ℂ)
  let v : ℝ → ℂ := fun y => f (x - y)
  have hu : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt u (-1 : ℂ) y := fun y _ => by
    have hr : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) - t) (-1 : ℝ) y :=
      (hasDerivAt_id y).const_sub (1 / 2)
    simpa [u] using hr.ofReal_comp
  have hv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt v (-deriv f (x - y)) y := fun y _ => by
    have hdiff : DifferentiableAt ℝ (fun t : ℝ => f (x - t)) y :=
      ((hf.differentiable one_ne_zero).differentiableAt).comp y
        ((differentiableAt_const x).sub differentiableAt_id)
    have hderiv : deriv (fun t : ℝ => f (x - t)) y = -deriv f (x - y) := by
      have hc := deriv_comp_const_sub f x y
      simpa using hc
    rw [← hderiv]
    exact hdiff.hasDerivAt
  have hu' : IntervalIntegrable (fun _ : ℝ => (-1 : ℂ)) volume 0 1 := intervalIntegrable_const
  have hv' : IntervalIntegrable (fun y => -deriv f (x - y)) volume 0 1 :=
    (hcont.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hsub : ∫ y in (0 : ℝ)..1, u y * (-deriv f (x - y)) =
      -∫ y in (0 : ℝ)..1, deriv f (x - y) * (((1 / 2 - y : ℝ) : ℂ)) := by
    simp only [u]
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun y _ => by ring
  have h0_eq : ∫ y in (0 : ℝ)..1, (-1 : ℂ) * v y = 0 := by
    simp only [neg_one_mul, intervalIntegral.integral_neg, neg_eq_zero, v]
    rw [intervalIntegral.integral_comp_sub_left f x, sub_zero]
    have hper_eq := hfper.intervalIntegral_add_eq (x - 1) 0
    rw [show x - 1 + 1 = x by ring, zero_add] at hper_eq
    rw [hper_eq, hf0]
  rw [hsub, h0_eq, sub_zero] at hibp
  have hbdy : u 1 * v 1 - u 0 * v 0 = -f x := by
    have hfx : f (x - 1) = f x := by simpa [sub_add_cancel] using (hfper (x - 1)).symm
    simp only [u, v, hfx]
    push_cast
    ring
  rw [hbdy] at hibp
  exact (neg_inj.mp hibp).symm

private lemma ortho_deriv_exp {f : ℝ → ℂ} (hfper : Function.Periodic f 1)
    (hf : ContDiff ℝ 1 f) {j : ℤ}
    (hfj : ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * j * x) = 0)
    (x : ℝ) :
    ∫ y in (-1 / 2 : ℝ)..(1 / 2), deriv f (x - y) *
      Complex.exp (2 * Real.pi * Complex.I * j * y) = 0 := by
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hper_d : Function.Periodic (deriv f) 1 := periodic_deriv hfper
  have hper_e : Function.Periodic (fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * j * (y : ℂ))) 1 :=
    fun y => by
      have harg : 2 * Real.pi * Complex.I * j * ((y + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * j * (y : ℂ) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Complex.ofReal_add, Complex.ofReal_one]; ring
      dsimp only
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hper_prod : Function.Periodic (fun y : ℝ => deriv f (x - y) *
      Complex.exp (2 * Real.pi * Complex.I * j * (y : ℂ))) 1 := fun y => by
    have hd : deriv f (x - (y + 1)) = deriv f (x - y) := by
      have h1 : x - (y + 1) + 1 = x - y := by ring
      simpa [h1] using (hper_d (x - (y + 1))).symm
    have he := hper_e y
    dsimp only at he ⊢
    rw [hd, he]
  have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  have h2 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [← h1, hper_prod.intervalIntegral_add_eq (-1 / 2) 0, h2]
  have hsubst : ∫ y in (0 : ℝ)..1, deriv f (x - y) * Complex.exp (2 * Real.pi * Complex.I * j * y) =
      Complex.exp (2 * Real.pi * Complex.I * j * x) *
        ∫ u in (0 : ℝ)..1, deriv f u * Complex.exp (-2 * Real.pi * Complex.I * j * u) := by
    have hpull : (fun y : ℝ => deriv f (x - y) * Complex.exp (2 * Real.pi * Complex.I * j * y)) =
        fun y : ℝ => Complex.exp (2 * Real.pi * Complex.I * j * x) *
          (deriv f (x - y) * Complex.exp (-2 * Real.pi * Complex.I * j * ((x - y : ℝ) : ℂ))) := by
      ext y
      have harg : 2 * Real.pi * Complex.I * j * (x : ℂ) +
          (-2 * Real.pi * Complex.I * j * ((x - y : ℝ) : ℂ)) =
          2 * Real.pi * Complex.I * j * (y : ℂ) := by push_cast; ring
      rw [mul_left_comm, ← Complex.exp_add, harg]
    rw [hpull, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_comp_sub_left
      (fun u : ℝ => deriv f u * Complex.exp (-2 * Real.pi * Complex.I * j * (u : ℂ))) x]
    have hper_neg : Function.Periodic
        (fun u : ℝ => deriv f u * Complex.exp (-2 * Real.pi * Complex.I * j * (u : ℂ))) 1 := fun u => by
      have harg : -2 * Real.pi * Complex.I * j * ((u + 1 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * j * (u : ℂ) + ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      have hd := hper_d u
      dsimp only
      rw [hd, harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hper_eq := hper_neg.intervalIntegral_add_eq (x - 1) 0
    rw [show x - 1 + 1 = x by ring, zero_add] at hper_eq
    rw [sub_zero, hper_eq]
  rw [hsubst]
  suffices hzero : ∫ u in (0 : ℝ)..1, deriv f u * Complex.exp (-2 * Real.pi * Complex.I * j * u) = 0 by
    rw [hzero, mul_zero]
  let c : ℂ := -2 * Real.pi * Complex.I * j
  have hc : ∀ u : ℝ, -2 * Real.pi * Complex.I * j * (u : ℂ) = c * (u : ℂ) := fun u => rfl
  let v : ℝ → ℂ := fun u => Complex.exp (c * u)
  have hu : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt f (deriv f u) u := fun u _ =>
    hasDerivAt_of_contDiff hf u
  have hv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt v (c * Complex.exp (c * u)) u := fun u _ => by
    have hmul : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c u := by
      simpa using (hasDerivAt_id u).ofReal_comp.const_mul c
    simpa [v, mul_comm] using hmul.cexp
  have hu' : IntervalIntegrable (deriv f) volume 0 1 := hcont.intervalIntegrable 0 1
  have hv' : IntervalIntegrable (fun u => c * Complex.exp (c * u)) volume 0 1 := by
    refine (continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hbdy : f 1 * v 1 - f 0 * v 0 = 0 := by
    have hf1 : f 1 = f 0 := by simpa using hfper 0
    have hv1 : v 1 = 1 := by
      simp only [v, c, Complex.ofReal_one, mul_one]
      have harg : -2 * Real.pi * Complex.I * (j : ℂ) = ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hv0 : v 0 = 1 := by simp [v]
    rw [hf1, hv1, hv0, sub_self]
  have hint : ∫ u in (0 : ℝ)..1, f u * (c * Complex.exp (c * u)) =
      c * ∫ u in (0 : ℝ)..1, f u * Complex.exp (-2 * Real.pi * Complex.I * j * u) := by
    have hfun : (fun u : ℝ => f u * (c * Complex.exp (c * u))) =
        fun u : ℝ => c * (f u * Complex.exp (-2 * Real.pi * Complex.I * j * u)) := by
      ext u; simp [c]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hbdy, hint, hfj, mul_zero, zero_sub] at hibp
  have heq : ∫ u in (0 : ℝ)..1, deriv f u * Complex.exp (-2 * Real.pi * Complex.I * j * u) =
      ∫ u in (0 : ℝ)..1, deriv f u * v u := by
    refine intervalIntegral.integral_congr fun u _ => rfl
  rw [heq]
  exact neg_eq_zero.mp hibp.symm

private noncomputable def fejerKernel (m : ℕ) (y : ℝ) : ℝ :=
  (1 / (m : ℝ)) *
    ‖∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))‖ ^ 2

private lemma fejerKernel_nonneg (m : ℕ) (y : ℝ) : 0 ≤ fejerKernel m y :=
  mul_nonneg (by positivity) (sq_nonneg _)

private lemma continuous_fejerKernel (m : ℕ) : Continuous (fejerKernel m) := by
  refine continuous_const.mul ((continuous_finsetSum _ fun k _ => ?_).norm.pow 2)
  exact (continuous_const.mul Complex.continuous_ofReal).cexp

private lemma periodic_fejerKernel (m : ℕ) : Function.Periodic (fejerKernel m) 1 := fun y => by
  simp only [fejerKernel]
  refine congrArg (fun x : ℂ => (1 / (m : ℝ)) * ‖x‖ ^ 2) (Finset.sum_congr rfl fun k _ => ?_)
  have harg : 2 * Real.pi * Complex.I * (k : ℂ) * ((y + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]; ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma fejerKernel_lower {m : ℕ} (hm : 2 ≤ m) {y : ℝ} (hy : |y| ≤ 1 / (8 * (m : ℝ))) :
    (m : ℝ) / 4 ≤ fejerKernel m y := by
  let S := ∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))
  have hre : (m : ℝ) / 2 ≤ S.re := by
    have hcos : ∀ k ∈ Finset.range m,
        (1 / 2 : ℝ) ≤ (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))).re := by
      intro k hk
      have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) =
          (((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
      have hklt : (k : ℝ) < m := Nat.cast_lt.mpr (Finset.mem_range.mp hk)
      have habs : |2 * Real.pi * (k : ℝ) * y| ≤ Real.pi / 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg k)]
        have hmpos : (0 : ℝ) < m := by positivity
        calc 2 * Real.pi * (k : ℝ) * |y| ≤ 2 * Real.pi * (m : ℝ) * (1 / (8 * (m : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hklt.le (by positivity)) hy (abs_nonneg _)
                (by positivity)
          _ = Real.pi / 4 := by field_simp; ring
          _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ habs
    have hsum : (∑ _k ∈ Finset.range m, (1 / 2 : ℝ)) ≤ S.re := by
      simpa [S, Complex.re_sum] using Finset.sum_le_sum hcos
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, div_eq_mul_inv] using hsum
  have hnorm : (m : ℝ) / 2 ≤ ‖S‖ := hre.trans (Complex.re_le_norm S)
  have hsq : ((m : ℝ) / 2) ^ 2 ≤ ‖S‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm 2
  have hmpos : (0 : ℝ) < m := by positivity
  calc (m : ℝ) / 4 = (1 / (m : ℝ)) * ((m : ℝ) / 2) ^ 2 := by field_simp; ring
    _ ≤ (1 / (m : ℝ)) * ‖S‖ ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)

private lemma norm_exp_sub_one_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    4 * |y| ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) - 1‖ := by
  have heq : ‖Complex.exp (2 * Real.pi * Complex.I * (y : ℂ)) - 1‖ =
      2 * |Real.sin (Real.pi * y)| := by
    have harg : 2 * Real.pi * Complex.I * (y : ℂ) = (((2 * Real.pi * y : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg two_pos.le (abs_nonneg _))]
    apply congrArg Real.sqrt
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hhalf : Real.cos (2 * Real.pi * y) = 1 - 2 * Real.sin (Real.pi * y) ^ 2 := by
      have h2 := Real.cos_two_mul (Real.pi * y)
      have h1 := Real.sin_sq_add_cos_sq (Real.pi * y)
      rw [show 2 * (Real.pi * y) = 2 * Real.pi * y by ring] at h2
      linarith
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    rw [mul_pow, sq_abs]
    nlinarith
  rw [heq]
  have hpiy : 0 ≤ Real.pi * |y| := by positivity
  have hpiy2 : Real.pi * |y| ≤ Real.pi / 2 := by
    calc Real.pi * |y| ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hsin := Real.mul_le_sin hpiy hpiy2
  have habs_sin : Real.sin (Real.pi * |y|) = |Real.sin (Real.pi * y)| := by
    have hnn : 0 ≤ Real.sin (Real.pi * |y|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hpiy (hpiy2.trans (by linarith [Real.pi_pos]))
    by_cases hy0 : 0 ≤ y
    · rw [abs_of_nonneg hy0] at hnn ⊢
      exact (abs_of_nonneg hnn).symm
    · have hyneg : y < 0 := lt_of_not_ge hy0
      rw [abs_of_neg hyneg, mul_neg, Real.sin_neg] at hnn
      rw [abs_of_neg hyneg, mul_neg, Real.sin_neg, ← abs_neg (Real.sin (Real.pi * y))]
      exact (abs_of_nonneg hnn).symm
  rw [← habs_sin]
  have h2 : 2 * |y| ≤ Real.sin (Real.pi * |y|) := by
    calc 2 * |y| = (2 / Real.pi) * (Real.pi * |y|) := by field_simp
      _ ≤ Real.sin (Real.pi * |y|) := hsin
  linarith

private lemma fejerKernel_upper {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy0 : y ≠ 0) (hy : |y| ≤ 1 / 2) :
    fejerKernel m y ≤ 1 / (4 * (m : ℝ) * y ^ 2) := by
  let w := Complex.exp (2 * Real.pi * Complex.I * (y : ℂ))
  have hgeom : (∑ k ∈ Finset.range m, w ^ k) * (w - 1) = w ^ m - 1 :=
    geom_sum_mul w m
  have hsum_eq : ∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) =
      ∑ k ∈ Finset.range m, w ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hwm : ‖w ^ m - 1‖ ≤ 2 := by
    calc ‖w ^ m - 1‖ ≤ ‖w ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖w‖ ^ m + 1 := by simp
      _ = 1 ^ m + 1 := by
          have hw : ‖w‖ = 1 := by
            have harg : 2 * Real.pi * Complex.I * (y : ℂ) = (((2 * Real.pi * y : ℝ) : ℂ)) * Complex.I := by
              push_cast; ring
            rw [show w = Complex.exp ((((2 * Real.pi * y : ℝ) : ℂ)) * Complex.I) from congrArg Complex.exp harg,
              Complex.norm_exp_ofReal_mul_I]
          rw [hw]
      _ = 2 := by norm_num
  have hprod : ‖∑ k ∈ Finset.range m, w ^ k‖ * ‖w - 1‖ ≤ 2 := by
    rw [← norm_mul, hgeom]
    exact hwm
  have hw1 : 4 * |y| ≤ ‖w - 1‖ := norm_exp_sub_one_ge hy
  have hypos : 0 < |y| := abs_pos.mpr hy0
  have hS : ‖∑ k ∈ Finset.range m, w ^ k‖ ≤ 1 / (2 * |y|) := by
    have hmul : ‖∑ k ∈ Finset.range m, w ^ k‖ * (4 * |y|) ≤ 2 := by
      calc ‖∑ k ∈ Finset.range m, w ^ k‖ * (4 * |y|)
          ≤ ‖∑ k ∈ Finset.range m, w ^ k‖ * ‖w - 1‖ :=
            mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
        _ ≤ 2 := hprod
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsq : ‖∑ k ∈ Finset.range m, w ^ k‖ ^ 2 ≤ (1 / (2 * |y|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hS 2
  rw [fejerKernel, hsum_eq]
  have hmpos : (0 : ℝ) < m := by positivity
  calc (1 / (m : ℝ)) * ‖∑ k ∈ Finset.range m, w ^ k‖ ^ 2
      ≤ (1 / (m : ℝ)) * (1 / (2 * |y|)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / (4 * (m : ℝ) * y ^ 2) := by rw [div_pow, mul_pow, sq_abs]; ring_nf

private noncomputable def jacksonDenom (m : ℕ) : ℝ :=
  ∫ y in (-1 / 2 : ℝ)..(1 / 2), (fejerKernel m y) ^ 2

private lemma jacksonDenom_ge {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) / 64 ≤ jacksonDenom m := by
  have hmpos : (0 : ℝ) < m := by positivity
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  let a : ℝ := -1 / (8 * (m : ℝ))
  let b : ℝ := 1 / (8 * (m : ℝ))
  have ha : (-1 / 2 : ℝ) ≤ a := by
    have : (2 : ℝ) ≤ 8 * (m : ℝ) := by linarith
    have hle : -(1 / 2 : ℝ) ≤ -(1 / (8 * (m : ℝ))) := neg_le_neg (one_div_le_one_div_of_le two_pos this)
    simpa only [a, neg_div] using hle
  have hab : a ≤ b := by
    have hpos : (0 : ℝ) < 1 / (8 * (m : ℝ)) := by positivity
    dsimp [a, b]; rw [neg_div]; linarith
  have hb : b ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ 8 * (m : ℝ) := by linarith
    exact one_div_le_one_div_of_le two_pos this
  have hcont : Continuous (fun y => (fejerKernel m y) ^ 2) := (continuous_fejerKernel m).pow 2
  have h1 : ∫ y in a..b, (fejerKernel m y) ^ 2 ≤ jacksonDenom m := by
    have hsplit1 : ∫ y in (-1 / 2 : ℝ)..(1 / 2), (fejerKernel m y) ^ 2 =
        (∫ y in (-1 / 2 : ℝ)..b, (fejerKernel m y) ^ 2) +
        (∫ y in b..(1 / 2), (fejerKernel m y) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hsplit2 : ∫ y in (-1 / 2 : ℝ)..b, (fejerKernel m y) ^ 2 =
        (∫ y in (-1 / 2 : ℝ)..a, (fejerKernel m y) ^ 2) +
        (∫ y in a..b, (fejerKernel m y) ^ 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
    have hnonneg1 : 0 ≤ ∫ y in (-1 / 2 : ℝ)..a, (fejerKernel m y) ^ 2 :=
      intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _
    have hnonneg2 : 0 ≤ ∫ y in b..(1 / 2), (fejerKernel m y) ^ 2 :=
      intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _
    rw [jacksonDenom, hsplit1, hsplit2]
    linarith
  have h2 : (m : ℝ) / 64 ≤ ∫ y in a..b, (fejerKernel m y) ^ 2 := by
    have hconst : ∫ _y in a..b, ((m : ℝ) / 4) ^ 2 ≤ ∫ y in a..b, (fejerKernel m y) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hcont.intervalIntegrable _ _) fun y hy => ?_
      have hyabs : |y| ≤ 1 / (8 * (m : ℝ)) := by
        rw [abs_le]
        have hy1 : -1 / (8 * (m : ℝ)) ≤ y := hy.1
        rw [neg_div] at hy1
        exact ⟨hy1, hy.2⟩
      exact pow_le_pow_left₀ (by positivity) (fejerKernel_lower hm hyabs) 2
    have hval : ∫ _y in a..b, ((m : ℝ) / 4) ^ 2 = (m : ℝ) / 64 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      dsimp [a, b]
      field_simp
      ring
    linarith
  exact h2.trans h1

private noncomputable def jacksonKernel (m : ℕ) (y : ℝ) : ℝ :=
  (fejerKernel m y) ^ 2 / jacksonDenom m

private lemma jackson_moment_le {m : ℕ} (hm : 2 ≤ m) :
    ∫ y in (-1 / 2 : ℝ)..(1 / 2), |y| * jacksonKernel m y ≤ 5 / (m : ℝ) := by
  have hmpos : (0 : ℝ) < m := by positivity
  have hden : (m : ℝ) / 64 ≤ jacksonDenom m := jacksonDenom_ge hm
  have hden_pos : 0 < jacksonDenom m := lt_of_lt_of_le (by positivity) hden
  have hcontF : Continuous (fun y => (fejerKernel m y) ^ 2) := (continuous_fejerKernel m).pow 2
  have hcont_abs : Continuous (fun y => |y| * (fejerKernel m y) ^ 2) :=
    continuous_abs.mul hcontF
  let a : ℝ := -1 / (m : ℝ)
  let b : ℝ := 1 / (m : ℝ)
  have ha : (-1 / 2 : ℝ) ≤ a := by
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hle : -(1 / 2 : ℝ) ≤ -(1 / (m : ℝ)) := neg_le_neg (one_div_le_one_div_of_le two_pos hm_real)
    simpa only [a, neg_div] using hle
  have hab : a ≤ b := by
    have hpos : (0 : ℝ) < 1 / (m : ℝ) := by positivity
    dsimp [a, b]; rw [neg_div]; linarith
  have hb : b ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by exact_mod_cast hm)
  have hsplit : ∫ y in (-1 / 2 : ℝ)..(1 / 2), |y| * (fejerKernel m y) ^ 2 =
      (∫ y in (-1 / 2 : ℝ)..a, |y| * (fejerKernel m y) ^ 2) +
      (∫ y in a..b, |y| * (fejerKernel m y) ^ 2) +
      (∫ y in b..(1 / 2), |y| * (fejerKernel m y) ^ 2) := by
    have s1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (μ := volume) (-1 / 2) b)
      (hcont_abs.intervalIntegrable (μ := volume) b (1 / 2))
    have s2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_abs.intervalIntegrable (μ := volume) (-1 / 2) a)
      (hcont_abs.intervalIntegrable (μ := volume) a b)
    linarith
  have hmid : ∫ y in a..b, |y| * (fejerKernel m y) ^ 2 ≤ (1 / (m : ℝ)) * jacksonDenom m := by
    have h1 : ∫ y in a..b, |y| * (fejerKernel m y) ^ 2 ≤
        ∫ y in a..b, (1 / (m : ℝ)) * (fejerKernel m y) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab (hcont_abs.intervalIntegrable _ _)
        (continuous_const.mul hcontF |>.intervalIntegrable _ _) fun y hy => ?_
      have hy1 : -1 / (m : ℝ) ≤ y := hy.1
      rw [neg_div] at hy1
      have hyabs : |y| ≤ 1 / (m : ℝ) := abs_le.mpr ⟨hy1, hy.2⟩
      exact mul_le_mul_of_nonneg_right hyabs (sq_nonneg _)
    have h2 : ∫ y in a..b, (fejerKernel m y) ^ 2 ≤ jacksonDenom m := by
      have s1 := intervalIntegral.integral_add_adjacent_intervals
        (hcontF.intervalIntegrable (μ := volume) (-1 / 2) b)
        (hcontF.intervalIntegrable (μ := volume) b (1 / 2))
      have s2 := intervalIntegral.integral_add_adjacent_intervals
        (hcontF.intervalIntegrable (μ := volume) (-1 / 2) a)
        (hcontF.intervalIntegrable (μ := volume) a b)
      have n1 : 0 ≤ ∫ y in (-1 / 2 : ℝ)..a, (fejerKernel m y) ^ 2 :=
        intervalIntegral.integral_nonneg ha fun _ _ => sq_nonneg _
      have n2 : 0 ≤ ∫ y in b..(1 / 2), (fejerKernel m y) ^ 2 :=
        intervalIntegral.integral_nonneg hb fun _ _ => sq_nonneg _
      rw [jacksonDenom]; linarith
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have htail_pos : ∀ y ∈ Icc b (1 / 2),
      |y| * (fejerKernel m y) ^ 2 ≤ (1 / (16 * (m : ℝ) ^ 2)) * (y ^ (-3 : ℤ)) := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le (by positivity : (0 : ℝ) < b) hy.1
    have hyabs : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hy.2⟩
    have hup := fejerKernel_upper (by omega : 1 ≤ m) hypos.ne' hyabs
    have hsq := pow_le_pow_left₀ (fejerKernel_nonneg m y) hup 2
    rw [abs_of_pos hypos]
    calc y * (fejerKernel m y) ^ 2
        ≤ y * (1 / (4 * (m : ℝ) * y ^ 2)) ^ 2 := mul_le_mul_of_nonneg_left hsq hypos.le
      _ = (1 / (16 * (m : ℝ) ^ 2)) * (y ^ (-3 : ℤ)) := by
          rw [zpow_neg, show (y ^ (3 : ℤ)) = y ^ 3 from rfl]
          field_simp; ring
  have hint_right : ∫ y in b..(1 / 2), |y| * (fejerKernel m y) ^ 2 ≤ 1 / 32 := by
    have hanti : ∫ y in b..(1 / 2), (y ^ (-3 : ℤ)) = (m : ℝ) ^ 2 / 2 - 2 := by
      have hd : ∀ y ∈ uIcc b (1 / 2),
          HasDerivAt (fun t : ℝ => -1 / (2 * t ^ 2)) (y ^ (-3 : ℤ)) y := fun y hy => by
        rw [uIcc_of_le hb] at hy
        have hy0 : y ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℝ) < b) hy.1).ne'
        have hpow : HasDerivAt (fun t : ℝ => t ^ (-2 : ℤ)) ((-2 : ℤ) * y ^ (-3 : ℤ)) y := by
          simpa using hasDerivAt_zpow (-2 : ℤ) y (Or.inl hy0)
        have heq : (fun t : ℝ => -1 / (2 * t ^ 2)) = fun t => (-1 / 2 : ℝ) * t ^ (-2 : ℤ) := by
          ext t; rw [zpow_neg]; field_simp
        have hd_eq : HasDerivAt (fun t : ℝ => (-1 / 2 : ℝ) * t ^ (-2 : ℤ))
            ((-1 / 2 : ℝ) * ((-2 : ℤ) * y ^ (-3 : ℤ))) y := hpow.const_mul (-1 / 2 : ℝ)
        rw [← heq] at hd_eq
        have hval : (-1 / 2 : ℝ) * (((-2 : ℤ) : ℝ) * y ^ (-3 : ℤ)) = y ^ (-3 : ℤ) := by
          push_cast; ring
        rw [hval] at hd_eq
        exact hd_eq
      have hcont_z : ContinuousOn (fun t : ℝ => t ^ (-3 : ℤ)) (uIcc b (1 / 2)) := by
        refine ContinuousOn.zpow₀ continuousOn_id (-3) fun y hy => ?_
        rw [uIcc_of_le hb] at hy
        exact Or.inl (lt_of_lt_of_le (by positivity : (0 : ℝ) < b) hy.1).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont_z.intervalIntegrable]
      dsimp [b]; field_simp; ring
    have hcont_r : ContinuousOn (fun t : ℝ => (1 / (16 * (m : ℝ) ^ 2)) * t ^ (-3 : ℤ)) (uIcc b (1 / 2)) :=
      continuousOn_const.mul (ContinuousOn.zpow₀ continuousOn_id (-3) fun y hy => by
        rw [uIcc_of_le hb] at hy
        exact Or.inl (lt_of_lt_of_le (by positivity : (0 : ℝ) < b) hy.1).ne')
    have hmono := intervalIntegral.integral_mono_on hb (hcont_abs.intervalIntegrable (μ := volume) _ _)
      (hcont_r.intervalIntegrable (μ := volume)) htail_pos
    rw [intervalIntegral.integral_const_mul, hanti] at hmono
    calc ∫ y in b..(1 / 2), |y| * (fejerKernel m y) ^ 2
        ≤ (1 / (16 * (m : ℝ) ^ 2)) * ((m : ℝ) ^ 2 / 2 - 2) := hmono
      _ ≤ (1 / (16 * (m : ℝ) ^ 2)) * ((m : ℝ) ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 32 := by field_simp; ring
  have hint_left : ∫ y in (-1 / 2 : ℝ)..a, |y| * (fejerKernel m y) ^ 2 ≤ 1 / 32 := by
    have heven : ∀ y : ℝ, fejerKernel m (-y) = fejerKernel m y := fun y => by
      simp only [fejerKernel]
      congr 2
      have hconj : ∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((-y : ℝ) : ℂ)) =
          star (∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) := by
        rw [star_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * ((-y : ℝ) : ℂ) =
            (((- (2 * Real.pi * (k : ℝ) * y) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        have h2 : 2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ) =
            (((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [h1, h2, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal]
        simp
      rw [hconj, norm_star]
    have hcomp := intervalIntegral.integral_comp_neg (fun y => |y| * (fejerKernel m y) ^ 2) (a := -1 / 2) (b := a)
    have hfun : (fun y => |-y| * (fejerKernel m (-y)) ^ 2) = fun y => |y| * (fejerKernel m y) ^ 2 := by
      ext y; rw [abs_neg, heven]
    rw [hfun] at hcomp
    have hneg_a : -a = b := by dsimp [a, b]; ring
    have hneg_half : -(-1 / 2 : ℝ) = 1 / 2 := by ring
    rw [hneg_a, hneg_half] at hcomp
    linarith
  have htot : ∫ y in (-1 / 2 : ℝ)..(1 / 2), |y| * (fejerKernel m y) ^ 2 ≤
      (1 / (m : ℝ)) * jacksonDenom m + 1 / 16 := by linarith
  have hdiv : (1 / (m : ℝ)) * jacksonDenom m + 1 / 16 ≤ (5 / (m : ℝ)) * jacksonDenom m := by
    have h1 : (1 / 16 : ℝ) ≤ (4 / (m : ℝ)) * jacksonDenom m := by
      have : (4 / (m : ℝ)) * ((m : ℝ) / 64) = 1 / 16 := by field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ 4 / (m : ℝ))]
    linarith [show (5 / (m : ℝ)) * jacksonDenom m = (1 / (m : ℝ)) * jacksonDenom m + (4 / (m : ℝ)) * jacksonDenom m by ring]
  have hpull : ∫ y in (-1 / 2 : ℝ)..(1 / 2), |y| * jacksonKernel m y =
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), |y| * (fejerKernel m y) ^ 2) / jacksonDenom m := by
    have hfun : (fun y => |y| * jacksonKernel m y) =
        fun y => (jacksonDenom m)⁻¹ * (|y| * (fejerKernel m y) ^ 2) := by
      ext y; simp [jacksonKernel]; ring
    rw [hfun, intervalIntegral.integral_const_mul, mul_comm, ← div_eq_mul_inv]
  rw [hpull, div_le_iff₀ hden_pos]
  exact htot.trans hdiv

private lemma eLpNorm_conv_le (p : ℝ≥0∞) (hp : 1 ≤ p)
    {g : ℝ → ℂ} (hgper : Function.Periodic g 1) (hgcont : Continuous g)
    {K : ℝ → ℝ} (hKmeas : Measurable K) (hKbd : ∃ C, ∀ y, |K y| ≤ C)
    {f : ℝ → ℂ} (hf_eq : ∀ x, f x = ∫ y in (-1 / 2 : ℝ)..(1 / 2), g (x - y) * (K y : ℂ)) :
    eLpNorm f p (volume.restrict (Ioo 0 1)) ≤
      ENNReal.ofReal (∫ y in (-1 / 2 : ℝ)..(1 / 2), |K y|) *
        eLpNorm g p (volume.restrict (Ioo 0 1)) := by
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  let ν := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))
  obtain ⟨CK, hCK⟩ := hKbd
  have hKint : Integrable (fun y => |K y|) ν := by
    refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top
      hKmeas.abs.aestronglyMeasurable CK (ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hCK y)).integrable
  have hK_lint : ENNReal.ofReal (∫ y in (-1 / 2 : ℝ)..(1 / 2), |K y|) = ∫⁻ y, ‖K y‖ₑ ∂ν := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ENNReal.ofReal (∫ y, |K y| ∂ν) = _
    rw [ofReal_integral_eq_lintegral_ofReal hKint (ae_of_all _ fun y => abs_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [Real.enorm_eq_ofReal_abs]
  have hf_bound : ∀ x : ℝ, ‖f x‖ₑ ≤ ∫⁻ y, ‖g (x - y)‖ₑ * ‖K y‖ₑ ∂ν := fun x => by
    rw [hf_eq x, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    refine lintegral_congr fun y => ?_
    rw [enorm_mul]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, ofReal_norm]
  rw [hK_lint]
  by_cases hptop : p = ⊤
  · subst hptop
    rw [eLpNorm_exponent_top]
    have hg_all : ∀ z : ℝ, ‖g z‖ₑ ≤ eLpNormEssSup g μ := by
      intro z
      by_contra hlt
      push Not at hlt
      let z' := Int.fract z
      have hz'eq : g z' = g z := by
        have hper_int := hgper.int_mul ⌊z⌋
        rw [mul_one] at hper_int
        have hper_z := hper_int (Int.fract z)
        dsimp only [z']
        rw [← hper_z, Int.fract_add_floor z]
      have hopen : IsOpen {w : ℝ | eLpNormEssSup g μ < ‖g w‖ₑ} :=
        isOpen_lt continuous_const (continuous_enorm.comp hgcont)
      have hmem : z' ∈ {w : ℝ | eLpNormEssSup g μ < ‖g w‖ₑ} := by
        simpa [hz'eq] using hlt
      have hz'cl : z' ∈ closure (Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo zero_ne_one]
        exact ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩
      obtain ⟨w, hw_open, hw_Ioo⟩ := mem_closure_iff.mp hz'cl _ hopen hmem
      have hpos : 0 < μ {w : ℝ | eLpNormEssSup g μ < ‖g w‖ₑ} := by
        rw [Measure.restrict_apply₀ (hopen.measurableSet.nullMeasurableSet)]
        exact (hopen.inter isOpen_Ioo).measure_pos volume ⟨w, hw_open, hw_Ioo⟩
      have hae := ae_le_eLpNormEssSup (f := g) (μ := μ)
      have hzero : μ {w : ℝ | eLpNormEssSup g μ < ‖g w‖ₑ} = 0 := by
        simpa [ae_iff] using hae
      exact hpos.ne' hzero
    refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
    calc ‖f x‖ₑ ≤ ∫⁻ y, ‖g (x - y)‖ₑ * ‖K y‖ₑ ∂ν := hf_bound x
      _ ≤ ∫⁻ y, eLpNormEssSup g μ * ‖K y‖ₑ ∂ν :=
          lintegral_mono fun y => mul_le_mul_of_nonneg_right (hg_all (x - y)) bot_le
      _ = (∫⁻ y, ‖K y‖ₑ ∂ν) * eLpNormEssSup g μ := by
          rw [lintegral_const_mul (eLpNormEssSup g μ) (f := fun y => ‖K y‖ₑ)
            (continuous_enorm.measurable.comp hKmeas), mul_comm]
  · have hp_ne_zero : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hptop,
        eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne_zero hptop]
    let q : ℝ := p.toReal
    have hq_ge : 1 ≤ q := by simpa [q] using ENNReal.toReal_mono hptop hp
    have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge
    change (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) ≤
        (∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ^ (1 / q)
    have hK_enorm_meas : Measurable (fun y => ‖K y‖ₑ) := continuous_enorm.measurable.comp hKmeas
    have hg_enorm_meas : Measurable (fun p : ℝ × ℝ => ‖g (p.1 - p.2)‖ₑ) :=
      continuous_enorm.measurable.comp (hgcont.measurable.comp (measurable_fst.sub measurable_snd))
    have hshift : ∀ y : ℝ, ∫⁻ x, ‖g (x - y)‖ₑ ^ q ∂μ = ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := fun y => by
      let F : ℝ → ℝ := fun z => ‖g z‖ ^ q
      have hFcont : Continuous F := hgcont.norm.rpow_const fun _ => Or.inr hq_pos.le
      have hFper : Function.Periodic F 1 := fun z => by simp [F, hgper z]
      have hF_enorm : ∀ z : ℝ, ‖g z‖ₑ ^ q = ENNReal.ofReal (F z) := fun z => by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
      have hL : ∫⁻ x, ‖g (x - y)‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, F (x - y)) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hintF : Integrable (fun x => F (x - y)) μ :=
          (hFcont.comp (continuous_id.sub continuous_const)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have heq := ofReal_integral_eq_lintegral_ofReal hintF
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
        change _ = ENNReal.ofReal (∫ x, F (x - y) ∂μ)
        rw [heq]
        exact lintegral_congr fun x => hF_enorm (x - y)
      have hR : ∫⁻ x, ‖g x‖ₑ ^ q ∂μ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, F x) := by
        rw [intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        have hintF : Integrable F μ := hFcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
        have heq := ofReal_integral_eq_lintegral_ofReal hintF
          (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg _) _)
        change _ = ENNReal.ofReal (∫ x, F x ∂μ)
        rw [heq]
        exact lintegral_congr fun x => hF_enorm x
      rw [hL, hR]
      congr 1
      have hy1 : (-y : ℝ) + 1 = 1 - y := by ring
      have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
      rw [intervalIntegral.integral_comp_sub_right F y, zero_sub, ← hy1,
          hFper.intervalIntegral_add_eq (-y) 0, h01]
    rcases eq_or_lt_of_le hq_ge with hq1 | hqgt
    · rw [← hq1]
      have hbound : ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ) ∂μ ≤
          (∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂μ) := by
        calc ∫⁻ x, ‖f x‖ₑ ^ (1 : ℝ) ∂μ
            = ∫⁻ x, ‖f x‖ₑ ∂μ := by simp
          _ ≤ ∫⁻ x, (∫⁻ y, ‖g (x - y)‖ₑ * ‖K y‖ₑ ∂ν) ∂μ := lintegral_mono hf_bound
          _ = ∫⁻ y, (∫⁻ x, ‖g (x - y)‖ₑ * ‖K y‖ₑ ∂μ) ∂ν := by
              refine lintegral_lintegral_swap ?_
              exact (hg_enorm_meas.mul (hK_enorm_meas.comp measurable_snd)).aemeasurable
          _ = ∫⁻ y, (∫⁻ x, ‖g (x - y)‖ₑ ∂μ) * ‖K y‖ₑ ∂ν := by
              refine lintegral_congr fun y => lintegral_mul_const _ ?_
              exact continuous_enorm.measurable.comp (hgcont.measurable.comp (measurable_id.sub measurable_const))
          _ = ∫⁻ y, (∫⁻ x, ‖g x‖ₑ ∂μ) * ‖K y‖ₑ ∂ν := by
              refine lintegral_congr fun y => ?_
              have hs := hshift y
              rw [← hq1] at hs
              simp only [ENNReal.rpow_one] at hs
              rw [hs]
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ (1 : ℝ) ∂μ) := by
              rw [lintegral_const_mul _ hK_enorm_meas, mul_comm]
              simp
      simpa using hbound
    · have hr := Real.HolderConjugate.conjExponent hqgt
      let r : ℝ := q.conjExponent
      have hr_pos : 0 < r := hr.symm.pos
      have hr_symm : r.HolderConjugate q := hr.symm
      have hinv : 1 / r + 1 / q = 1 := by simpa only [one_div] using hr_symm.inv_add_inv_eq_one
      have hf_q_pt : ∀ x : ℝ, ‖f x‖ₑ ^ q ≤
          (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) * (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) := fun x => by
        let u : ℝ → ℝ≥0∞ := fun y => ‖K y‖ₑ ^ (1 / r)
        let v : ℝ → ℝ≥0∞ := fun y => ‖K y‖ₑ ^ (1 / q) * ‖g (x - y)‖ₑ
        have huv : ∀ y, ‖g (x - y)‖ₑ * ‖K y‖ₑ = u y * v y := fun y => by
          by_cases hK0 : ‖K y‖ₑ = 0
          · dsimp [u, v]
            rw [hK0, mul_zero, ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / r), zero_mul]
          · calc ‖g (x - y)‖ₑ * ‖K y‖ₑ
                = ‖K y‖ₑ * ‖g (x - y)‖ₑ := mul_comm _ _
              _ = (‖K y‖ₑ ^ (1 / r) * ‖K y‖ₑ ^ (1 / q)) * ‖g (x - y)‖ₑ := by
                  rw [← ENNReal.rpow_add _ _ hK0 enorm_ne_top, hinv, ENNReal.rpow_one]
              _ = u y * v y := by dsimp [u, v]; ring
        have hu_meas : Measurable u :=
          hK_enorm_meas.pow (measurable_const : Measurable fun _ : ℝ => 1 / r)
        have hv_meas : Measurable v :=
          (hK_enorm_meas.pow (measurable_const : Measurable fun _ : ℝ => 1 / q)).mul
            (continuous_enorm.measurable.comp (hgcont.measurable.comp (measurable_const.sub measurable_id)))
        have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hr_symm
          hu_meas.aemeasurable hv_meas.aemeasurable
        have hu_int : (∫⁻ y, u y ^ r ∂ν) ^ (1 / r) = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (1 / r) := by
          congr 1
          refine lintegral_congr fun y => ?_
          dsimp [u]
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
        have hv_int : (∫⁻ y, v y ^ q ∂ν) ^ (1 / q) =
            (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ^ (1 / q) := by
          congr 1
          refine lintegral_congr fun y => ?_
          dsimp [v]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
              one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        have hstep : ‖f x‖ₑ ≤ (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (1 / r) *
            (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ^ (1 / q) := by
          calc ‖f x‖ₑ ≤ ∫⁻ y, ‖g (x - y)‖ₑ * ‖K y‖ₑ ∂ν := hf_bound x
            _ = ∫⁻ y, (u * v) y ∂ν := lintegral_congr huv
            _ ≤ (∫⁻ y, u y ^ r ∂ν) ^ (1 / r) * (∫⁻ y, v y ^ q ∂ν) ^ (1 / q) := hholder
            _ = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (1 / r) *
                (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ^ (1 / q) := by rw [hu_int, hv_int]
        calc ‖f x‖ₑ ^ q
            ≤ ((∫⁻ y, ‖K y‖ₑ ∂ν) ^ (1 / r) *
                (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ^ (1 / q)) ^ q :=
              ENNReal.rpow_le_rpow hstep hq_pos.le
          _ = ((∫⁻ y, ‖K y‖ₑ ∂ν) ^ (1 / r)) ^ q *
                ((∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ^ (1 / q)) ^ q :=
              ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) *
                (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) := by
              rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_eq_div,
                  one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
      have hswap : ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ∂μ =
          (∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by
        calc ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ∂μ
            = ∫⁻ y, (∫⁻ x, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂μ) ∂ν := by
                refine lintegral_lintegral_swap ?_
                exact ((hK_enorm_meas.comp measurable_snd).mul
                  (hg_enorm_meas.pow (measurable_const : Measurable fun _ : ℝ × ℝ => q))).aemeasurable
          _ = ∫⁻ y, ‖K y‖ₑ * (∫⁻ x, ‖g (x - y)‖ₑ ^ q ∂μ) ∂ν := by
                refine lintegral_congr fun y => lintegral_const_mul _ ?_
                exact (continuous_enorm.measurable.comp
                  (hgcont.measurable.comp (measurable_id.sub measurable_const))).pow
                    (measurable_const : Measurable fun _ : ℝ => q)
          _ = ∫⁻ y, ‖K y‖ₑ * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) ∂ν := by
                refine lintegral_congr fun y => ?_; rw [hshift y]
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by
                rw [lintegral_mul_const _ hK_enorm_meas]
      have hlint_q : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ ≤
          (∫⁻ y, ‖K y‖ₑ ∂ν) ^ q * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by
        calc ∫⁻ x, ‖f x‖ₑ ^ q ∂μ
            ≤ ∫⁻ x, (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) *
                (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ∂μ := lintegral_mono hf_q_pt
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) *
                ∫⁻ x, (∫⁻ y, ‖K y‖ₑ * ‖g (x - y)‖ₑ ^ q ∂ν) ∂μ := by
                refine lintegral_const_mul _ ?_
                exact Measurable.lintegral_prod_right'
                  ((hK_enorm_meas.comp measurable_snd).mul
                    (hg_enorm_meas.pow (measurable_const : Measurable fun _ : ℝ × ℝ => q)))
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) * ((∫⁻ y, ‖K y‖ₑ ∂ν) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ)) := by
                rw [hswap]
          _ = ((∫⁻ y, ‖K y‖ₑ ∂ν) ^ (q / r) * (∫⁻ y, ‖K y‖ₑ ∂ν)) * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by
                ring
          _ = (∫⁻ y, ‖K y‖ₑ ∂ν) ^ q * (∫⁻ x, ‖g x‖ₑ ^ q ∂μ) := by
                congr 1
                by_cases hK0 : ∫⁻ y, ‖K y‖ₑ ∂ν = 0
                · rw [hK0, ENNReal.zero_rpow_of_pos (div_pos hq_pos hr_pos), zero_mul,
                      ENNReal.zero_rpow_of_pos hq_pos]
                · have hKtop : ∫⁻ y, ‖K y‖ₑ ∂ν ≠ ⊤ := by
                    rw [← hK_lint]; exact ENNReal.ofReal_ne_top
                  have hadd : q / r + 1 = q := by
                    have hmul : q * (1 / r + 1 / q) = q * 1 := congrArg (q * ·) hinv
                    have hq0 : q ≠ 0 := hq_pos.ne'
                    calc q / r + 1 = q * (1 / r + 1 / q) := by field_simp
                      _ = q * 1 := hmul
                      _ = q := mul_one q
                  conv_lhs => rhs; rw [← ENNReal.rpow_one (∫⁻ y, ‖K y‖ₑ ∂ν)]
                  rw [← ENNReal.rpow_add _ _ hK0 hKtop, hadd]
      have hfinal := ENNReal.rpow_le_rpow hlint_q (by positivity : 0 ≤ 1 / q)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one] at hfinal
      exact hfinal

private lemma periodic_jacksonKernel (m : ℕ) : Function.Periodic (jacksonKernel m) 1 := fun y => by
  simp [jacksonKernel, periodic_fejerKernel m y]

private lemma measurable_jacksonKernel (m : ℕ) : Measurable (jacksonKernel m) :=
  (((continuous_fejerKernel m).pow 2).div_const _).measurable

private lemma jacksonKernel_nonneg (m : ℕ) (y : ℝ) : 0 ≤ jacksonKernel m y := by
  by_cases h0 : 0 ≤ jacksonDenom m
  · exact div_nonneg (sq_nonneg _) h0
  · have : 0 ≤ jacksonDenom m :=
      intervalIntegral.integral_nonneg (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) fun _ _ => sq_nonneg _
    exact (h0 this).elim

private lemma jacksonKernel_integral_one {m : ℕ} (hm : 2 ≤ m) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2), jacksonKernel m u = 1 := by
  have hden : 0 < jacksonDenom m := lt_of_lt_of_le (by positivity) (jacksonDenom_ge hm)
  have hfun : jacksonKernel m = fun u => (jacksonDenom m)⁻¹ * (fejerKernel m u) ^ 2 := by
    ext u; simp [jacksonKernel, div_eq_inv_mul]
  rw [hfun, intervalIntegral.integral_const_mul]
  change (jacksonDenom m)⁻¹ * jacksonDenom m = 1
  exact inv_mul_cancel₀ hden.ne'

private noncomputable def jacksonConvB1 (m : ℕ) (y : ℝ) : ℝ :=
  ∫ u in (-1 / 2 : ℝ)..(1 / 2), jacksonKernel m (y - u) * B1 u

private lemma measurable_jacksonConvB1 (m : ℕ) : Measurable (jacksonConvB1 m) := by
  let F : ℝ × ℝ → ℝ := fun p => jacksonKernel m (p.1 - p.2) * B1 p.2
  have hF : Measurable F :=
    ((measurable_jacksonKernel m).comp (measurable_fst.sub measurable_snd)).mul
      (measurable_B1.comp measurable_snd)
  have heq : jacksonConvB1 m = fun y => ∫ u in Ioo (-1 / 2 : ℝ) (1 / 2), F (y, u) := by
    ext y
    rw [jacksonConvB1, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [heq]
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

private lemma jacksonKernel_bound (m : ℕ) : ∃ C, ∀ y, |jacksonKernel m y| ≤ C := by
  have hcont : Continuous (jacksonKernel m) := ((continuous_fejerKernel m).pow 2).div_const _
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
    hcont.abs.continuousOn
  refine ⟨C, fun y => ?_⟩
  have hper := (periodic_jacksonKernel m).int_mul ⌊y⌋
  rw [mul_one] at hper
  have heq : jacksonKernel m y = jacksonKernel m (Int.fract y) := by
    conv_lhs => rw [← Int.fract_add_floor y]
    exact hper (Int.fract y)
  rw [heq]
  exact hC ⟨Int.fract y, ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩, rfl⟩

private lemma jacksonConvB1_bound (m : ℕ) : ∃ C, ∀ y, |jacksonConvB1 m y| ≤ C := by
  obtain ⟨CJ, hCJ⟩ := jacksonKernel_bound m
  refine ⟨CJ * (1 / 2), fun y => ?_⟩
  rw [jacksonConvB1, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
  refine (norm_integral_le_integral_norm (fun u => jacksonKernel m (y - u) * B1 u)).trans ?_
  have hcont_int : IntegrableOn (fun _ : ℝ => CJ * (1 / 2)) (Ioc (-1 / 2) (1 / 2)) volume :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hf_int : IntegrableOn (fun u => ‖jacksonKernel m (y - u) * B1 u‖)
      (Ioc (-1 / 2) (1 / 2)) volume := by
    refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (CJ * (1 / 2)) ?_
    · exact (((measurable_jacksonKernel m).comp (measurable_const.sub measurable_id)).mul
        measurable_B1).norm.aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCJ _) (abs_B1_le _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCJ 0))
  refine (setIntegral_mono_on hf_int hcont_int measurableSet_Ioc fun u _ => ?_).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCJ _) (abs_B1_le _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCJ 0))
  · rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num),
        show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, one_smul]

private lemma integral_sum4 (m : ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℝ → ℂ)
    (hF : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
      ∀ c ∈ Finset.range m, ∀ d ∈ Finset.range m,
      IntervalIntegrable (F a b c d) volume (-1 / 2) (1 / 2)) :
    ∫ u in (-1 / 2 : ℝ)..(1 / 2),
      (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m, F a b c d u) =
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
          ∫ u in (-1 / 2 : ℝ)..(1 / 2), F a b c d u := by
  have hint_sum : ∀ (s : Finset ℕ) (G : ℕ → ℝ → ℂ),
      (∀ i ∈ s, IntervalIntegrable (G i) volume (-1 / 2) (1 / 2)) →
      IntervalIntegrable (fun u => ∑ i ∈ s, G i u) volume (-1 / 2) (1 / 2) := by
    intro s G hG
    classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
    | @insert x s hxs ih =>
        have hx : IntervalIntegrable (G x) volume (-1 / 2) (1 / 2) :=
          hG x (Finset.mem_insert_self x s)
        have hs : IntervalIntegrable (fun u => ∑ i ∈ s, G i u) volume (-1 / 2) (1 / 2) :=
          ih fun i hi => hG i (Finset.mem_insert_of_mem hi)
        have hsum_eq : (fun u => ∑ i ∈ insert x s, G i u) = fun u => G x u + ∑ i ∈ s, G i u := by
          ext u; exact Finset.sum_insert hxs
        rw [hsum_eq]
        exact hx.add hs
  have hintA : ∀ a ∈ Finset.range m, IntervalIntegrable
      (fun u => ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m, F a b c d u)
      volume (-1 / 2) (1 / 2) := fun a ha =>
    hint_sum _ _ fun b hb => hint_sum _ _ fun c hc => hint_sum _ _ fun d hd =>
      hF a ha b hb c hc d hd
  rw [intervalIntegral.integral_finsetSum hintA]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hintB : ∀ b ∈ Finset.range m, IntervalIntegrable
      (fun u => ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m, F a b c d u)
      volume (-1 / 2) (1 / 2) := fun b hb =>
    hint_sum _ _ fun c hc => hint_sum _ _ fun d hd => hF a ha b hb c hc d hd
  rw [intervalIntegral.integral_finsetSum hintB]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hintC : ∀ c ∈ Finset.range m, IntervalIntegrable
      (fun u => ∑ d ∈ Finset.range m, F a b c d u)
      volume (-1 / 2) (1 / 2) := fun c hc =>
    hint_sum _ _ fun d hd => hF a ha b hb c hc d hd
  rw [intervalIntegral.integral_finsetSum hintC]
  refine Finset.sum_congr rfl fun c hc => ?_
  exact intervalIntegral.integral_finsetSum fun d hd => hF a ha b hb c hc d hd

private lemma ortho_jacksonConvB1 {f : ℝ → ℂ} (hfper : Function.Periodic f 1)
    (hf : ContDiff ℝ 1 f) {n m : ℕ} (hm : 2 ≤ m) (hmn : 2 * m ≤ n)
    (hf0 : ∀ j : ℤ, j.natAbs < n →
      ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * j * x) = 0)
    (x : ℝ) :
    ∫ y in (-1 / 2 : ℝ)..(1 / 2), deriv f (x - y) * (jacksonConvB1 m y : ℂ) = 0 := by
  have hden_pos : 0 < jacksonDenom m := lt_of_lt_of_le (by positivity) (jacksonDenom_ge hm)
  have hm_pos : (0 : ℝ) < m := by positivity
  let coef : ℂ := ((m : ℂ) ^ 2 * (jacksonDenom m : ℂ))⁻¹
  have hfejer_sq : ∀ z : ℝ, ((fejerKernel m z : ℂ) ^ 2) =
      ((m : ℂ) ^ 2)⁻¹ *
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (z : ℂ)) := by
    intro z
    let S : ℂ := ∑ k ∈ Finset.range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (z : ℂ))
    have hS : (‖S‖ : ℂ) ^ 2 =
        ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b : ℤ) * (z : ℂ)) := by
      have hmul := Complex.mul_conj S
      rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at hmul
      rw [← hmul]
      dsimp [S]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hconj : (starRingEnd ℂ) (Complex.exp (2 * Real.pi * Complex.I * (b : ℂ) * (z : ℂ))) =
          Complex.exp (-2 * Real.pi * Complex.I * (b : ℂ) * (z : ℂ)) := by
        have h1 : 2 * Real.pi * Complex.I * (b : ℂ) * (z : ℂ) =
            (((2 * Real.pi * (b : ℝ) * z : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        have h2 : -2 * Real.pi * Complex.I * (b : ℂ) * (z : ℂ) =
            (((-(2 * Real.pi * (b : ℝ) * z) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [h1, h2, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp
      rw [hconj, ← Complex.exp_add]
      congr 1
      push_cast; ring
    have hfejer_c : (fejerKernel m z : ℂ) = ((m : ℂ))⁻¹ * (‖S‖ : ℂ) ^ 2 := by
      simp only [fejerKernel, S, one_div]
      push_cast; ring
    rw [hfejer_c, mul_pow, ← inv_pow, hS]
    nth_rw 2 [pow_two]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hjack_c : ∀ z : ℝ, (jacksonKernel m z : ℂ) =
      coef * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
          Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (z : ℂ)) := by
    intro z
    simp only [jacksonKernel, coef]
    rw [Complex.ofReal_div, Complex.ofReal_pow, div_eq_mul_inv, hfejer_sq z, mul_inv]
    ring
  have hT_c : ∀ y : ℝ, (jacksonConvB1 m y : ℂ) =
      coef * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
          (∫ u in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (u : ℂ)) *
              (B1 u : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (y : ℂ)) := by
    intro y
    rw [jacksonConvB1, ← intervalIntegral.integral_ofReal]
    have hfun : (fun u : ℝ => ((jacksonKernel m (y - u) * B1 u : ℝ) : ℂ)) =
        fun u : ℝ => coef * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
          ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
            (Complex.exp (-2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (u : ℂ)) *
              (B1 u : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (y : ℂ)) := by
      ext u
      rw [Complex.ofReal_mul, hjack_c (y - u), mul_assoc]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      have harg : 2 * Real.pi * Complex.I * (((a : ℤ) - b + c - d : ℤ) : ℂ) * ((y - u : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (((a : ℤ) - b + c - d : ℤ) : ℂ) * (u : ℂ) +
          2 * Real.pi * Complex.I * (((a : ℤ) - b + c - d : ℤ) : ℂ) * (y : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add]
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
    congr 1
    have hint_term : ∀ (j : ℤ), IntervalIntegrable
        (fun u : ℝ => (Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (u : ℂ)) * (B1 u : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ))) volume (-1 / 2) (1 / 2) := by
      intro j
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
      refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (1 / 2) ?_
      · refine ((((continuous_const.mul Complex.continuous_ofReal).cexp.measurable).mul
          (Complex.continuous_ofReal.measurable.comp measurable_B1)).mul_const _).aestronglyMeasurable
      · filter_upwards with u
        have h1 : -2 * Real.pi * Complex.I * (j : ℂ) * (u : ℂ) =
            (((-2 * Real.pi * (j : ℝ) * u : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        have h2 : 2 * Real.pi * Complex.I * (j : ℂ) * (y : ℂ) =
            (((2 * Real.pi * (j : ℝ) * y : ℝ) : ℂ)) * Complex.I := by push_cast; ring
        rw [norm_mul, norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_one]
        exact abs_B1_le u
    rw [integral_sum4 m _ fun a _ b _ c _ d _ => hint_term ((a : ℤ) - b + c - d)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    exact intervalIntegral.integral_mul_const _ _
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hintegrand_eq : (fun y : ℝ => deriv f (x - y) * (jacksonConvB1 m y : ℂ)) =
      fun y : ℝ => coef * ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
          (∫ u in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (u : ℂ)) *
              (B1 u : ℂ)) *
            (deriv f (x - y) *
              Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (y : ℂ))) := by
    ext y
    rw [hT_c y, mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hintegrand_eq, intervalIntegral.integral_const_mul]
  rw [integral_sum4 m]
  · have hzero : ∀ a ∈ Finset.range m, ∀ b ∈ Finset.range m,
        ∀ c ∈ Finset.range m, ∀ d ∈ Finset.range m,
        ∫ y in (-1 / 2 : ℝ)..(1 / 2),
          (∫ u in (-1 / 2 : ℝ)..(1 / 2),
            Complex.exp (-2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (u : ℂ)) *
              (B1 u : ℂ)) *
            (deriv f (x - y) *
              Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (y : ℂ))) = 0 := by
      intro a ha b hb c hc d hd
      rw [intervalIntegral.integral_const_mul]
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      have hc' := Finset.mem_range.mp hc
      have hd' := Finset.mem_range.mp hd
      have hnat : ((a : ℤ) - b + c - d).natAbs < n := by omega
      rw [ortho_deriv_exp hfper hf (hf0 _ hnat) x, mul_zero]
    have hsum0 : ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
        ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
          ∫ y in (-1 / 2 : ℝ)..(1 / 2),
            (∫ u in (-1 / 2 : ℝ)..(1 / 2),
              Complex.exp (-2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (u : ℂ)) *
                (B1 u : ℂ)) *
              (deriv f (x - y) *
                Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) - b + c - d : ℤ) * (y : ℂ))) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
        Finset.sum_eq_zero fun c hc => Finset.sum_eq_zero fun d hd => hzero a ha b hb c hc d hd
    rw [hsum0, mul_zero]
  · intro a _ b _ c _ d _
    refine (continuous_const.mul ((hcont_d.comp (continuous_const.sub continuous_id)).mul
      (continuous_const.mul Complex.continuous_ofReal).cexp)).intervalIntegrable _ _

private lemma jacksonConvB1_eq_shift (m : ℕ) (y : ℝ) :
    jacksonConvB1 m y = ∫ w in (-1 / 2 : ℝ)..(1 / 2), jacksonKernel m w * B1 (y - w) := by
  rw [jacksonConvB1]
  let F : ℝ → ℝ := fun w => jacksonKernel m w * B1 (y - w)
  have hF_eq : (fun u => jacksonKernel m (y - u) * B1 u) = fun u => F (y - u) := by
    ext u; simp [F]
  rw [hF_eq, intervalIntegral.integral_comp_sub_left F y]
  have hper : Function.Periodic F 1 := fun w => by
    dsimp [F]
    have hB : B1 (y - (w + 1)) = B1 (y - w) := by
      have h1 : y - (w + 1) + 1 = y - w := by ring
      simpa [h1] using (periodic_B1 (y - (w + 1))).symm
    rw [periodic_jacksonKernel m w, hB]
  have hsub : y - (-1 / 2 : ℝ) = (y - 1 / 2) + 1 := by ring
  rw [hsub, hper.intervalIntegral_add_eq (y - 1 / 2) (-1 / 2)]
  have hadd : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
  rw [hadd]

private lemma abs_B1_sub_le {y w : ℝ} (hy : y ∈ Ioo (-1 / 2 : ℝ) (1 / 2))
    (hw : w ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    |B1 y - B1 (y - w)| ≤ |w| + if |y| ≤ |w| then (1 : ℝ) else 0 := by
  have hB1_nonneg : ∀ t : ℝ, 0 ≤ t → t < 1 → B1 t = 1 / 2 - t := fun t ht0 ht1 => by
    rw [B1, Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
  have hB1_neg : ∀ t : ℝ, -1 ≤ t → t < 0 → B1 t = -1 / 2 - t := fun t ht0 ht1 => by
    have hfl : ⌊t⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
    rw [B1, Int.fract, hfl]
    push_cast; ring
  have htri : |B1 y - B1 (y - w)| ≤ 1 := by
    calc |B1 y - B1 (y - w)| ≤ |B1 y| + |B1 (y - w)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_B1_le y) (abs_B1_le (y - w))
      _ = 1 := by norm_num
  have hite_nonneg : (0 : ℝ) ≤ if |y| ≤ |w| then 1 else 0 := by split_ifs <;> norm_num
  by_cases hy0 : 0 ≤ y
  · by_cases hyw0 : 0 ≤ y - w
    · rw [hB1_nonneg y hy0 (by linarith [hy.2]),
          hB1_nonneg (y - w) hyw0 (by linarith [hy.2, hw.1])]
      have heq : 1 / 2 - y - (1 / 2 - (y - w)) = -w := by ring
      rw [heq, abs_neg]
      linarith
    · have hle : |y| ≤ |w| := by
        rw [abs_of_nonneg hy0, abs_of_pos (by linarith)]
        linarith
      rw [if_pos hle]
      linarith [abs_nonneg w]
  · by_cases hyw0 : 0 ≤ y - w
    · have hle : |y| ≤ |w| := by
        rw [abs_of_neg (lt_of_not_ge hy0), abs_of_neg (by linarith)]
        linarith
      rw [if_pos hle]
      linarith [abs_nonneg w]
    · rw [hB1_neg y (by linarith [hy.1]) (lt_of_not_ge hy0),
          hB1_neg (y - w) (by linarith [hy.1, hw.2]) (lt_of_not_ge hyw0)]
      have heq : -1 / 2 - y - (-1 / 2 - (y - w)) = -w := by ring
      rw [heq, abs_neg]
      linarith

private lemma jackson_conv_B1_l1_le {m : ℕ} (hm : 2 ≤ m) :
    ∫ y in (-1 / 2 : ℝ)..(1 / 2), |B1 y - jacksonConvB1 m y| ≤ 15 / (m : ℝ) := by
  let ν := volume.restrict (Ioo (-1 / 2 : ℝ) (1 / 2))
  let H : ℝ → ℝ → ℝ := fun y w => jacksonKernel m w * (|w| + if |y| ≤ |w| then (1 : ℝ) else 0)
  obtain ⟨CJ, hCJ⟩ := jacksonKernel_bound m
  have hH_meas : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ |p.2|} :=
      (isClosed_le continuous_fst.abs continuous_snd.abs).measurableSet
    refine ((measurable_jacksonKernel m).comp measurable_snd).mul ?_
    exact measurable_snd.abs.add (Measurable.ite hset measurable_const measurable_const)
  have hH_nonneg : ∀ y w, 0 ≤ H y w := fun y w => by
    refine mul_nonneg (jacksonKernel_nonneg m w) ?_
    have h0 : (0 : ℝ) ≤ if |y| ≤ |w| then 1 else 0 := by split_ifs <;> norm_num
    linarith [abs_nonneg w]
  have hH_bd : ∀ y w, H y w ≤ CJ * (|w| + 1) := fun y w => by
    refine mul_le_mul ?_ ?_ (by linarith [hH_nonneg y w, show (0 : ℝ) ≤ if |y| ≤ |w| then 1 else 0 by split_ifs <;> norm_num, abs_nonneg w]) (le_trans (abs_nonneg _) (hCJ 0))
    · exact le_trans (le_abs_self _) (hCJ w)
    · split_ifs <;> linarith
  have hpt : ∀ y ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      |B1 y - jacksonConvB1 m y| ≤ ∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), H y w := by
    intro y hy
    have hdiff : B1 y - jacksonConvB1 m y =
        ∫ w in (-1 / 2 : ℝ)..(1 / 2), jacksonKernel m w * (B1 y - B1 (y - w)) := by
      have hint1 : IntervalIntegrable (fun w => jacksonKernel m w * B1 y) volume (-1 / 2) (1 / 2) :=
        ((((continuous_fejerKernel m).pow 2).div_const _).mul continuous_const).intervalIntegrable
          (-1 / 2) (1 / 2)
      have hint2 : IntervalIntegrable (fun w => jacksonKernel m w * B1 (y - w)) volume (-1 / 2) (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (CJ * (1 / 2)) ?_
        · exact ((measurable_jacksonKernel m).mul
            (measurable_B1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        · filter_upwards with w
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hCJ w) (abs_B1_le _) (abs_nonneg _) (le_trans (abs_nonneg _) (hCJ 0))
      have h1 : B1 y = ∫ w in (-1 / 2 : ℝ)..(1 / 2), jacksonKernel m w * B1 y := by
        rw [intervalIntegral.integral_mul_const, jacksonKernel_integral_one hm, one_mul]
      conv_lhs => rw [h1, jacksonConvB1_eq_shift m y, ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun w _ => ?_
      ring
    rw [hdiff, intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change ‖∫ w, jacksonKernel m w * (B1 y - B1 (y - w)) ∂ν‖ ≤ ∫ w, H y w ∂ν
    refine (norm_integral_le_integral_norm _).trans ?_
    have hint_lhs : Integrable (fun w => ‖jacksonKernel m w * (B1 y - B1 (y - w))‖) ν := by
      refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
        CJ ?_).integrable
      · exact ((measurable_jacksonKernel m).mul
          (measurable_const.sub (measurable_B1.comp (measurable_const.sub measurable_id)))).norm.aestronglyMeasurable
      · filter_upwards with w
        rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul]
        calc |jacksonKernel m w| * |B1 y - B1 (y - w)| ≤ CJ * 1 := by
              refine mul_le_mul (hCJ w) ?_ (abs_nonneg _) (le_trans (abs_nonneg _) (hCJ 0))
              calc |B1 y - B1 (y - w)| ≤ |B1 y| + |B1 (y - w)| := abs_sub _ _
                _ ≤ 1 / 2 + 1 / 2 := add_le_add (abs_B1_le _) (abs_B1_le _)
                _ = 1 := by norm_num
          _ = CJ := mul_one CJ
    have hint_rhs : Integrable (fun w => H y w) ν := by
      refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
        (CJ * (1 / 2 + 1)) ?_).integrable
      · exact (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_
        rw [Real.norm_of_nonneg (hH_nonneg y w)]
        refine (hH_bd y w).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (abs_nonneg _) (hCJ 0)))
        have hwabs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩
        linarith
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun w hw => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jacksonKernel_nonneg m w)]
    exact mul_le_mul_of_nonneg_left (abs_B1_sub_le hy hw) (jacksonKernel_nonneg m w)
  have hLHS_int : Integrable (fun y => |B1 y - jacksonConvB1 m y|) ν := by
    obtain ⟨CT, hCT⟩ := jacksonConvB1_bound m
    refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
      (1 / 2 + CT) ?_).integrable
    · exact (measurable_B1.sub (measurable_jacksonConvB1 m)).abs.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (add_le_add (abs_B1_le y) (hCT y))
  have hRHS_int : Integrable (fun y => ∫ w, H y w ∂ν) ν := by
    refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
      (CJ * (1 / 2 + 1)) ?_).integrable
    · exact hH_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards with y
      have hnonneg : 0 ≤ ∫ w, H y w ∂ν := integral_nonneg fun w => hH_nonneg y w
      rw [Real.norm_of_nonneg hnonneg]
      have hconst : Integrable (fun _ : ℝ => CJ * (1 / 2 + 1)) ν :=
        integrable_const _
      have hint_y : Integrable (fun w => H y w) ν := by
        refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
          (CJ * (1 / 2 + 1)) ?_).integrable
        · exact (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_
          rw [Real.norm_of_nonneg (hH_nonneg y w)]
          refine (hH_bd y w).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (abs_nonneg _) (hCJ 0)))
          linarith [abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩]
      calc ∫ w, H y w ∂ν ≤ ∫ _w, CJ * (1 / 2 + 1) ∂ν := by
            refine setIntegral_mono_on hint_y hconst measurableSet_Ioo fun w hw => ?_
            refine (hH_bd y w).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (abs_nonneg _) (hCJ 0)))
            linarith [abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩]
        _ = CJ * (1 / 2 + 1) := by
            rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
                ENNReal.toReal_ofReal (by norm_num),
                show (1 / 2 : ℝ) - (-1 / 2) = 1 by norm_num, one_smul]
  have hstep1 : ∫ y in (-1 / 2 : ℝ)..(1 / 2), |B1 y - jacksonConvB1 m y| ≤
      ∫ y, (∫ w, H y w ∂ν) ∂ν := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_mono_on hLHS_int hRHS_int measurableSet_Ioo hpt
  have hofReal : ENNReal.ofReal (∫ y, (∫ w, H y w ∂ν) ∂ν) ≤ ENNReal.ofReal (15 / (m : ℝ)) := by
    have heq1 : ENNReal.ofReal (∫ y, (∫ w, H y w ∂ν) ∂ν) =
        ∫⁻ y, (∫⁻ w, ENNReal.ofReal (H y w) ∂ν) ∂ν := by
      rw [ofReal_integral_eq_lintegral_ofReal hRHS_int
          (ae_of_all _ fun y => integral_nonneg fun w => hH_nonneg y w)]
      refine lintegral_congr fun y => ?_
      have hint_y : Integrable (fun w => H y w) ν := by
        refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
          (CJ * (1 / 2 + 1)) ?_).integrable
        · exact (hH_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_
          rw [Real.norm_of_nonneg (hH_nonneg y w)]
          refine (hH_bd y w).trans (mul_le_mul_of_nonneg_left ?_ (le_trans (abs_nonneg _) (hCJ 0)))
          linarith [abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩]
      exact ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun w => hH_nonneg y w)
    have hswap : ∫⁻ y, (∫⁻ w, ENNReal.ofReal (H y w) ∂ν) ∂ν =
        ∫⁻ w, (∫⁻ y, ENNReal.ofReal (H y w) ∂ν) ∂ν :=
      lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp hH_meas).aemeasurable
    have hinner : ∀ w : ℝ,
        ∫⁻ y, ENNReal.ofReal (H y w) ∂ν ≤ ENNReal.ofReal (3 * (|w| * jacksonKernel m w)) := by
      intro w
      have hint_w : Integrable (fun y => H y w) ν := by
        refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
          (CJ * (|w| + 1)) ?_).integrable
        · exact (hH_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_of_nonneg (hH_nonneg y w)]
          exact hH_bd y w
      rw [← ofReal_integral_eq_lintegral_ofReal hint_w (ae_of_all _ fun y => hH_nonneg y w)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hind : (fun y => H y w) =
          fun y => jacksonKernel m w * |w| +
            jacksonKernel m w * (Icc (-|w|) |w|).indicator (fun _ => (1 : ℝ)) y := by
        ext y
        dsimp [H]
        have hif : (if |y| ≤ |w| then (1 : ℝ) else 0) =
            (Icc (-|w|) |w|).indicator (fun _ => (1 : ℝ)) y := by
          rw [Set.indicator_apply]
          simp only [mem_Icc, abs_le]
        rw [hif, mul_add]
      have hint_a : Integrable (fun _ : ℝ => jacksonKernel m w * |w|) ν := integrable_const _
      have hint_b : Integrable (fun y => jacksonKernel m w *
          (Icc (-|w|) |w|).indicator (fun _ => (1 : ℝ)) y) ν :=
        ((integrable_const (1 : ℝ) : Integrable _ ν).indicator measurableSet_Icc).const_mul _
      rw [hind, integral_add hint_a hint_b, integral_const, integral_const_mul,
          setIntegral_indicator measurableSet_Icc]
      have hvol1 : ν.real univ = 1 := by
        simp [ν, Measure.real_def, Real.volume_Ioo]
        norm_num
      have hvol2 : volume.real (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ Icc (-|w|) |w|) ≤ 2 * |w| := by
        rw [Measure.real_def]
        calc (volume (Ioo (-1 / 2 : ℝ) (1 / 2) ∩ Icc (-|w|) |w|)).toReal
            ≤ (volume (Icc (-|w|) |w|)).toReal :=
              ENNReal.toReal_mono measure_Icc_lt_top.ne (measure_mono inter_subset_right)
          _ = 2 * |w| := by
              rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [abs_nonneg w])]
              ring
      rw [hvol1, one_smul, setIntegral_const, smul_eq_mul, mul_one]
      nlinarith [jacksonKernel_nonneg m w]
    have houter : ∫⁻ w, ENNReal.ofReal (3 * (|w| * jacksonKernel m w)) ∂ν ≤
        ENNReal.ofReal (15 / (m : ℝ)) := by
      have hint_wabs : Integrable (fun w => 3 * (|w| * jacksonKernel m w)) ν := by
        refine (IntegrableOn.of_bound (s := Ioo (-1 / 2) (1 / 2)) measure_Ioo_lt_top ?_
          (3 * ((1 / 2) * CJ)) ?_).integrable
        · exact (measurable_const.mul (measurable_id.abs.mul (measurable_jacksonKernel m))).aestronglyMeasurable
        · refine ae_restrict_of_forall_mem measurableSet_Ioo fun w hw => ?_
          have hwabs : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hw.1], hw.2.le⟩
          have hnn : 0 ≤ 3 * (|w| * jacksonKernel m w) :=
            mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (jacksonKernel_nonneg m w))
          rw [Real.norm_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hwabs (le_trans (le_abs_self _) (hCJ w)) (jacksonKernel_nonneg m w) (by norm_num))
            (by norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_wabs (ae_of_all _ fun w =>
          mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (jacksonKernel_nonneg m w)))]
      refine ENNReal.ofReal_le_ofReal ?_
      change ∫ w in Ioo (-1 / 2 : ℝ) (1 / 2), 3 * (|w| * jacksonKernel m w) ≤ 15 / (m : ℝ)
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
          intervalIntegral.integral_const_mul]
      calc 3 * ∫ w in (-1 / 2 : ℝ)..(1 / 2), |w| * jacksonKernel m w
          ≤ 3 * (5 / (m : ℝ)) := mul_le_mul_of_nonneg_left (jackson_moment_le hm) (by norm_num)
        _ = 15 / (m : ℝ) := by ring
    calc ENNReal.ofReal (∫ y, (∫ w, H y w ∂ν) ∂ν)
        = ∫⁻ y, (∫⁻ w, ENNReal.ofReal (H y w) ∂ν) ∂ν := heq1
      _ = ∫⁻ w, (∫⁻ y, ENNReal.ofReal (H y w) ∂ν) ∂ν := hswap
      _ ≤ ∫⁻ w, ENNReal.ofReal (3 * (|w| * jacksonKernel m w)) ∂ν := lintegral_mono hinner
      _ ≤ ENNReal.ofReal (15 / (m : ℝ)) := houter
  have hstep2 : ∫ y, (∫ w, H y w ∂ν) ∂ν ≤ 15 / (m : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal
  exact hstep1.trans hstep2

private lemma main_aux :
    ∀ (n : ℕ), 1 ≤ n → ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ (f : ℝ → ℂ),
      Function.Periodic f 1 → ContDiff ℝ 1 f →
      (∀ j : ℤ, j.natAbs < n →
        ∫ x in (0 : ℝ)..1, f x * Complex.exp (-2 * Real.pi * Complex.I * j * x) = 0) →
      ENNReal.ofReal ((1 / 40 : ℝ) * n) * eLpNorm f p (volume.restrict (Ioo 0 1)) ≤
        eLpNorm (deriv f) p (volume.restrict (Ioo 0 1)) := by
  intro n hn p hp f hfper hf hf0
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv le_rfl
  let K : ℝ → ℝ := if n ≤ 3 then B1 else fun y => B1 y - jacksonConvB1 (n / 2) y
  have hKmeas : Measurable K := by
    dsimp [K]
    split_ifs
    · exact measurable_B1
    · exact measurable_B1.sub (measurable_jacksonConvB1 (n / 2))
  have hKbd : ∃ C, ∀ y, |K y| ≤ C := by
    dsimp [K]
    split_ifs
    · exact ⟨1 / 2, abs_B1_le⟩
    · obtain ⟨CT, hCT⟩ := jacksonConvB1_bound (n / 2)
      refine ⟨1 / 2 + CT, fun y => (abs_sub _ _).trans (add_le_add (abs_B1_le y) (hCT y))⟩
  have hf_eq : ∀ x, f x = ∫ y in (-1 / 2 : ℝ)..(1 / 2), deriv f (x - y) * (K y : ℂ) := by
    intro x
    dsimp [K]
    split_ifs with hn3
    · exact ibp_bernoulli hfper hf (by simpa using hf0 0 (by omega)) x
    · have hm : 2 ≤ n / 2 := by omega
      have hmn : 2 * (n / 2) ≤ n := by omega
      obtain ⟨Cd, hCd⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).bddAbove_image
        hcont_d.norm.continuousOn
      have hCd_all : ∀ z : ℝ, ‖deriv f z‖ ≤ Cd := fun z => by
        have hper := (periodic_deriv hfper).int_mul ⌊z⌋
        rw [mul_one] at hper
        have heq : deriv f z = deriv f (Int.fract z) := by
          conv_lhs => rw [← Int.fract_add_floor z]
          exact hper (Int.fract z)
        rw [heq]
        exact hCd ⟨Int.fract z, ⟨Int.fract_nonneg z, (Int.fract_lt_one z).le⟩, rfl⟩
      have hint1 : IntervalIntegrable (fun y => deriv f (x - y) * (B1 y : ℂ))
          volume (-1 / 2) (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (Cd * (1 / 2)) ?_
        · exact ((hcont_d.comp (continuous_const.sub continuous_id)).measurable.mul
            (Complex.continuous_ofReal.measurable.comp measurable_B1)).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hCd_all _) (abs_B1_le y) (abs_nonneg _) (le_trans (norm_nonneg _) (hCd_all 0))
      have hint2 : IntervalIntegrable (fun y => deriv f (x - y) * (jacksonConvB1 (n / 2) y : ℂ))
          volume (-1 / 2) (1 / 2) := by
        obtain ⟨CT, hCT⟩ := jacksonConvB1_bound (n / 2)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ (Cd * CT) ?_
        · exact ((hcont_d.comp (continuous_const.sub continuous_id)).measurable.mul
            (Complex.continuous_ofReal.measurable.comp (measurable_jacksonConvB1 (n / 2)))).aestronglyMeasurable
        · filter_upwards with y
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul (hCd_all _) (hCT y) (abs_nonneg _) (le_trans (norm_nonneg _) (hCd_all 0))
      have hsub : (fun y => deriv f (x - y) * ((B1 y - jacksonConvB1 (n / 2) y : ℝ) : ℂ)) =
          fun y => deriv f (x - y) * (B1 y : ℂ) -
            deriv f (x - y) * (jacksonConvB1 (n / 2) y : ℂ) := by
        ext y; push_cast; ring
      rw [hsub, intervalIntegral.integral_sub hint1 hint2,
          ortho_jacksonConvB1 hfper hf hm hmn hf0 x, sub_zero]
      exact ibp_bernoulli hfper hf (by simpa using hf0 0 (by omega)) x
  have hKL1 : ∫ y in (-1 / 2 : ℝ)..(1 / 2), |K y| ≤ 40 / (n : ℝ) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    dsimp [K]
    split_ifs with hn3
    · have hintB : IntervalIntegrable (fun y => |B1 y|) volume (-1 / 2) (1 / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)]
        refine IntegrableOn.of_bound measure_Ioc_lt_top measurable_B1.abs.aestronglyMeasurable
          (1 / 2) (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_B1_le y)
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
        hintB intervalIntegrable_const fun y _ => abs_B1_le y
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have h40 : (1 / 2 : ℝ) ≤ 40 / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have : (n : ℝ) ≤ 3 := by exact_mod_cast hn3
        linarith
      linarith
    · have hm : 2 ≤ n / 2 := by omega
      have hdiv : 15 / ((n / 2 : ℕ) : ℝ) ≤ 40 / (n : ℝ) := by
        have hm_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by positivity
        rw [div_le_div_iff₀ hm_pos hn_pos]
        have hnat : 3 * n ≤ 8 * (n / 2) := by omega
        have hreal : (3 : ℝ) * n ≤ 8 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      exact (jackson_conv_B1_l1_le hm).trans hdiv
  have hconv := eLpNorm_conv_le p hp (periodic_deriv hfper) hcont_d hKmeas hKbd hf_eq
  have hle : eLpNorm f p (volume.restrict (Ioo 0 1)) ≤
      ENNReal.ofReal (40 / (n : ℝ)) * eLpNorm (deriv f) p (volume.restrict (Ioo 0 1)) :=
    hconv.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKL1) bot_le)
  have hmul := mul_le_mul_of_nonneg_left hle (bot_le : 0 ≤ ENNReal.ofReal ((1 / 40 : ℝ) * n))
  have hcancel : ENNReal.ofReal ((1 / 40 : ℝ) * n) * ENNReal.ofReal (40 / (n : ℝ)) = 1 := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    rw [← ENNReal.ofReal_mul (by positivity)]
    have heq : ((1 / 40 : ℝ) * n) * (40 / (n : ℝ)) = 1 := by field_simp
    rw [heq, ENNReal.ofReal_one]
  calc ENNReal.ofReal ((1 / 40 : ℝ) * n) * eLpNorm f p (volume.restrict (Ioo 0 1))
      ≤ ENNReal.ofReal ((1 / 40 : ℝ) * n) *
          (ENNReal.ofReal (40 / (n : ℝ)) * eLpNorm (deriv f) p (volume.restrict (Ioo 0 1))) := hmul
    _ = (ENNReal.ofReal ((1 / 40 : ℝ) * n) * ENNReal.ofReal (40 / (n : ℝ))) *
          eLpNorm (deriv f) p (volume.restrict (Ioo 0 1)) := by ring
    _ = eLpNorm (deriv f) p (volume.restrict (Ioo 0 1)) := by rw [hcancel, one_mul]

end OMA.P_mo_389201

theorem OMA.solution : type_of% @OMA.S_mo_389201.main :=
  ⟨1 / 40, by norm_num, OMA.P_mo_389201.main_aux⟩
