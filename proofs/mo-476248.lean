import OMAStatements.S_mo_476248
import Mathlib

namespace OMA.P_mo_476248

open MeasureTheory

/-- frequency ratio 2 ^ 30; frequencies are B ^ k, amplitudes (B ^ k) ^ (-9/10) = (2 ^ (-27)) ^ k -/
def B : ℝ := 2 ^ 30

/-- amplitude ratio B ^ (-9/10) -/
noncomputable def A : ℝ := 1 / 2 ^ 27

/-- the counterexample: a Weierstrass function that is exactly 9/10-Hoelder -/
noncomputable def f (t : ℝ) : ℝ := ∑' k : ℕ, A ^ k * Real.cos (B ^ k * t)

/-- its Riemann-Liouville integral of order 1/10 (without the gamma factor) -/
noncomputable def F (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, f t / (y - t) ^ (9 / 10 : ℝ)

/-- truncated cosine integral with the singular weight -/
noncomputable def Cc (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.cos s / s ^ (9 / 10 : ℝ)

/-- truncated sine integral with the singular weight -/
noncomputable def Ss (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, Real.sin s / s ^ (9 / 10 : ℝ)

/-- transform of one cosine of frequency 1 -/
noncomputable def G (x : ℝ) : ℝ := Real.cos x * Cc x + Real.sin x * Ss x

/- Outline.
  1. holder: f is 9/10-Hoelder (self-similarity f t = cos t + A * f (B * t), induction on the scale).
  2. F_hasSum: for y > 0, F y = tsum of (1 / B) ^ k * G (B ^ k * y).
  3. Cc_bound, Ss_bound: absolute value at most 13; Cc_lower: 2 <= Cc x for x >= 1.
  4. G has derivative Gd, which is Lipschitz away from 0 (G_taylor).
  5. quot_est: the difference quotient of F at y >= 1 with step c / B ^ n equals, up to a tiny error,
     a sum not depending on c plus (G (B ^ n * y + c) - G (B ^ n * y)) / c.
  6. not_diff: steps 2 pi, pi, pi / 2 force G and its quarter-period shift to be small at B ^ n * y,
     against Cc ^ 2 + Ss ^ 2 >= 4. -/

lemma div_eq (g : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    g / s ^ (9 / 10 : ℝ) = g * s ^ (-(9 / 10) : ℝ) := by
  rw [Real.rpow_neg hs, div_eq_mul_inv]

lemma ii_w (a b : ℝ) : IntervalIntegrable (fun s : ℝ => s ^ (-(9 / 10) : ℝ)) volume a b :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)

lemma ii_g (g : ℝ → ℝ) (hg : Continuous g) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun s : ℝ => g s / s ^ (9 / 10 : ℝ)) volume a b := by
  have h : IntervalIntegrable (fun s : ℝ => g s * s ^ (-(9 / 10) : ℝ)) volume a b :=
    (ii_w a b).continuousOn_mul hg.continuousOn
  refine h.congr_ae ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs => ?_
  have h0 : 0 ≤ s := (le_min ha hb).trans hs.1.le
  exact (div_eq _ h0).symm

lemma int_bound (g : ℝ → ℝ) (h1 : ∀ s, |g s| ≤ 1) (a b : ℝ) (ha : 0 ≤ a)
    (hab : a ≤ b) :
    |∫ s in a..b, g s / s ^ (9 / 10 : ℝ)| ≤ 10 * (b ^ (1 / 10 : ℝ) - a ^ (1 / 10 : ℝ)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s : ℝ => g s / s ^ (9 / 10 : ℝ)) (g := fun s : ℝ => s ^ (-(9 / 10) : ℝ)) hab
    (Filter.Eventually.of_forall fun t ht => by
      have h0 : 0 ≤ t := ha.trans ht.1.le
      rw [div_eq _ h0, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact mul_le_of_le_one_left (Real.rpow_nonneg h0 _) (h1 t)) (ii_w a b)
  rw [integral_rpow (Or.inl (by norm_num))] at h
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

lemma incr_bound (g : ℝ → ℝ) (h1 : ∀ s, |g s| ≤ 1) (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) :
    |∫ s in x..(x + c), g s / s ^ (9 / 10 : ℝ)| ≤ c * x ^ (-(9 / 10) : ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + c)
    (C := x ^ (-(9 / 10) : ℝ)) (f := fun s : ℝ => g s / s ^ (9 / 10 : ℝ))
    (fun t ht => by
      rw [Set.uIoc_of_le (by linarith)] at ht
      have h0 : 0 < t := hx.trans ht.1
      rw [div_eq _ h0.le, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
      refine (mul_le_of_le_one_left (Real.rpow_nonneg h0.le _) (h1 t)).trans ?_
      exact Real.rpow_le_rpow_of_nonpos hx ht.1.le (by norm_num))
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, abs_of_nonneg hc, mul_comm]

lemma tail_bound (g P : ℝ → ℝ) (hP : ∀ s, HasDerivAt P (g s) s) (hP1 : ∀ s, |P s| ≤ 1)
    (hg : Continuous g) (x : ℝ) (hx : 1 ≤ x) :
    |∫ s in (1 : ℝ)..x, g s / s ^ (9 / 10 : ℝ)| ≤ 3 := by
  have hPc : Continuous P := continuous_iff_continuousAt.2 fun s => (hP s).continuousAt
  have hnot : (0 : ℝ) ∉ Set.uIcc 1 x := by
    rw [Set.uIcc_of_le hx]
    intro h
    linarith [h.1]
  have hpos : ∀ s ∈ Set.uIcc 1 x, 0 < s := by
    intro s hs
    rw [Set.uIcc_of_le hx] at hs
    linarith [hs.1]
  have i1 : IntervalIntegrable (fun s : ℝ => g s * s ^ (-(9 / 10) : ℝ)) volume 1 x :=
    (ii_w 1 x).continuousOn_mul hg.continuousOn
  have i0 : IntervalIntegrable (fun s : ℝ => s ^ (-(9 / 10) - 1 : ℝ)) volume 1 x :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hnot)
  have i2 : IntervalIntegrable (fun s : ℝ => P s * (-(9 / 10) * s ^ (-(9 / 10) - 1 : ℝ)))
      volume 1 x :=
    (i0.const_mul _).continuousOn_mul hPc.continuousOn
  have key : ∫ s in (1 : ℝ)..x, (g s * s ^ (-(9 / 10) : ℝ)
      + P s * (-(9 / 10) * s ^ (-(9 / 10) - 1 : ℝ)))
      = P x * x ^ (-(9 / 10) : ℝ) - P 1 * (1 : ℝ) ^ (-(9 / 10) : ℝ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => P s * s ^ (-(9 / 10) : ℝ))
      (fun s hs => (hP s).mul (Real.hasDerivAt_rpow_const (Or.inl (hpos s hs).ne')))
      (i1.add i2)
  rw [intervalIntegral.integral_add i1 i2] at key
  have e : ∫ s in (1 : ℝ)..x, g s / s ^ (9 / 10 : ℝ)
      = ∫ s in (1 : ℝ)..x, g s * s ^ (-(9 / 10) : ℝ) :=
    intervalIntegral.integral_congr fun s hs => div_eq _ (hpos s hs).le
  have b2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun s : ℝ => P s * (-(9 / 10) * s ^ (-(9 / 10) - 1 : ℝ)))
    (g := fun s : ℝ => (9 / 10) * s ^ (-(9 / 10) - 1 : ℝ)) hx
    (Filter.Eventually.of_forall fun t ht => by
      have h0 : 0 ≤ t := by linarith [ht.1]
      have hr := Real.rpow_nonneg h0 (-(9 / 10) - 1 : ℝ)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr]
      have : |(-(9 / 10) : ℝ)| = 9 / 10 := by norm_num
      rw [this]
      exact mul_le_of_le_one_left (by positivity) (hP1 t)) (i0.const_mul _)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, hnot⟩),
    Real.norm_eq_abs] at b2
  have hxp : 0 ≤ x ^ (-(9 / 10) : ℝ) := Real.rpow_nonneg (by linarith) _
  have hx1 : x ^ (-(9 / 10) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have b3 : |∫ s in (1 : ℝ)..x, P s * (-(9 / 10) * s ^ (-(9 / 10) - 1 : ℝ))| ≤ 1 := by
    refine b2.trans ?_
    norm_num
    linarith
  have b4 : |P x * x ^ (-(9 / 10) : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hxp]
    exact mul_le_one₀ (hP1 x) hxp hx1
  have b5 : |P 1 * (1 : ℝ) ^ (-(9 / 10) : ℝ)| ≤ 1 := by
    rw [Real.one_rpow, mul_one]
    exact hP1 1
  rw [e]
  have b6 := abs_le.1 b3
  have b7 := abs_le.1 b4
  have b8 := abs_le.1 b5
  rw [abs_le]
  constructor <;> linarith

lemma E_bound (g P : ℝ → ℝ) (hP : ∀ s, HasDerivAt P (g s) s) (hP1 : ∀ s, |P s| ≤ 1)
    (hg : Continuous g) (h1 : ∀ s, |g s| ≤ 1) (x : ℝ) (hx : 0 ≤ x) :
    |∫ s in (0 : ℝ)..x, g s / s ^ (9 / 10 : ℝ)| ≤ 13 := by
  rcases le_total x 1 with h | h
  · have b := int_bound g h1 0 x le_rfl hx
    rw [Real.zero_rpow (by norm_num), sub_zero] at b
    have h2 : x ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hx h (by norm_num)
    linarith
  · have e := intervalIntegral.integral_add_adjacent_intervals
      (ii_g g hg 0 1 le_rfl zero_le_one) (ii_g g hg 1 x zero_le_one hx)
    have b1 := int_bound g h1 0 1 le_rfl zero_le_one
    rw [Real.zero_rpow (by norm_num), Real.one_rpow, sub_zero] at b1
    have b2 := tail_bound g P hP hP1 hg x h
    rw [← e]
    have b3 := abs_add_le (∫ s in (0 : ℝ)..1, g s / s ^ (9 / 10 : ℝ))
      (∫ s in (1 : ℝ)..x, g s / s ^ (9 / 10 : ℝ))
    linarith

lemma Cc_bound (x : ℝ) (hx : 0 ≤ x) : |Cc x| ≤ 13 :=
  E_bound Real.cos Real.sin Real.hasDerivAt_sin Real.abs_sin_le_one Real.continuous_cos
    Real.abs_cos_le_one x hx

lemma Ss_bound (x : ℝ) (hx : 0 ≤ x) : |Ss x| ≤ 13 :=
  E_bound Real.sin (fun s => -Real.cos s)
    (fun s => by
      have h := (Real.hasDerivAt_cos s).neg
      rw [neg_neg] at h
      exact h)
    (fun s => by simpa using Real.abs_cos_le_one s) Real.continuous_sin
    Real.abs_sin_le_one x hx

lemma Cc_lower (x : ℝ) (hx : 1 ≤ x) : 2 ≤ Cc x := by
  have e := intervalIntegral.integral_add_adjacent_intervals
    (ii_g Real.cos Real.continuous_cos 0 1 le_rfl zero_le_one)
    (ii_g Real.cos Real.continuous_cos 1 x zero_le_one (by linarith))
  have b2 := abs_le.1 (tail_bound Real.cos Real.sin Real.hasDerivAt_sin Real.abs_sin_le_one
    Real.continuous_cos x hx)
  have i5 : ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * s ^ (-(9 / 10) : ℝ) = 5 := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hc1 : (1 / 2 : ℝ) ≤ Real.cos 1 := by
    have := Real.one_sub_sq_div_two_le_cos (x := 1)
    norm_num at this
    linarith
  have m := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one' ℝ)
    ((ii_w 0 1).const_mul (1 / 2 : ℝ))
    (ii_g Real.cos Real.continuous_cos 0 1 le_rfl zero_le_one)
    (fun s hs => by
      rw [div_eq _ hs.1]
      have hc : Real.cos 1 ≤ Real.cos s :=
        Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (by linarith [Real.pi_gt_three]) hs.2
      exact mul_le_mul_of_nonneg_right (hc1.trans hc) (Real.rpow_nonneg hs.1 _))
  rw [i5] at m
  unfold Cc
  rw [← e]
  linarith [b2.1]

lemma E_deriv (g : ℝ → ℝ) (hg : Continuous g) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, g s / s ^ (9 / 10 : ℝ))
      (g x / x ^ (9 / 10 : ℝ)) x :=
  intervalIntegral.integral_hasDerivAt_right (ii_g g hg 0 x le_rfl hx.le)
    ((hg.measurable.div (measurable_id.pow_const _)).stronglyMeasurable.stronglyMeasurableAtFilter)
    (hg.continuousAt.div (Real.continuousAt_rpow_const x _ (Or.inl hx.ne'))
      (Real.rpow_pos_of_pos hx _).ne')

/-- derivative of G -/
noncomputable def Gd (x : ℝ) : ℝ :=
  x ^ (-(9 / 10) : ℝ) - Real.sin x * Cc x + Real.cos x * Ss x

lemma G_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt G (Gd x) x := by
  have hC : HasDerivAt Cc (Real.cos x / x ^ (9 / 10 : ℝ)) x :=
    E_deriv Real.cos Real.continuous_cos x hx
  have hS : HasDerivAt Ss (Real.sin x / x ^ (9 / 10 : ℝ)) x :=
    E_deriv Real.sin Real.continuous_sin x hx
  have h := ((Real.hasDerivAt_cos x).mul hC).add ((Real.hasDerivAt_sin x).mul hS)
  have hr : x ^ (-(9 / 10) : ℝ) = (x ^ (9 / 10 : ℝ))⁻¹ := Real.rpow_neg hx.le _
  unfold Gd
  rw [hr]
  generalize x ^ (9 / 10 : ℝ) = r at h ⊢
  refine h.congr_deriv ?_
  linear_combination (r⁻¹) * Real.cos_sq_add_sin_sq x

lemma G_bound (x : ℝ) (hx : 0 ≤ x) : |G x| ≤ 26 := by
  have a1 := Cc_bound x hx
  have a2 := Ss_bound x hx
  have b1 : |Real.cos x * Cc x| ≤ 13 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans a1
  have b2 : |Real.sin x * Ss x| ≤ 13 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans a2
  unfold G
  have := abs_add_le (Real.cos x * Cc x) (Real.sin x * Ss x)
  linarith

lemma E_incr (g : ℝ → ℝ) (hg : Continuous g) (h1 : ∀ s, |g s| ≤ 1) (x u : ℝ) (hx : 0 < x)
    (hxu : x ≤ u) :
    |(∫ s in (0 : ℝ)..u, g s / s ^ (9 / 10 : ℝ)) - ∫ s in (0 : ℝ)..x, g s / s ^ (9 / 10 : ℝ)|
      ≤ (u - x) * x ^ (-(9 / 10) : ℝ) := by
  rw [intervalIntegral.integral_interval_sub_left (ii_g g hg 0 u le_rfl (by linarith))
    (ii_g g hg 0 x le_rfl hx.le)]
  have h := incr_bound g h1 x (u - x) hx (by linarith)
  rwa [add_sub_cancel] at h

lemma pow_lip (x u : ℝ) (hx : 0 < x) (hxu : x ≤ u) :
    |u ^ (-(9 / 10) : ℝ) - x ^ (-(9 / 10) : ℝ)| ≤ (u - x) * (x ^ (-(9 / 10) : ℝ) / x) := by
  have hu : 0 < u := by linarith
  have hq : 0 ≤ x ^ (-(9 / 10) : ℝ) := Real.rpow_nonneg hx.le _
  have h1 : u ^ (-(9 / 10) : ℝ) ≤ x ^ (-(9 / 10) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx hxu (by norm_num)
  have e : x * (u / x) = u := by field_simp
  have h3 : (u / x) ^ (-1 : ℝ) ≤ (u / x) ^ (-(9 / 10) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by rw [le_div_iff₀ hx]; linarith) (by norm_num)
  have h4 : (u / x) ^ (-1 : ℝ) = x / u := by rw [Real.rpow_neg_one, inv_div]
  have h2 : x ^ (-(9 / 10) : ℝ) * (x / u) ≤ u ^ (-(9 / 10) : ℝ) := by
    calc x ^ (-(9 / 10) : ℝ) * (x / u)
        ≤ x ^ (-(9 / 10) : ℝ) * (u / x) ^ (-(9 / 10) : ℝ) := by
          rw [← h4]
          exact mul_le_mul_of_nonneg_left h3 hq
      _ = (x * (u / x)) ^ (-(9 / 10) : ℝ) :=
          (Real.mul_rpow hx.le (div_nonneg hu.le hx.le)).symm
      _ = u ^ (-(9 / 10) : ℝ) := by rw [e]
  have e2 : 1 - x / u = (u - x) / u := by field_simp
  have h6 : (u - x) / u ≤ (u - x) / x := div_le_div_of_nonneg_left (by linarith) hx hxu
  have h5 : x ^ (-(9 / 10) : ℝ) * (1 - x / u) ≤ (u - x) * (x ^ (-(9 / 10) : ℝ) / x) := by
    rw [e2]
    calc x ^ (-(9 / 10) : ℝ) * ((u - x) / u) ≤ x ^ (-(9 / 10) : ℝ) * ((u - x) / x) :=
          mul_le_mul_of_nonneg_left h6 hq
      _ = (u - x) * (x ^ (-(9 / 10) : ℝ) / x) := by ring
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have h7 : x ^ (-(9 / 10) : ℝ) * (1 - x / u)
      = x ^ (-(9 / 10) : ℝ) - x ^ (-(9 / 10) : ℝ) * (x / u) := by ring
  linarith

lemma prod_lip (a a' b b' d M q : ℝ) (h1 : |a' - a| ≤ d) (h2 : |b'| ≤ M) (h3 : |a| ≤ 1)
    (h4 : |b' - b| ≤ d * q) (hd : 0 ≤ d) :
    |a' * b' - a * b| ≤ d * (M + q) := by
  have e : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  have b1 : |(a' - a) * b'| ≤ d * M := by
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) hd
  have b2 : |a * (b' - b)| ≤ d * q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h4
  rw [e]
  have := abs_add_le ((a' - a) * b') (a * (b' - b))
  linarith

lemma Gd_lip (x u : ℝ) (hx : 0 < x) (hxu : x ≤ u) :
    |Gd u - Gd x| ≤ (u - x) * (26 + 2 * x ^ (-(9 / 10) : ℝ) + x ^ (-(9 / 10) : ℝ) / x) := by
  have hu : 0 ≤ u := by linarith
  have hd : 0 ≤ u - x := by linarith
  have a0 := pow_lip x u hx hxu
  have s1 : |Real.sin u - Real.sin x| ≤ u - x := by
    have := Real.abs_sin_sub_sin_le u x
    rwa [abs_of_nonneg hd] at this
  have c1 : |Real.cos u - Real.cos x| ≤ u - x := by
    have := Real.abs_cos_sub_cos_le u x
    rwa [abs_of_nonneg hd] at this
  have a1 := prod_lip (Real.sin x) (Real.sin u) (Cc x) (Cc u) (u - x) 13
    (x ^ (-(9 / 10) : ℝ)) s1 (Cc_bound u hu) (Real.abs_sin_le_one x)
    (E_incr Real.cos Real.continuous_cos Real.abs_cos_le_one x u hx hxu) hd
  have a2 := prod_lip (Real.cos x) (Real.cos u) (Ss x) (Ss u) (u - x) 13
    (x ^ (-(9 / 10) : ℝ)) c1 (Ss_bound u hu) (Real.abs_cos_le_one x)
    (E_incr Real.sin Real.continuous_sin Real.abs_sin_le_one x u hx hxu) hd
  have e : Gd u - Gd x = (u ^ (-(9 / 10) : ℝ) - x ^ (-(9 / 10) : ℝ))
      - (Real.sin u * Cc u - Real.sin x * Cc x) + (Real.cos u * Ss u - Real.cos x * Ss x) := by
    unfold Gd
    ring
  rw [e]
  have b0 := abs_le.1 a0
  have b1 := abs_le.1 a1
  have b2 := abs_le.1 a2
  rw [abs_le]
  constructor <;> nlinarith [b0.1, b0.2, b1.1, b1.2, b2.1, b2.2]

lemma G_taylor (x δ : ℝ) (hx : 0 < x) (hδ : 0 ≤ δ) :
    |G (x + δ) - G x - δ * Gd x|
      ≤ (26 + 2 * x ^ (-(9 / 10) : ℝ) + x ^ (-(9 / 10) : ℝ) / x) * δ ^ 2 := by
  have hq : 0 ≤ x ^ (-(9 / 10) : ℝ) := Real.rpow_nonneg hx.le _
  have hK : 0 ≤ 26 + 2 * x ^ (-(9 / 10) : ℝ) + x ^ (-(9 / 10) : ℝ) / x := by positivity
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => G u - u * Gd x) (Gd u - Gd x) u := by
    intro u hu
    have := (G_deriv u hu).sub ((hasDerivAt_id u).mul_const (Gd x))
    rw [one_mul] at this
    exact this
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ => G u - u * Gd x) (f' := fun u : ℝ => Gd u - Gd x)
    (s := Set.Icc x (x + δ))
    (C := δ * (26 + 2 * x ^ (-(9 / 10) : ℝ) + x ^ (-(9 / 10) : ℝ) / x))
    (x := x) (y := x + δ)
    (fun u hu => (hd u (lt_of_lt_of_le hx hu.1)).hasDerivWithinAt)
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact (Gd_lip x u hx hu.1).trans (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hK))
    (convex_Icc _ _) (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left, abs_of_nonneg hδ] at h
  have e : G (x + δ) - G x - δ * Gd x
      = (G (x + δ) - (x + δ) * Gd x) - (G x - x * Gd x) := by ring
  rw [e]
  refine h.trans (le_of_eq ?_)
  ring

lemma term_eq (lam y : ℝ) (hl : 0 < lam) (hy : 0 < y) :
    ∫ t in (0 : ℝ)..y, Real.cos (lam * t) / (y - t) ^ (9 / 10 : ℝ)
      = lam ^ (9 / 10 : ℝ) / lam * G (lam * y) := by
  have s1 : ∫ t in (0 : ℝ)..y, Real.cos (lam * t) / (y - t) ^ (9 / 10 : ℝ)
      = ∫ s in (0 : ℝ)..y, Real.cos (lam * (y - s)) / s ^ (9 / 10 : ℝ) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := y)
      (fun s : ℝ => Real.cos (lam * (y - s)) / s ^ (9 / 10 : ℝ)) y
    simp only [sub_sub_cancel, sub_self, sub_zero] at h
    exact h
  have hne : lam ^ (9 / 10 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hl _).ne'
  have s2 : ∫ s in (0 : ℝ)..y, Real.cos (lam * (y - s)) / s ^ (9 / 10 : ℝ)
      = ∫ s in (0 : ℝ)..y, lam ^ (9 / 10 : ℝ)
        * (Real.cos (lam * y - lam * s) / (lam * s) ^ (9 / 10 : ℝ)) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hy.le] at hs
    show Real.cos (lam * (y - s)) / s ^ (9 / 10 : ℝ) = lam ^ (9 / 10 : ℝ)
        * (Real.cos (lam * y - lam * s) / (lam * s) ^ (9 / 10 : ℝ))
    rw [Real.mul_rpow hl.le hs.1, mul_sub, ← mul_div_assoc, mul_div_mul_left _ _ hne]
  have s3 : ∫ s in (0 : ℝ)..y, lam ^ (9 / 10 : ℝ)
        * (Real.cos (lam * y - lam * s) / (lam * s) ^ (9 / 10 : ℝ))
      = lam ^ (9 / 10 : ℝ)
        * (lam⁻¹ * ∫ u in (0 : ℝ)..lam * y, Real.cos (lam * y - u) / u ^ (9 / 10 : ℝ)) := by
    rw [intervalIntegral.integral_const_mul]
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := y)
      (fun u : ℝ => Real.cos (lam * y - u) / u ^ (9 / 10 : ℝ)) hl.ne'
    rw [h, mul_zero, smul_eq_mul]
  have s4 : ∫ u in (0 : ℝ)..lam * y, Real.cos (lam * y - u) / u ^ (9 / 10 : ℝ)
      = G (lam * y) := by
    have hX : 0 ≤ lam * y := (mul_pos hl hy).le
    have e : ∀ u : ℝ, Real.cos (lam * y - u) / u ^ (9 / 10 : ℝ)
        = Real.cos (lam * y) * (Real.cos u / u ^ (9 / 10 : ℝ))
          + Real.sin (lam * y) * (Real.sin u / u ^ (9 / 10 : ℝ)) := by
      intro u
      rw [Real.cos_sub]
      ring
    simp only [e]
    rw [intervalIntegral.integral_add
      ((ii_g _ Real.continuous_cos 0 _ le_rfl hX).const_mul _)
      ((ii_g _ Real.continuous_sin 0 _ le_rfl hX).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rfl
  rw [s1, s2, s3, s4]
  ring

lemma A_pos : 0 < A := by unfold A; positivity

lemma A_lt : A < 1 := by unfold A; norm_num

lemma B_pos : 0 < B := by unfold B; positivity

lemma const_eq (k : ℕ) : A ^ k * ((B ^ k) ^ (9 / 10 : ℝ) / B ^ k) = (1 / B) ^ k := by
  have h : (B ^ k) ^ (9 / 10 : ℝ) = (2 ^ 27) ^ k := by
    unfold B
    rw [← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  rw [h]
  unfold A
  rw [one_div_pow, one_div_pow]
  have h2 : ((2 : ℝ) ^ 27) ^ k ≠ 0 := by positivity
  field_simp

lemma f_summable (t : ℝ) : Summable fun k : ℕ => A ^ k * Real.cos (B ^ k * t) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one A_pos.le A_lt) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg A_pos.le k)]
  exact mul_le_of_le_one_right (pow_nonneg A_pos.le k) (Real.abs_cos_le_one _)

lemma F_hasSum (y : ℝ) (hy : 0 < y) :
    HasSum (fun k : ℕ => (1 / B) ^ k * G (B ^ k * y)) (F y) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := y)
    (F := fun (k : ℕ) (t : ℝ) => A ^ k * Real.cos (B ^ k * t) / (y - t) ^ (9 / 10 : ℝ))
    (f := fun t : ℝ => f t / (y - t) ^ (9 / 10 : ℝ))
    (fun (k : ℕ) (t : ℝ) => A ^ k * (y - t) ^ (-(9 / 10) : ℝ))
    (fun k => ((measurable_const.mul (Real.measurable_cos.comp
      (measurable_const.mul measurable_id))).div
      ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun t ht => by
      rw [Set.uIoc_of_le hy.le] at ht
      have h0 : 0 ≤ y - t := by linarith [ht.2]
      rw [div_eq _ h0, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg A_pos.le k), abs_of_nonneg (Real.rpow_nonneg h0 _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (pow_nonneg A_pos.le k) (Real.abs_cos_le_one _))
        (Real.rpow_nonneg h0 _))
    (Filter.Eventually.of_forall fun t _ =>
      (summable_geometric_of_lt_one A_pos.le A_lt).mul_right _)
    (by
      have i := ((ii_w y 0).comp_sub_left y).const_mul (∑' k : ℕ, A ^ k)
      simp only [sub_self, sub_zero] at i
      refine i.congr_ae (Filter.Eventually.of_forall fun t => ?_)
      exact (tsum_mul_right).symm)
    (Filter.Eventually.of_forall fun t _ => (f_summable t).hasSum.div_const _)
  have e : ∀ k : ℕ, ∫ t in (0 : ℝ)..y, A ^ k * Real.cos (B ^ k * t) / (y - t) ^ (9 / 10 : ℝ)
      = (1 / B) ^ k * G (B ^ k * y) := by
    intro k
    have e1 : ∀ t : ℝ, A ^ k * Real.cos (B ^ k * t) / (y - t) ^ (9 / 10 : ℝ)
        = A ^ k * (Real.cos (B ^ k * t) / (y - t) ^ (9 / 10 : ℝ)) := fun t => mul_div_assoc _ _ _
    simp only [e1]
    rw [intervalIntegral.integral_const_mul, term_eq _ y (pow_pos B_pos k) hy, ← mul_assoc,
      const_eq]
  simp only [e] at h
  exact h

lemma B_two : (2 : ℝ) ≤ B := by unfold B; norm_num

lemma sumB (n : ℕ) : (∑ k ∈ Finset.range n, B ^ k) * B ≤ 2 * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, pow_succ]
    nlinarith [pow_pos B_pos n, B_two]

lemma tail_le (n : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    |∑' i : ℕ, (1 / B) ^ (i + (n + 1)) * G (B ^ (i + (n + 1)) * z)|
      ≤ 52 * (1 / B) ^ (n + 1) := by
  have hb0 : 0 ≤ 1 / B := by have := B_pos; positivity
  have hb1 : 1 / B ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) B_two
  have hs := (hasSum_geometric_of_lt_one hb0 (by linarith)).mul_left (26 * (1 / B) ^ (n + 1))
  have h := tsum_of_norm_bounded hs (f := fun i : ℕ =>
      (1 / B) ^ (i + (n + 1)) * G (B ^ (i + (n + 1)) * z)) (fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hb0 _), pow_add]
    have g := G_bound (B ^ (i + (n + 1)) * z) (mul_nonneg (pow_nonneg B_pos.le _) hz)
    have := mul_le_mul_of_nonneg_left g
      (mul_nonneg (pow_nonneg hb0 i) (pow_nonneg hb0 (n + 1)))
    linarith)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have h2 : (1 - 1 / B)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have := mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 26) (pow_nonneg hb0 (n + 1)))
  linarith

lemma term_est (y h : ℝ) (hy : 1 ≤ y) (hh : 0 ≤ h) (k : ℕ) :
    |(1 / B) ^ k * G (B ^ k * (y + h)) - (1 / B) ^ k * G (B ^ k * y) - h * Gd (B ^ k * y)|
      ≤ 29 * h ^ 2 * B ^ k := by
  have hBk : 0 < B ^ k := pow_pos B_pos k
  have hx1 : 1 ≤ B ^ k * y := by
    have : 1 ≤ B ^ k := one_le_pow₀ (by linarith [B_two])
    nlinarith
  have hx0 : 0 < B ^ k * y := by linarith
  have hq1 : (B ^ k * y) ^ (-(9 / 10) : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hq0 : 0 ≤ (B ^ k * y) ^ (-(9 / 10) : ℝ) := Real.rpow_nonneg hx0.le _
  have hq2 : (B ^ k * y) ^ (-(9 / 10) : ℝ) / (B ^ k * y) ≤ 1 := by
    rw [div_le_one hx0]
    linarith
  have tay := G_taylor (B ^ k * y) (B ^ k * h) hx0 (mul_nonneg hBk.le hh)
  have hsq : 0 ≤ (B ^ k * h) ^ 2 := sq_nonneg _
  have tay2 : |G (B ^ k * y + B ^ k * h) - G (B ^ k * y) - B ^ k * h * Gd (B ^ k * y)|
      ≤ 29 * (B ^ k * h) ^ 2 := by
    refine tay.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hsq
  have hb : (1 / B) ^ k * B ^ k = 1 := by
    rw [one_div_pow]
    field_simp
  have hbk : 0 ≤ (1 / B) ^ k := pow_nonneg (one_div_pos.2 B_pos).le k
  have e : (1 / B) ^ k * G (B ^ k * (y + h)) - (1 / B) ^ k * G (B ^ k * y) - h * Gd (B ^ k * y)
      = (1 / B) ^ k * (G (B ^ k * y + B ^ k * h) - G (B ^ k * y) - B ^ k * h * Gd (B ^ k * y)) := by
    rw [mul_add]
    linear_combination (h * Gd (B ^ k * y)) * hb
  rw [e, abs_mul, abs_of_nonneg hbk]
  have := mul_le_mul_of_nonneg_left tay2 hbk
  have e2 : (1 / B) ^ k * (29 * (B ^ k * h) ^ 2) = 29 * h ^ 2 * B ^ k := by
    linear_combination (29 * h ^ 2 * B ^ k) * hb
  linarith

lemma quot_est (y c : ℝ) (hy : 1 ≤ y) (hc : 0 < c) (n : ℕ) :
    |(F (y + c / B ^ n) - F y) - (∑ k ∈ Finset.range n, c / B ^ n * Gd (B ^ k * y))
        - (1 / B) ^ n * (G (B ^ n * y + c) - G (B ^ n * y))|
      ≤ 58 * c * (1 / B) * (c / B ^ n) + 104 * (1 / B) ^ (n + 1) := by
  have hBn : 0 < B ^ n := pow_pos B_pos n
  set h : ℝ := c / B ^ n with hh
  have hpos : 0 < h := div_pos hc hBn
  have hy0 : 0 < y := by linarith
  have hz0 : 0 < y + h := by linarith
  have e1 := (F_hasSum y hy0).summable.sum_add_tsum_nat_add (n + 1)
  rw [(F_hasSum y hy0).tsum_eq] at e1
  have e2 := (F_hasSum (y + h) hz0).summable.sum_add_tsum_nat_add (n + 1)
  rw [(F_hasSum (y + h) hz0).tsum_eq] at e2
  have ec : B ^ n * (y + h) = B ^ n * y + c := by
    rw [hh]
    field_simp
  rw [Finset.sum_range_succ, ec] at e2
  rw [Finset.sum_range_succ] at e1
  have t1 := tail_le n y hy0.le
  have t2 := tail_le n (y + h) hz0.le
  have es : ∑ k ∈ Finset.range n, ((1 / B) ^ k * G (B ^ k * (y + h))
        - (1 / B) ^ k * G (B ^ k * y) - h * Gd (B ^ k * y))
      = ∑ k ∈ Finset.range n, (1 / B) ^ k * G (B ^ k * (y + h))
        - ∑ k ∈ Finset.range n, (1 / B) ^ k * G (B ^ k * y)
        - ∑ k ∈ Finset.range n, h * Gd (B ^ k * y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have bs : |∑ k ∈ Finset.range n, ((1 / B) ^ k * G (B ^ k * (y + h))
        - (1 / B) ^ k * G (B ^ k * y) - h * Gd (B ^ k * y))|
      ≤ 58 * c * (1 / B) * h := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => term_est y h hy hpos.le k).trans ?_
    rw [← Finset.mul_sum]
    have sb := sumB n
    have hc' : h * B ^ n = c := by
      rw [hh]
      field_simp
    have hB1 : (1 / B) * B = 1 := by
      have := B_pos
      field_simp
    have h3 : (∑ k ∈ Finset.range n, B ^ k) ≤ 2 * B ^ n * (1 / B) := by
      have := mul_le_mul_of_nonneg_right sb (by have := B_pos; positivity : (0 : ℝ) ≤ 1 / B)
      have e3 : (∑ k ∈ Finset.range n, B ^ k) * B * (1 / B) = ∑ k ∈ Finset.range n, B ^ k := by
        rw [mul_assoc, mul_comm B, hB1, mul_one]
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 29 * h ^ 2)
    refine h4.trans (le_of_eq ?_)
    linear_combination (58 * h * (1 / B)) * hc'
  have key : (F (y + h) - F y) - (∑ k ∈ Finset.range n, h * Gd (B ^ k * y))
        - (1 / B) ^ n * (G (B ^ n * y + c) - G (B ^ n * y))
      = (∑ k ∈ Finset.range n, ((1 / B) ^ k * G (B ^ k * (y + h))
        - (1 / B) ^ k * G (B ^ k * y) - h * Gd (B ^ k * y)))
        + ((∑' i : ℕ, (1 / B) ^ (i + (n + 1)) * G (B ^ (i + (n + 1)) * (y + h)))
          - ∑' i : ℕ, (1 / B) ^ (i + (n + 1)) * G (B ^ (i + (n + 1)) * y)) := by
    rw [es, ← e1, ← e2]
    ring
  rw [key]
  have a1 := abs_le.1 bs
  have a2 := abs_le.1 t1
  have a3 := abs_le.1 t2
  rw [abs_le]
  constructor <;> linarith

lemma q_small (x : ℝ) (hx : B ≤ x) : x ^ (-(9 / 10) : ℝ) ≤ 1 / 1000 := by
  have h1 : x ^ (-(9 / 10) : ℝ) ≤ B ^ (-(9 / 10) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos B_pos hx (by norm_num)
  have h2 : B ^ (-(9 / 10) : ℝ) = ((2 : ℝ) ^ 27)⁻¹ := by
    rw [Real.rpow_neg B_pos.le]
    congr 1
    unfold B
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [h2] at h1
  refine h1.trans ?_
  norm_num

lemma shifts (x c : ℝ) (hx : 0 < x) (hc : 0 ≤ c) :
    |Cc (x + c) - Cc x| ≤ c * x ^ (-(9 / 10) : ℝ)
      ∧ |Ss (x + c) - Ss x| ≤ c * x ^ (-(9 / 10) : ℝ) := by
  have h1 := E_incr Real.cos Real.continuous_cos Real.abs_cos_le_one x (x + c) hx (by linarith)
  have h2 := E_incr Real.sin Real.continuous_sin Real.abs_sin_le_one x (x + c) hx (by linarith)
  rw [add_sub_cancel_left] at h1 h2
  exact ⟨h1, h2⟩

lemma quot_div (y c : ℝ) (hy : 1 ≤ y) (hc : 0 < c) (n : ℕ) :
    |(c / B ^ n)⁻¹ * (F (y + c / B ^ n) - F y) - (∑ k ∈ Finset.range n, Gd (B ^ k * y))
        - (G (B ^ n * y + c) - G (B ^ n * y)) / c|
      ≤ 58 * c * (1 / B) + 104 * (1 / B) / c := by
  have q := quot_est y c hy hc n
  have hBn : 0 < B ^ n := pow_pos B_pos n
  have hB := B_pos.ne'
  set h : ℝ := c / B ^ n with hh
  have hpos : 0 < h := div_pos hc hBn
  have hb : (1 / B) ^ n = h / c := by
    rw [hh, one_div_pow]
    field_simp
  have e : (F (y + h) - F y) - (∑ k ∈ Finset.range n, h * Gd (B ^ k * y))
        - (1 / B) ^ n * (G (B ^ n * y + c) - G (B ^ n * y))
      = h * (h⁻¹ * (F (y + h) - F y) - (∑ k ∈ Finset.range n, Gd (B ^ k * y))
        - (G (B ^ n * y + c) - G (B ^ n * y)) / c) := by
    rw [← Finset.mul_sum, hb]
    field_simp
  have e' : 58 * c * (1 / B) * h + 104 * (1 / B) ^ (n + 1)
      = h * (58 * c * (1 / B) + 104 * (1 / B) / c) := by
    rw [pow_succ, hb]
    field_simp
  rw [e, e', abs_mul, abs_of_pos hpos] at q
  exact le_of_mul_le_mul_left q hpos

lemma slope_lim (y D c : ℝ) (hD : HasDerivAt F D y) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, |(c / B ^ n)⁻¹ * (F (y + c / B ^ n) - F y) - D| ≤ 1 / 100 := by
  have hb0 : 0 ≤ 1 / B := (one_div_pos.2 B_pos).le
  have hb1 : 1 / B < 1 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) B_two
    linarith
  have ht : Filter.Tendsto (fun n : ℕ => c / B ^ n) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n => div_pos hc (pow_pos B_pos n)⟩
    have h0 : Filter.Tendsto (fun n : ℕ => c * (1 / B) ^ n) Filter.atTop (nhds (c * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hb0 hb1).const_mul c
    rw [mul_zero] at h0
    refine h0.congr fun n => ?_
    rw [one_div_pow, mul_one_div]
  have h2 := hD.tendsto_slope_zero_right.comp ht
  have h3 := (Metric.tendsto_nhds.1 h2) (1 / 100) (by norm_num)
  filter_upwards [h3] with n hn
  rw [Real.dist_eq] at hn
  exact hn.le

lemma f_bound (t : ℝ) : |f t| ≤ 2 := by
  have hs := hasSum_geometric_of_lt_one A_pos.le A_lt
  have h := tsum_of_norm_bounded hs (f := fun k : ℕ => A ^ k * Real.cos (B ^ k * t)) (fun k => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg A_pos.le k)]
    exact mul_le_of_le_one_right (pow_nonneg A_pos.le k) (Real.abs_cos_le_one _))
  rw [Real.norm_eq_abs] at h
  unfold f
  refine h.trans ?_
  rw [inv_le_comm₀ (by linarith [A_lt]) (by norm_num)]
  unfold A
  norm_num

lemma f_self (t : ℝ) : f t = Real.cos t + A * f (B * t) := by
  have e : ∀ k : ℕ, A ^ (k + 1) * Real.cos (B ^ (k + 1) * t)
      = A * (A ^ k * Real.cos (B ^ k * (B * t))) := fun k => by
    rw [pow_succ, pow_succ, mul_assoc (B ^ k) B t]
    ring
  unfold f
  rw [(f_summable t).tsum_eq_zero_add]
  simp only [e]
  rw [tsum_mul_left]
  simp

lemma A_rpow : B ^ (9 / 10 : ℝ) * A = 1 := by
  have h : B ^ (9 / 10 : ℝ) = 2 ^ 27 := by
    unfold B
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    norm_num
  rw [h]
  unfold A
  norm_num

lemma hol_step (n : ℕ) : ∀ x y : ℝ, |x - y| ≤ 1 → 1 ≤ B ^ n * |x - y| →
    |f x - f y| ≤ 6 * |x - y| ^ (9 / 10 : ℝ) - |x - y| := by
  induction n with
  | zero =>
    intro x y h1 h2
    rw [pow_zero, one_mul] at h2
    have hd : |x - y| = 1 := le_antisymm h1 h2
    rw [hd, Real.one_rpow]
    have := abs_sub (f x) (f y)
    linarith [f_bound x, f_bound y]
  | succ n ih =>
    intro x y h1 h2
    have hd0 : 0 ≤ |x - y| := abs_nonneg _
    have hc : |Real.cos x - Real.cos y| ≤ |x - y| := Real.abs_cos_sub_cos_le x y
    have e : f x - f y = (Real.cos x - Real.cos y) + A * (f (B * x) - f (B * y)) := by
      rw [f_self x, f_self y]
      ring
    have hBd : |B * x - B * y| = B * |x - y| := by
      rw [← mul_sub, abs_mul, abs_of_pos B_pos]
    have key : |f x - f y| ≤ |x - y| + A * |f (B * x) - f (B * y)| := by
      rw [e]
      have := abs_add_le (Real.cos x - Real.cos y) (A * (f (B * x) - f (B * y)))
      rw [abs_mul, abs_of_pos A_pos] at this
      linarith
    have hA := A_rpow
    generalize |x - y| = d at *
    rcases le_or_gt (B * d) 1 with hB | hB
    · have h3 : 1 ≤ B ^ n * |B * x - B * y| := by
        rw [hBd, ← mul_assoc, ← pow_succ]
        exact h2
      have h5 := ih (B * x) (B * y) (by rw [hBd]; exact hB) h3
      rw [hBd, Real.mul_rpow B_pos.le hd0] at h5
      have hAB : A * B = 8 := by unfold A B; norm_num
      have h6 := mul_le_mul_of_nonneg_left h5 A_pos.le
      have e2 : A * (6 * (B ^ (9 / 10 : ℝ) * d ^ (9 / 10 : ℝ)) - B * d)
          = 6 * d ^ (9 / 10 : ℝ) - 8 * d := by
        linear_combination (6 * d ^ (9 / 10 : ℝ)) * hA - d * hAB
      linarith
    · have h4 : |f (B * x) - f (B * y)| ≤ 4 := by
        have := abs_sub (f (B * x)) (f (B * y))
        linarith [f_bound (B * x), f_bound (B * y)]
      have hdp : d ≤ d ^ (9 / 10 : ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge' hd0 h1 (by norm_num : (0 : ℝ) ≤ 9 / 10)
          (by norm_num : (9 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      have hAd : A ≤ d ^ (9 / 10 : ℝ) := by
        have h5 : 1 / B ≤ d := by
          rw [div_le_iff₀ B_pos]
          linarith
        have h6 := Real.rpow_le_rpow (one_div_pos.2 B_pos).le h5 (by norm_num : (0 : ℝ) ≤ 9 / 10)
        have h7 : (1 / B) ^ (9 / 10 : ℝ) = A := by
          rw [Real.div_rpow zero_le_one B_pos.le, Real.one_rpow, one_div]
          exact (eq_inv_of_mul_eq_one_right hA).symm
        rwa [h7] at h6
      have h8 := mul_le_mul_of_nonneg_left h4 A_pos.le
      linarith

lemma holder : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |f x - f y| ≤ C * |x - y| ^ (9 / 10 : ℝ) := by
  refine ⟨6, by norm_num, fun x y => ?_⟩
  rcases le_or_gt |x - y| 1 with h | h
  · rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | h0
    · have hxy : x = y := by
        have := h0.symm
        rwa [abs_eq_zero, sub_eq_zero] at this
      rw [hxy]
      simp only [sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |x - y|) (by linarith [B_two] : 1 < B)
      have h2 : 1 ≤ B ^ n * |x - y| := by
        rw [div_lt_iff₀ h0] at hn
        exact hn.le
      have := hol_step n x y h h2
      linarith
  · have h4 : |f x - f y| ≤ 4 := by
      have := abs_sub (f x) (f y)
      linarith [f_bound x, f_bound y]
    have : 1 ≤ |x - y| ^ (9 / 10 : ℝ) := Real.one_le_rpow h.le (by norm_num)
    linarith

lemma err_small (c : ℝ) (h1 : 1 ≤ c) (h8 : c ≤ 8) :
    58 * c * (1 / B) + 104 * (1 / B) / c ≤ 1 / 1000 := by
  have hb0 : 0 ≤ 1 / B := (one_div_pos.2 B_pos).le
  have hbB : 1 / B ≤ 1 / 1000000 := by unfold B; norm_num
  have h2 := div_le_self (mul_nonneg (by norm_num : (0 : ℝ) ≤ 104) hb0) h1
  nlinarith

lemma lin2 (a b u v m : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hu : |u| ≤ m) (hv : |v| ≤ m) :
    |a * u + b * v| ≤ 2 * m := by
  have h1 : |a * u| ≤ m := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg u) ha).trans hu
  have h2 : |b * v| ≤ m := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg v) hb).trans hv
  have := abs_add_le (a * u) (b * v)
  linarith

lemma final_arith (π q g Q T1 T2 T3 W1 R2 R3 D Sn s1 s2 s3 C S : ℝ)
    (hpi : 3 < π) (hpi4 : π < 4) (hq0 : 0 ≤ q) (hq : q ≤ 1 / 1000)
    (a1 : |s1 - D| ≤ 1 / 100) (a2 : |s2 - D| ≤ 1 / 100) (a3 : |s3 - D| ≤ 1 / 100)
    (d1 : |s1 - Sn - T1| ≤ 1 / 1000) (d2 : |s2 - Sn - T2| ≤ 1 / 1000)
    (d3 : |s3 - Sn - T3| ≤ 1 / 1000)
    (t1 : T1 * (2 * π) = W1) (r1 : |W1| ≤ 2 * (2 * π * q))
    (t2 : T2 * π = -2 * g - R2) (r2 : |R2| ≤ 2 * (π * q))
    (t3 : T3 * (π / 2) = Q - g + R3) (r3 : |R3| ≤ 2 * (π / 2 * q))
    (hGQ : g ^ 2 + Q ^ 2 = C ^ 2 + S ^ 2) (hC : 2 ≤ C) : False := by
  have a1' := abs_le.1 a1
  have a2' := abs_le.1 a2
  have a3' := abs_le.1 a3
  have d1' := abs_le.1 d1
  have d2' := abs_le.1 d2
  have d3' := abs_le.1 d3
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  have r3' := abs_le.1 r3
  have p2 : (0 : ℝ) < 2 * π := by linarith
  have u1 : T1 ≤ 2 * q :=
    le_of_mul_le_mul_right (a := 2 * π) (by linarith) p2
  have l1 : -(2 * q) ≤ T1 :=
    le_of_mul_le_mul_right (a := 2 * π) (by linarith) p2
  have T2u : T2 ≤ 24 / 1000 := by linarith
  have T2l : -(24 / 1000) ≤ T2 := by linarith
  have T3u : T3 ≤ 24 / 1000 := by linarith
  have T3l : -(24 / 1000) ≤ T3 := by linarith
  have hp0 : (0 : ℝ) ≤ π := by linarith
  have m1 : T2 * π ≤ 24 / 1000 * 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 T2u) hp0, hpi4]
  have m2 : -(24 / 1000 * 4) ≤ T2 * π := by
    nlinarith only [mul_nonneg (sub_nonneg.2 T2l) hp0, hpi4]
  have m4 : T3 * π ≤ 24 / 1000 * 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 T3u) hp0, hpi4]
  have m5 : -(24 / 1000 * 4) ≤ T3 * π := by
    nlinarith only [mul_nonneg (sub_nonneg.2 T3l) hp0, hpi4]
  have m3 : π * q ≤ 4 / 1000 := by
    have := mul_le_mul_of_nonneg_right hpi4.le hq0
    linarith
  have m6 : 0 ≤ π * q := mul_nonneg hp0 hq0
  have gu : g ≤ 6 / 100 := by linarith
  have gl : -(6 / 100) ≤ g := by linarith
  have Qu : Q ≤ 12 / 100 := by linarith
  have Ql : -(12 / 100) ≤ Q := by linarith
  have g2 : g ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  have Q2 : Q ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_le]
    constructor <;> linarith
  have C2 : 4 ≤ C ^ 2 := by nlinarith only [hC]
  linarith [sq_nonneg S]

lemma not_diff (y : ℝ) (hy : 1 < y) : ¬ DifferentiableAt ℝ F y := by
  intro hd
  have hD := hd.hasDerivAt
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have p2 : (0 : ℝ) < 2 * Real.pi := by positivity
  have p1 : (0 : ℝ) < Real.pi := by positivity
  have p3 : (0 : ℝ) < Real.pi / 2 := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((slope_lim y _ (2 * Real.pi) hD p2).and (slope_lim y _ Real.pi hD p1)).and
      (slope_lim y _ (Real.pi / 2) hD p3))
  obtain ⟨⟨a1, a2⟩, a3⟩ := hN (N + 1) (Nat.le_succ N)
  have d1 := quot_div y (2 * Real.pi) hy.le p2 (N + 1)
  have d2 := quot_div y Real.pi hy.le p1 (N + 1)
  have d3 := quot_div y (Real.pi / 2) hy.le p3 (N + 1)
  have e1 := err_small (2 * Real.pi) (by linarith) (by linarith)
  have e2 := err_small Real.pi (by linarith) (by linarith)
  have e3 := err_small (Real.pi / 2) (by linarith) (by linarith)
  have hxB : B ≤ B ^ (N + 1) * y := by
    have h1 : 1 ≤ B ^ N := one_le_pow₀ (by linarith [B_two])
    have h2 : 1 ≤ B ^ N * y := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h2 B_pos.le
    rw [pow_succ]
    linarith
  generalize B ^ (N + 1) * y = x at *
  generalize ∑ k ∈ Finset.range (N + 1), Gd (B ^ k * y) = Sn at *
  have hx0 : 0 < x := lt_of_lt_of_le B_pos hxB
  have hx1 : 1 ≤ x := le_trans (by linarith [B_two]) hxB
  have hq := q_small x hxB
  have hq0 : 0 ≤ x ^ (-(9 / 10) : ℝ) := Real.rpow_nonneg hx0.le _
  obtain ⟨s1c, s1s⟩ := shifts x (2 * Real.pi) hx0 p2.le
  obtain ⟨s2c, s2s⟩ := shifts x Real.pi hx0 p1.le
  obtain ⟨s3c, s3s⟩ := shifts x (Real.pi / 2) hx0 p3.le
  have hC := Cc_lower x hx1
  have g1 : G (x + 2 * Real.pi) - G x
      = Real.cos x * (Cc (x + 2 * Real.pi) - Cc x)
        + Real.sin x * (Ss (x + 2 * Real.pi) - Ss x) := by
    unfold G
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    ring
  have g2 : G (x + Real.pi) - G x
      = -2 * G x - (Real.cos x * (Cc (x + Real.pi) - Cc x)
        + Real.sin x * (Ss (x + Real.pi) - Ss x)) := by
    unfold G
    rw [Real.cos_add_pi, Real.sin_add_pi]
    ring
  have g3 : G (x + Real.pi / 2) - G x
      = (-Real.sin x * Cc x + Real.cos x * Ss x) - G x
        + ((-Real.sin x) * (Cc (x + Real.pi / 2) - Cc x)
          + Real.cos x * (Ss (x + Real.pi / 2) - Ss x)) := by
    unfold G
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
    ring
  have r1 := lin2 _ _ _ _ _ (Real.abs_cos_le_one x) (Real.abs_sin_le_one x) s1c s1s
  have r2 := lin2 _ _ _ _ _ (Real.abs_cos_le_one x) (Real.abs_sin_le_one x) s2c s2s
  have r3 := lin2 (-Real.sin x) (Real.cos x) _ _ _
    (by rw [abs_neg]; exact Real.abs_sin_le_one x) (Real.abs_cos_le_one x) s3c s3s
  rw [← g1] at r1
  have hGQ : G x ^ 2 + (-Real.sin x * Cc x + Real.cos x * Ss x) ^ 2 = Cc x ^ 2 + Ss x ^ 2 := by
    unfold G
    linear_combination (Cc x ^ 2 + Ss x ^ 2) * Real.cos_sq_add_sin_sq x
  exact final_arith Real.pi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpi hpi4 hq0 hq a1 a2 a3
    (d1.trans e1) (d2.trans e2) (d3.trans e3)
    (div_mul_cancel₀ _ p2.ne') r1
    ((div_mul_cancel₀ _ p1.ne').trans g2) r2
    ((div_mul_cancel₀ _ p3.ne').trans g3) r3 hGQ hC

end OMA.P_mo_476248

theorem OMA.solution : type_of% @OMA.S_mo_476248.main := by
  intro h
  have h1 := h (9 / 10) (by norm_num) (by norm_num) OMA.P_mo_476248.f
    (by
      obtain ⟨C, hC, hf⟩ := OMA.P_mo_476248.holder
      exact ⟨C, hC, fun x _ y _ => hf x y⟩)
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioi] at h1
  have h2 : ∀ᵐ x : ℝ, x ∉ Set.Ioi (1 : ℝ) := by
    filter_upwards [h1] with x hx hmem
    exact OMA.P_mo_476248.not_diff x hmem (hx (Set.mem_Ioi.2 (lt_trans zero_lt_one (Set.mem_Ioi.1 hmem))))
  have h3 : MeasureTheory.volume (Set.Ioi (1 : ℝ)) = 0 :=
    MeasureTheory.measure_eq_zero_iff_ae_notMem.2 h2
  rw [Real.volume_Ioi] at h3
  exact ENNReal.top_ne_zero h3
