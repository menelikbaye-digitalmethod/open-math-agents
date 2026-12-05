import OMAStatements.S_mo_463169
import Mathlib

namespace OMA.P463169
open Real OMA.S_mo_463169

noncomputable def Qf (y : ℝ) : ℝ :=
  (7782337832027/100000000000) + (1336959462357/25000000000) * Real.cos y ^ 1
    + (9285567903/250000000) * Real.cos y ^ 2 + (118440117/6250000) * Real.cos y ^ 3
    + (97076313/15625000) * Real.cos y ^ 4 + (36207/31250) * Real.cos y ^ 5
    + (1458/15625) * Real.cos y ^ 6

lemma hasDeriv_Q (x : ℝ) : HasDerivAt Qf
    (((1336959462357/25000000000) * Real.cos x ^ 0 + (9285567903/125000000) * Real.cos x ^ 1
      + (355320351/6250000) * Real.cos x ^ 2 + (97076313/3906250) * Real.cos x ^ 3
      + (36207/6250) * Real.cos x ^ 4 + (8748/15625) * Real.cos x ^ 5) * (-Real.sin x)) x := by
  have hc := Real.hasDerivAt_cos x
  have hb := (((((((hasDerivAt_const x (7782337832027/100000000000 : ℝ)).fun_add
    ((hc.fun_pow 1).const_mul (1336959462357/25000000000 : ℝ))).fun_add
    ((hc.fun_pow 2).const_mul (9285567903/250000000 : ℝ))).fun_add
    ((hc.fun_pow 3).const_mul (118440117/6250000 : ℝ))).fun_add
    ((hc.fun_pow 4).const_mul (97076313/15625000 : ℝ))).fun_add
    ((hc.fun_pow 5).const_mul (36207/31250 : ℝ))).fun_add
    ((hc.fun_pow 6).const_mul (1458/15625 : ℝ)))
  have hb2 : HasDerivAt Qf _ x := hb
  exact hb2.congr_deriv (by norm_num <;> ring)

lemma hasDeriv_G (x : ℝ) :
    HasDerivAt (fun y => (118602045238131/2500000000000 : ℝ) * y + Real.sin y * Qf y)
      ((1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 * (14 * Real.cos x - 12 * (3/10))) x := by
  have hs := Real.hasDerivAt_sin x
  have hb := ((hasDerivAt_id x).const_mul (118602045238131/2500000000000 : ℝ)).fun_add
    (hs.fun_mul (hasDeriv_Q x))
  have hb2 : HasDerivAt (fun y => (118602045238131/2500000000000 : ℝ) * y + Real.sin y * Qf y)
    _ x := hb
  refine hb2.congr_deriv ?_
  unfold Qf
  linear_combination (-((1336959462357/25000000000) * Real.cos x ^ 0
      + (9285567903/125000000) * Real.cos x ^ 1
      + (355320351/6250000) * Real.cos x ^ 2 + (97076313/3906250) * Real.cos x ^ 3
      + (36207/6250) * Real.cos x ^ 4 + (8748/15625) * Real.cos x ^ 5))
      * Real.sin_sq_add_cos_sq x

lemma hasDeriv_W7 (c : ℝ) (x : ℝ) :
    HasDerivAt (fun y => c * (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos y)^7)
      (c * (7 * (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 * (2*(3/10) * (-Real.sin x)))) x := by
  have hc := Real.hasDerivAt_cos x
  have hb := (((hc.const_mul (2*(3/10) : ℝ)).const_add (1 + (3/10 : ℝ)^2)).fun_pow 7).const_mul c
  exact hb.congr_deriv (by norm_num <;> ring)

lemma hpow (y : ℝ) : y ^ ((12:ℝ)/2) = y ^ 6 := by
  rw [show (12:ℝ)/2 = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast]

lemma hf (p : ℝ) : f 12 (3/10) p = ∫ x in (-Real.pi)..Real.pi,
    (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 *
      |(2 + 12) * Real.cos (x + p) - 12 * (3/10) * Real.cos p| := by
  unfold f
  simp only [hpow]

lemma f0_ge : 2 * Real.pi * (118602045238131/2500000000000 : ℝ) ≤ f 12 (3/10) 0 := by
  rw [hf 0]
  have hint : ∫ x in (-Real.pi)..Real.pi,
      (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 * (14 * Real.cos x - 12 * (3/10))
      = 2 * Real.pi * (118602045238131/2500000000000 : ℝ) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => (118602045238131/2500000000000 : ℝ) * y + Real.sin y * Qf y)
      (fun x _ => hasDeriv_G x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
    ring
  rw [← hint]
  apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  intro x _
  simp only [add_zero, Real.cos_zero, mul_one]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc (14 * Real.cos x - 12 * (3/10) : ℝ) = (2+12) * Real.cos x - 12 * (3/10) := by ring
    _ ≤ _ := le_abs_self _

lemma fhalf_eq : f 12 (3/10) (Real.pi / 2) = (32805818021887/125000000000 : ℝ) := by
  rw [hf (Real.pi / 2)]
  simp only [Real.cos_add_pi_div_two, Real.cos_pi_div_two, mul_zero, sub_zero]
  have hcont : Continuous (fun x : ℝ => (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 *
      |(2 + 12) * -Real.sin x|) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : ∀ x ∈ Set.uIcc (-Real.pi) 0, (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 *
      |(2 + 12) * -Real.sin x|
      = (10/3 : ℝ) * (7 * (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6
        * (2*(3/10) * (-Real.sin x))) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hx
    have hsin := Real.sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1
    rw [abs_of_nonneg (by linarith)]
    ring
  have e2 : ∀ x ∈ Set.uIcc 0 Real.pi, (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6 *
      |(2 + 12) * -Real.sin x|
      = (-(10/3) : ℝ) * (7 * (1 + (3/10 : ℝ)^2 + 2*(3/10)*Real.cos x)^6
        * (2*(3/10) * (-Real.sin x))) := by
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDeriv_W7 (10/3) x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDeriv_W7 (-(10/3)) x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Real.cos_neg, Real.cos_pi, Real.cos_zero]
  norm_num

end OMA.P463169

open OMA.S_mo_463169 OMA.P463169 in
theorem OMA.solution : type_of% @OMA.S_mo_463169.main := by
  intro H
  have hle := H 12 (3/10) (by norm_num) ⟨by norm_num, by norm_num⟩ 0
  rw [fhalf_eq] at hle
  have h0 := f0_ge
  have hpi := Real.pi_gt_d2
  linarith
