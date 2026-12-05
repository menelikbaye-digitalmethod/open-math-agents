import OMAStatements.S_mo_244179
import Mathlib

open MeasureTheory Set Filter Polynomial
open scoped Topology Interval

namespace OMA.S_mo_244179

private theorem reverse_coeff (r : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (reversePolynomial r a).coeff k = if k ≤ r then a (r-k) else 0 := by
  classical
  unfold reversePolynomial
  simp only [finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial]
  by_cases hk : k ≤ r
  · rw [if_pos hk, Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by
      intro hh
      exact False.elim (hh (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))))]
    simp
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro j hj
    have hne : j ≠ k := fun he => hk (he ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    simp [hne]

private theorem firstKind_reverse (n : ℕ) (a : ℕ → ℝ) {t : ℝ} (ht : t ≠ 0) :
    firstKind n a t = t^n * (reversePolynomial (n/2) a).eval ((t^2)⁻¹) := by
  let r := n/2
  have hr : 2*r ≤ n := by dsimp [r]; omega
  change t^(n-2*r) * (∑ i ∈ Finset.range (r+1), a i*t^(2*i)) =
    t^n * (reversePolynomial r a).eval ((t^2)⁻¹)
  unfold reversePolynomial
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => t^(n-2*r)*(a i*t^(2*i))) (r+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : r+1-1-j = r-j := by omega
  have hh : ((t^2)⁻¹)^j = (t^(2*j))⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [he, hh, mul_left_comm (t^n), ← pow_sub₀ t ht (by omega : 2*j ≤ n)]
  rw [show n-2*j = n-2*r+2*(r-j) by omega, pow_add]
  ring

private theorem analytic_inverseSqrt (h : ℝ) : AnalyticAt ℝ (inverseSqrt h) 0 := by
  let g (u : ℝ) := 1-h^2*u
  have hG : AnalyticAt ℝ g 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hg0 : 0 < g 0 := by simp [g]
  have hE : AnalyticAt ℝ (fun u => Real.exp ((-(1/2):ℝ) * Real.log (g u))) 0 :=
    (analyticAt_const.mul (hG.log hg0)).rexp'
  apply hE.congr
  have H := hG.continuousAt.eventually (Ioi_mem_nhds hg0)
  filter_upwards [H] with u hu
  rw [inverseSqrt, Real.rpow_def_of_pos (show 0 < g u from hu)]
  simp [g, mul_comm]

private theorem analytic_kernel (P : Polynomial ℝ) (h k : ℝ) (hP : P.eval 0 ≠ 0) :
    AnalyticAt ℝ (kernel P h k) 0 := by
  have hp : AnalyticAt ℝ (fun u : ℝ => P.eval u) 0 :=
    AnalyticOnNhd.eval_polynomial P 0 (mem_univ 0)
  exact ((hp.inv hP).pow 2 |>.mul (analytic_inverseSqrt h)).mul (analytic_inverseSqrt k)

private theorem local_series (P : Polynomial ℝ) (h k : ℝ) (hP : P.eval 0 ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ u : ℝ, |u| ≤ r →
      HasSum (fun j : ℕ => kernelCoeff P h k j * u^j) (kernel P h k u) := by
  have hs := (analytic_kernel P h k hP).hasFPowerSeriesAt.eventually_hasSum
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs
  refine ⟨r/2, by positivity, fun u hu => ?_⟩
  have H := hball (show u ∈ Metric.ball (0 : ℝ) r from by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  simpa only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, kernelCoeff, mem_ofPred_eq] using H


private theorem inv_image {ρ : ℝ} (hρ : 0 < ρ) :
    Inv.inv '' Ioo (0 : ℝ) ρ⁻¹ = Ioi ρ := by
  ext t
  constructor
  · rintro ⟨x, ⟨hx0, hx⟩, rfl⟩
    exact (lt_inv_comm₀ hx0 hρ).1 hx
  · intro ht
    have ht0 : 0 < t := hρ.trans ht
    exact ⟨t⁻¹, ⟨inv_pos.mpr ht0, (inv_lt_inv₀ ht0 hρ).2 ht⟩, inv_inv t⟩

private theorem sqrt_inverse_scale (h : ℝ) {s : ℝ} (hs : 0 < s) :
    Real.sqrt ((s⁻¹)^2-h^2) = s⁻¹ * Real.sqrt (1-h^2*s^2) := by
  rw [show (s⁻¹)^2-h^2 = (s⁻¹)^2*(1-h^2*s^2) by field_simp [hs.ne'],
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hs.le)]

private theorem inverseSqrt_eq (h : ℝ) {u : ℝ} (hu : 0 < 1-h^2*u) :
    inverseSqrt h u = (Real.sqrt (1-h^2*u))⁻¹ := by
  rw [inverseSqrt, Real.rpow_neg hu.le, Real.sqrt_eq_rpow]

private theorem inverse_density (n : ℕ) (a : ℕ → ℝ) (h k : ℝ) {s : ℝ}
    (hs : 0 < s) (hh : 0 < 1-h^2*s^2) (hk : 0 < 1-k^2*s^2)
    (hP : (reversePolynomial (n/2) a).eval (s^2) ≠ 0) :
    |-(s^2)⁻¹| • radialDensity n a h k s⁻¹ =
      s^(2*n) * kernel (reversePolynomial (n/2) a) h k (s^2) := by
  have hb : ((s⁻¹)^2)⁻¹ = s^2 := by rw [inv_pow, inv_inv]
  rw [smul_eq_mul, abs_neg, abs_of_nonneg (by positivity), radialDensity,
    firstKind_reverse n a (inv_ne_zero hs.ne'), hb, sqrt_inverse_scale h hs,
    sqrt_inverse_scale k hs, kernel, inverseSqrt_eq h hh, inverseSqrt_eq k hk]
  simp only [inv_pow, mul_pow, mul_inv_rev, inv_inv]
  field_simp [hs.ne', hP, (Real.sqrt_pos.2 hh).ne', (Real.sqrt_pos.2 hk).ne']
  ring

private theorem integral_transform (n : ℕ) (a : ℕ → ℝ) (h k : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∀ s ∈ Ioo (0 : ℝ) ρ⁻¹,
      0 < 1-h^2*s^2 ∧ 0 < 1-k^2*s^2 ∧ (reversePolynomial (n/2) a).eval (s^2) ≠ 0) :
    radialIntegral n a h k ρ =
      ∫ s in (0 : ℝ)..ρ⁻¹, s^(2*n) * kernel (reversePolynomial (n/2) a) h k (s^2) := by
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ρ⁻¹) :=
    (hasDerivAt_inv hs.1.ne').hasDerivWithinAt (s := Ioo (0 : ℝ) ρ⁻¹)
  have he := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd
    (fun s _ t _ h => inv_injective h) (radialDensity n a h k)
  rw [inv_image hρ] at he
  rw [radialIntegral, he, intervalIntegral.integral_of_le (inv_nonneg.mpr hρ.le),
    integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs =>
    inverse_density n a h k hs.1 (hdom s hs).1 (hdom s hs).2.1 (hdom s hs).2.2


private theorem integrate_powerSeries (n : ℕ) (d : ℕ → ℝ) (K : ℝ → ℝ)
    {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (hur : u^2 ≤ r)
    (hK : ∀ z : ℝ, |z| ≤ r → HasSum (fun j => d j * z^j) (K z)) :
    HasSum (fun j => integratedCoeff n d j * (u^2)^j)
      ((∫ s in (0 : ℝ)..u, s^(2*n)*K (s^2)) / u^(2*n+1)) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 u)
  let F (j : ℕ) (x : ℝ) := x^(2*n)*(d j*(x^2)^j)
  have hc : Summable (fun j => |d j| * r^j) := by
    simpa only [abs_mul, abs_pow, abs_of_nonneg hr.le] using
      (hK r (abs_of_nonneg hr.le).le).summable.abs
  have hFi (j : ℕ) : Integrable (F j) μ :=
    ((show Continuous (F j) by
      unfold F
      fun_prop).intervalIntegrable _ _).1
  have hb (j : ℕ) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) u) :
      ‖F j x‖ ≤ (u^(2*n))*(|d j| * r^j) := by
    have hx2 : x^2 ≤ u^2 := pow_le_pow_left₀ hx.1.le hx.2 2
    simpa only [F, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1.le] using
      mul_le_mul (pow_le_pow_left₀ hx.1.le hx.2 (2*n))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) (hx2.trans hur) j) (abs_nonneg _))
        (by positivity) (by positivity)
  have hnorm (j : ℕ) : (∫ x, ‖F j x‖ ∂μ) ≤ u^(2*n+1) * (|d j| * r^j) := by
    have H := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun x => ‖F j x‖) (C := u^(2*n)*(|d j| * r^j)) (a := 0) (b := u)
      (fun x hx => by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hx' : x ∈ Ioc (0 : ℝ) u := by simpa [uIoc_of_le hu.le] using hx
        exact hb j x hx')
    rw [intervalIntegral.integral_of_le hu.le, sub_zero, abs_of_nonneg hu.le,
      Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at H
    simpa [μ, pow_succ, mul_assoc, mul_comm, mul_left_comm] using H
  have hsum : Summable (fun j => ∫ x, ‖F j x‖ ∂μ) :=
    (hc.mul_left (u^(2*n+1))).of_norm_bounded
      (fun j => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hnorm j)
  have H := hasSum_integral_of_summable_integral_norm hFi hsum
  have he : (fun x => ∑' j, F j x) =ᵐ[μ] fun x => x^(2*n)*K (x^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
    have hx2 : |x^2| ≤ r := by
      rw [abs_of_nonneg (sq_nonneg x)]
      exact (pow_le_pow_left₀ hx.1.le hx.2 2).trans hur
    exact ((hK (x^2) hx2).mul_left (x^(2*n))).tsum_eq
  rw [integral_congr_ae he, ← intervalIntegral.integral_of_le hu.le] at H
  have hex (j : ℕ) : (∫ x, F j x ∂μ) =
      u^(2*n+1) * (integratedCoeff n d j * (u^2)^j) := by
    have hf : F j = fun x => d j * x^(2*n+2*j) := by
      funext x
      simp only [F, ← pow_mul, pow_add]
      ring
    rw [hf, ← intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_const_mul,
      integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, integratedCoeff, ← pow_mul]
    rw [show 2*n+2*j+1 = (2*n+1)+(2*j) by omega, pow_add]
    push_cast
    ring
  simp_rw [hex] at H
  have hu' : u^(2*n+1) ≠ 0 := pow_ne_zero _ hu.ne'
  simpa only [div_eq_mul_inv, mul_comm _ (u ^ (2*n+1))⁻¹, ← mul_assoc, inv_mul_cancel₀ hu',
    one_mul] using H.mul_left (u^(2*n+1))⁻¹


private theorem polynomialInverse_one (P : Polynomial ℝ) {u : ℝ} (hu : P.eval u ≠ 0) :
    HasDerivAt (fun x => (P.eval x)⁻¹^2)
      (-2*P.derivative.eval u*(P.eval u)⁻¹^3) u := by
  have H := ((P.hasDerivAt u).inv hu).pow 2
  change HasDerivAt (fun x => (P.eval x)⁻¹^2) _ u at H
  convert H using 1
  simp only [Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp [hu]

private theorem polynomialInverse_two (P : Polynomial ℝ) (hu : P.eval 0 ≠ 0) :
    iteratedDeriv 2 (fun x => (P.eval x)⁻¹^2) 0 =
      -2*P.derivative.derivative.eval 0*(P.eval 0)⁻¹^3 +
        6*(P.derivative.eval 0)^2*(P.eval 0)⁻¹^4 := by
  have he : deriv (fun x => (P.eval x)⁻¹^2) =ᶠ[𝓝 0]
      (fun x => -2*P.derivative.eval x*(P.eval x)⁻¹^3) := by
    filter_upwards [P.continuous.continuousAt.eventually_ne hu] with x hx
    exact (polynomialInverse_one P hx).deriv
  change iteratedDeriv (1+1) (fun x => (P.eval x)⁻¹^2) 0 = _
  rw [iteratedDeriv_succ', iteratedDeriv_one, he.deriv_eq]
  have h := ((P.derivative.hasDerivAt 0).const_mul (-2)).mul (((P.hasDerivAt 0).inv hu).pow 3)
  change HasDerivAt (fun x => -2*P.derivative.eval x*(P.eval x)⁻¹^3) _ 0 at h
  rw [h.deriv]
  simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hu]
  ring

private theorem affine_derivative (h u : ℝ) :
    HasDerivAt (fun x : ℝ => 1-h^2*x) (-(h^2)) u := by
  have H := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (h^2))
  change HasDerivAt (fun x : ℝ => 1-h^2*x) _ u at H
  simpa using H

private theorem inverseSqrt_one (h : ℝ) {u : ℝ} (hu : 0 < 1-h^2*u) :
    HasDerivAt (inverseSqrt h) ((h^2/2)*(1-h^2*u)^(-(3/2):ℝ)) u := by
  have hp := (affine_derivative h u).rpow_const (p := -(1/2 : ℝ)) (Or.inl hu.ne')
  unfold inverseSqrt
  convert hp using 1
  rw [show -(1/2 : ℝ)-1 = -(3/2) by ring]
  ring

private theorem inverseSqrt_two (h : ℝ) :
    iteratedDeriv 2 (inverseSqrt h) 0 = 3*h^4/4 := by
  have he : deriv (inverseSqrt h) =ᶠ[𝓝 0]
      (fun u => (h^2/2)*(1-h^2*u)^(-(3/2):ℝ)) := by
    have hc : ContinuousAt (fun u : ℝ => 1-h^2*u) 0 := by fun_prop
    have H := hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1-h^2*0 by simp))
    filter_upwards [H] with u hu
    exact (inverseSqrt_one h hu).deriv
  change iteratedDeriv (1+1) (inverseSqrt h) 0 = _
  rw [iteratedDeriv_succ', iteratedDeriv_one, he.deriv_eq]
  have hD := ((affine_derivative h 0).rpow_const (p := -(3/2 : ℝ))
    (Or.inl (by simp))).const_mul (h^2/2)
  rw [hD.deriv]
  simp
  ring

private theorem derivative_product_one {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv 1 (fun t => f t*g t) 0 =
      f 0*iteratedDeriv 1 g 0 + iteratedDeriv 1 f 0*g 0 := by
  have H := iteratedDeriv_fun_mul (n := 1) hf.contDiffAt hg.contDiffAt
  simpa [Finset.sum_range_succ, iteratedDeriv_zero] using H

private theorem derivative_product_two {f g : ℝ → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    iteratedDeriv 2 (fun t => f t*g t) 0 =
      f 0*iteratedDeriv 2 g 0 +
        2*iteratedDeriv 1 f 0*iteratedDeriv 1 g 0 +
        iteratedDeriv 2 f 0*g 0 := by
  have H := iteratedDeriv_fun_mul (n := 2) hf.contDiffAt hg.contDiffAt
  simpa [Finset.sum_range_succ, iteratedDeriv_zero] using H


private theorem kernel_first_three (P : Polynomial ℝ) (h k : ℝ) (hP : P.eval 0 ≠ 0) :
    kernelCoeff P h k 0 = lead0 P ∧ kernelCoeff P h k 1 = lead1 P h k ∧
      kernelCoeff P h k 2 = lead2 P h k := by
  let f (u : ℝ) := (P.eval u)⁻¹^2
  let g (u : ℝ) := inverseSqrt h u
  let l (u : ℝ) := inverseSqrt k u
  have ha := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) P (0 : ℝ) (mem_univ 0)
  have fA : AnalyticAt ℝ f 0 := (ha.inv hP).pow 2
  have gA : AnalyticAt ℝ g 0 := analytic_inverseSqrt h
  have lA : AnalyticAt ℝ l 0 := analytic_inverseSqrt k
  have fgA : AnalyticAt ℝ (fun t => f t*g t) 0 := fA.mul gA
  have f0 : f 0 = lead0 P := by simp [f, lead0, coeff_zero_eq_eval_zero]
  have g0 : g 0 = 1 := by simp [g, inverseSqrt]
  have l0 : l 0 = 1 := by simp [l, inverseSqrt]
  have f1 : iteratedDeriv 1 f 0 = -2*P.coeff 1*(P.coeff 0)⁻¹^3 := by
    rw [iteratedDeriv_one]
    change deriv (fun u => (P.eval u)⁻¹^2) 0 = _
    rw [(polynomialInverse_one P hP).deriv]
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  have f2 : iteratedDeriv 2 f 0 =
      -4*P.coeff 2*(P.coeff 0)⁻¹^3+6*(P.coeff 1)^2*(P.coeff 0)⁻¹^4 := by
    change iteratedDeriv 2 (fun u => (P.eval u)⁻¹^2) 0 = _
    rw [polynomialInverse_two P hP]
    norm_num [← coeff_zero_eq_eval_zero, coeff_derivative]
    ring_nf
    simp
  have g1 : iteratedDeriv 1 g 0 = h^2/2 := by
    rw [iteratedDeriv_one]
    change deriv (inverseSqrt h) 0 = _
    rw [(inverseSqrt_one h (u := 0) (by simp)).deriv]
    simp
  have l1 : iteratedDeriv 1 l 0 = k^2/2 := by
    rw [iteratedDeriv_one]
    change deriv (inverseSqrt k) 0 = _
    rw [(inverseSqrt_one k (u := 0) (by simp)).deriv]
    simp
  have g2 : iteratedDeriv 2 g 0 = 3*h^4/4 := inverseSqrt_two h
  have l2 : iteratedDeriv 2 l 0 = 3*k^4/4 := inverseSqrt_two k
  have H : kernel P h k = fun u => (f u*g u)*l u := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp [kernelCoeff, H, iteratedDeriv_zero, f0, g0, l0]
  · rw [kernelCoeff, H, derivative_product_one fgA lA,
      derivative_product_one fA gA, f0, g0, l0, f1, g1, l1]
    simp [lead1]
    ring
  · rw [kernelCoeff, H, derivative_product_two fgA lA,
      derivative_product_one fA gA, derivative_product_two fA gA,
      f0, g0, l0, f1, g1, l1, f2, g2, l2]
    norm_num [lead2]
    ring


private theorem series_tail {f : ℕ → ℝ} {S A q : ℝ} (hq : 0 ≤ q)
    (hq' : q < 1) (hs : HasSum f S) (hf : ∀ n, |f n| ≤ A*q^n) (N : ℕ) :
    |S - ∑ n ∈ Finset.range N, f n| ≤ A*q^N/(1-q) := by
  have H := hs.summable.sum_add_tsum_nat_add N
  rw [← hs.tsum_eq, ← H, add_sub_cancel_left]
  have hg := (summable_geometric_of_lt_one hq hq').mul_left A
  have hd := ((summable_nat_add_iff N).2 hs.summable).norm
  have hcomp := hd.tsum_le_tsum (fun n => by simpa [Real.norm_eq_abs] using hf (n+N))
    ((summable_nat_add_iff N).2 hg)
  calc
    _ ≤ ∑' n, ‖f (n+N)‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hd
    _ ≤ ∑' n : ℕ, A*q^(n+N) := hcomp
    _ = _ := by
      simp only [pow_add, tsum_mul_left, tsum_mul_right,
        tsum_geometric_of_lt_one hq hq', div_eq_mul_inv]
      ring


private theorem polynomial_series (P : Polynomial ℝ) (z : ℝ) :
    HasSum (fun j => P.coeff j*z^j) (P.eval z) := by
  rw [P.eval_eq_sum_range]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  rw [coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hj), zero_mul]

private theorem normalized_series (n : ℕ) (P : Polynomial ℝ) (h k : ℝ) {r u : ℝ}
    (hr : 0 < r) (hu : 0 < u) (hur : u^2 ≤ r)
    (hK : ∀ z : ℝ, |z| ≤ r → HasSum (fun j => kernelCoeff P h k j*z^j) (kernel P h k z)) :
    HasSum (fun j => expansionCoeff n P h k j*(u^2)^j)
      (P.eval (u^2) * ((∫ s in (0 : ℝ)..u, s^(2*n)*kernel P h k (s^2)) / u^(2*n+1))) := by
  have hP := polynomial_series P (u^2)
  have hi := integrate_powerSeries n (kernelCoeff P h k) (kernel P h k) hr hu hur hK
  have H := hasSum_sum_range_mul_of_summable_norm hP.summable.norm hi.summable.norm
  rw [hP.tsum_eq, hi.tsum_eq] at H
  convert H using 1 <;> try rfl
  funext j
  rw [expansionCoeff, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hj : j = i+(j-i) := by
    have := Finset.mem_range.mp hi
    omega
  have hp : (u^2)^j = (u^2)^i*(u^2)^(j-i) := by
    nth_rw 1 [hj]
    rw [pow_add]
  rw [hp]
  ring

private theorem expansion_first_three (n : ℕ) (P : Polynomial ℝ) (h k : ℝ) (hP : P.eval 0 ≠ 0) :
    expansionCoeff n P h k 0 = P.coeff 0*lead0 P/(2*(n : ℝ)+1) ∧
    expansionCoeff n P h k 1 =
      P.coeff 0*lead1 P h k/(2*(n : ℝ)+3) + P.coeff 1*lead0 P/(2*(n : ℝ)+1) ∧
    expansionCoeff n P h k 2 =
      P.coeff 0*lead2 P h k/(2*(n : ℝ)+5) + P.coeff 1*lead1 P h k/(2*(n : ℝ)+3) +
        P.coeff 2*lead0 P/(2*(n : ℝ)+1) := by
  obtain ⟨d0, d1, d2⟩ := kernel_first_three P h k hP
  constructor
  · norm_num [expansionCoeff, Finset.sum_range_succ, integratedCoeff, d0]
    ring
  constructor
  · norm_num [expansionCoeff, Finset.sum_range_succ, integratedCoeff, d0, d1]
    ring
  · norm_num [expansionCoeff, Finset.sum_range_succ, integratedCoeff, d0, d1, d2]
    ring

private theorem radial_integrable (n : ℕ) (a : ℕ → ℝ) (h k : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hdom : ∀ s ∈ Icc (0 : ℝ) ρ⁻¹,
      0 < 1-h^2*s^2 ∧ 0 < 1-k^2*s^2 ∧ (reversePolynomial (n/2) a).eval (s^2) ≠ 0) :
    IntegrableOn (radialDensity n a h k) (Ioi ρ) := by
  let P := reversePolynomial (n/2) a
  have hc : ContinuousOn (fun s : ℝ => s^(2*n)*kernel P h k (s^2)) (Icc 0 ρ⁻¹) := by
    intro x hx
    have H₁ : ContinuousAt (fun s : ℝ => P.eval (s^2)) x :=
      P.continuous.continuousAt.comp (continuousAt_id.pow 2)
    have hSq : ContinuousAt (fun s : ℝ => s^2) x := continuousAt_id.pow 2
    have H₂ : ContinuousAt (fun s => inverseSqrt h (s^2)) x :=
      (inverseSqrt_one h (u := x^2) (hdom x hx).1).continuousAt.comp (f := fun s : ℝ => s^2) (x := x) hSq
    have H₃ : ContinuousAt (fun s => inverseSqrt k (s^2)) x :=
      (inverseSqrt_one k (u := x^2) (hdom x hx).2.1).continuousAt.comp (f := fun s : ℝ => s^2) (x := x) hSq
    exact ((continuousAt_id.pow (2*n)).mul
      ((((H₁.inv₀ (hdom x hx).2.2).pow 2).mul H₂).mul H₃)).continuousWithinAt
  have hInt : IntegrableOn (fun s : ℝ => s^(2*n)*kernel P h k (s^2)) (Ioo 0 ρ⁻¹) :=
    ((hc.intervalIntegrable_of_Icc (inv_nonneg.mpr hρ.le)).1).mono_set Ioo_subset_Ioc_self
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) ρ⁻¹) :=
    (hasDerivAt_inv hs.1.ne').hasDerivWithinAt (s := Ioo (0 : ℝ) ρ⁻¹)
  have he := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd
    (fun s _ t _ h => inv_injective h) (radialDensity n a h k)
  rw [inv_image hρ] at he
  apply he.mpr
  refine hInt.congr_fun (fun x hx => ?_) measurableSet_Ioo
  have hp := hdom x (Ioo_subset_Icc_self hx)
  exact (inverse_density n a h k hx.1 hp.1 hp.2.1 hp.2.2).symm

private theorem full_expansion (n : ℕ) (a : ℕ → ℝ) (h k : ℝ) (ha : a (n/2) ≠ 0) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ ρ μ ν : ℝ, 0 < ρ → (ρ⁻¹)^2 < r →
      IntegrableOn (radialDensity n a h k) (Ioi ρ) ∧
      HasSum (fun j => angularPrefactor n a μ ν * (ρ⁻¹)^(n+1) *
        (expansionCoeff n (reversePolynomial (n/2) a) h k j * ((ρ⁻¹)^2)^j))
        (harmonic n a h k ρ μ ν) ∧
      ∀ N : ℕ, |harmonic n a h k ρ μ ν -
        ∑ j ∈ Finset.range N, angularPrefactor n a μ ν * (ρ⁻¹)^(n+1) *
          (expansionCoeff n (reversePolynomial (n/2) a) h k j * ((ρ⁻¹)^2)^j)| ≤
        |angularPrefactor n a μ ν * (ρ⁻¹)^(n+1)| * M * (((ρ⁻¹)^2)/r)^N / (1-(ρ⁻¹)^2/r) := by
  let P := reversePolynomial (n/2) a
  have hP : P.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, show P = reversePolynomial (n/2) a from rfl, reverse_coeff]
    simpa using ha
  obtain ⟨s, hs, hS⟩ := local_series P h k hP
  have hpos (c : ℝ) : ∀ᶠ z : ℝ in 𝓝 0, 0 < 1-c^2*z := by
    have hc : ContinuousAt (fun z : ℝ => 1-c^2*z) 0 := by fun_prop
    exact hc.eventually (Ioi_mem_nhds (show (0 : ℝ) < 1-c^2*0 by simp))
  have hGood : ∀ᶠ z : ℝ in 𝓝 0, 0<1-h^2*z ∧ 0<1-k^2*z ∧ P.eval z ≠ 0 :=
    (hpos h).and ((hpos k).and (P.continuous.continuousAt.eventually_ne hP))
  obtain ⟨ε, hε, hE⟩ := Metric.mem_nhds_iff.1 hGood
  let r := min s (ε/2)
  have hr : 0 < r := lt_min hs (by positivity)
  have hrS : r ≤ s := min_le_left _ _
  have hrε : r ≤ ε/2 := min_le_right _ _
  have hDom (z : ℝ) (hz : |z| ≤ r) : 0<1-h^2*z ∧ 0<1-k^2*z ∧ P.eval z ≠ 0 := by
    apply hE
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  have hSer (z : ℝ) (hz : |z| ≤ r) := hS z (hz.trans hrS)
  let c := expansionCoeff n P h k
  have hC : Summable (fun j => |c j| * r^j) := by
    have U := normalized_series n P h k hr (Real.sqrt_pos.2 hr)
      (by rw [Real.sq_sqrt hr.le]) hSer
    rw [Real.sq_sqrt hr.le] at U
    simpa only [c, abs_mul, abs_pow, abs_of_nonneg hr.le] using U.summable.abs
  let M := ∑' j, |c j| * r^j
  have hM : 0 ≤ M := tsum_nonneg fun _ => by positivity
  have hbound (j : ℕ) : |c j| * r^j ≤ M :=
    hC.le_tsum j (fun _ _ => by positivity)
  refine ⟨r, M, hr, hM, fun ρ μ ν hρ hρr => ?_⟩
  let u := ρ⁻¹
  have hu : 0 < u := inv_pos.mpr hρ
  have hchart (x : ℝ) (hx : x ∈ Icc 0 ρ⁻¹) :
      0 < 1-h^2*x^2 ∧ 0 < 1-k^2*x^2 ∧ P.eval (x^2) ≠ 0 := by
    apply hDom
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ hx.1 hx.2 2).trans hρr.le
  have hI := integral_transform n a h k hρ (fun x hx => hchart x (Ioo_subset_Icc_self hx))
  have H := normalized_series n P h k hr hu hρr.le hSer
  rw [← hI] at H
  let fac := angularPrefactor n a μ ν * u^(n+1)
  have hscale : u^(n+1) / u^(2*n+1) = ρ^n := by
    have hp : u^(2*n+1) = u^(n+1)*u^n := by
      rw [show 2*n+1 = (n+1)+n by omega, pow_add]
    rw [hp, div_mul_eq_div_div, div_self (pow_ne_zero _ hu.ne'), one_div]
    simp [u, inv_pow]
  have hEq : fac*(P.eval (u^2)*(radialIntegral n a h k ρ/u^(2*n+1))) =
      harmonic n a h k ρ μ ν := by
    rw [harmonic, firstKind_reverse n a hρ.ne']
    have hb : (ρ^2)⁻¹ = u^2 := by simp [u, inv_pow]
    rw [hb]
    change angularPrefactor n a μ ν*u^(n+1)*(P.eval (u^2)*
      (radialIntegral n a h k ρ/u^(2*n+1))) =
      angularPrefactor n a μ ν*(ρ^n*P.eval (u^2))*radialIntegral n a h k ρ
    rw [← hscale]
    ring
  have Hf := H.mul_left fac
  rw [hEq] at Hf
  refine ⟨radial_integrable n a h k hρ hchart, Hf, fun N => ?_⟩
  have hq : 0 ≤ u^2/r := by positivity
  have hq' : u^2/r < 1 := (div_lt_one hr).2 hρr
  apply series_tail hq hq' Hf _ N
  intro j
  change |fac*(c j*(u^2)^j)| ≤ |fac| * M*(u^2/r)^j
  rw [abs_mul fac (c j*(u^2)^j), abs_mul (c j) ((u^2)^j), abs_pow,
    abs_of_nonneg (sq_nonneg u)]
  calc
    _ = |fac| * (|c j| * r^j) * (u^2/r)^j := by
      rw [div_pow]
      field_simp [pow_ne_zero j hr.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg fac)) (pow_nonneg hq j)


end OMA.S_mo_244179

open OMA.S_mo_244179 in
theorem OMA.solution : type_of% @OMA.S_mo_244179.main := by
  intro n a h k ha P
  have hp : P.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]
    change (reversePolynomial (n/2) a).coeff 0 ≠ 0
    rw [reverse_coeff]
    simpa using ha
  exact ⟨reverse_coeff (n/2) a, expansion_first_three n P h k hp, full_expansion n a h k ha⟩
