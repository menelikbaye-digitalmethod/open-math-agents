import OMAReductions.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1
import Mathlib

/-!
# Functional equation and complex Stirling reduction for the truncated Voronoï formula

Proof of `OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H2`.

For `0 < ε ≤ 1 / 8` and `T(x) = 2 * π * √((⌊√x⌋ + 1 / 2) * x)`, we prove that
`(1 / π) * ∫ t in 1..T(x), Re(ζ(-ε + i*t)^2 * x^(-ε + i*t) / (-ε + i*t))`
differs from
`(1 / (2 * π^2 * x^ε)) * ∑' n, (d(n) / n^(1 + ε)) * ∫ t in 1..T(x), (t / (2*π))^(2*ε) * cos(t * log(4*π^2*e^2*n*x / t^2))`
by `O(x^(1/4 + ε))` as `x → ∞`.

The proof proceeds in four steps:
1. Explicit vertical Stirling formula `Γ(z) = exp((z - 1/2) * log z - z + log(2*π)/2 + θ(z))`
   for `Im z ≠ 0` with `‖θ(z)‖ ≤ 1 / (12 * |Im z|) + 1 / (24 * (Im z)^2)` via third-order
   Euler-Maclaurin summation on Gudermann's remainder.
   (The vertical Stirling section and `sq_zeta_eq` / `zeta_eq_chi_mul` are adapted from
   `proofs/DirichletDivisorProblem.divisor_error_hardy.lean` — HardyDivisorOmega,
   Copyright 2026 Sky, GitHub: ChironTheCentaur, licensed under the Apache License, Version 2.0.)
2. Functional equation `ζ(s) = χ(s) * ζ(1 - s)` and the absolutely convergent Dirichlet series
   `ζ(1 + ε - i*t)^2 = ∑' n, d(n) / n^(1 + ε - i*t)`.
3. Uniform complex Stirling asymptotic
   `‖χ(-ε + i*t)^2 / (-ε + i*t) - M(ε, t)‖ ≤ (96 * e^12 + 7) * t^(2*ε - 1)`
   for all `0 < ε ≤ 1/8` and `t ≥ 1`, where
   `M(ε, t) = (1 / (2*π)) * (t / (2*π))^(2*ε) * exp(i * t * log(4*π^2*e^2 / t^2))`.
4. Dominated term-by-term integration over `[1, T(x)]` and integration of the `O(x^(-ε) * t^(2*ε - 1))`
   remainder, giving `O(x^(-ε) * T(x)^(2*ε)) = O(x^(ε / 2)) = O(x^(1/4 + ε))`.
-/

-- Credit: @carterleffen

namespace DirichletDivisorH2

open Complex Filter Topology Set MeasureTheory intervalIntegral LSeries
open scoped Real Nat

noncomputable section

-- ============================================================================
-- Section 1: Explicit vertical Stirling formula with Gudermann remainder
-- Adapted from HardyDivisorOmega (Apache License 2.0)
-- ============================================================================

/-- The third Bernoulli polynomial `B3(u) = u^3 - 3u^2/2 + u/2`. -/
def B3 (u : ℝ) : ℝ := u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u

lemma abs_B3_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : |B3 u| ≤ 1 / 16 := by
  unfold B3
  have h01 := mul_nonneg h0 (sub_nonneg.2 h1)
  rw [abs_le]
  constructor <;>
    nlinarith [mul_nonneg h01 (sq_nonneg (u - 1 / 2)), sq_nonneg (u - 1 / 2), mul_nonneg h0 h01,
      mul_nonneg (sub_nonneg.2 h1) h01]

/-- Gudermann's term `g(w) = (w + 1/2) * (log(w + 1) - log w) - 1`. -/
def gT (w : ℂ) : ℂ := (w + 1 / 2) * (log (w + 1) - log w) - 1

/-- `g(w)` minus its telescoping main part `1/(12w) - 1/(12(w + 1))`. -/
def hT (w : ℂ) : ℂ := gT w - (1 / (12 * w) - 1 / (12 * (w + 1)))

lemma slit {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + u ∈ slitPlane := by
  rw [mem_slitPlane_iff]; right; simpa using hw

lemma ne0 {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) : w + (u : ℂ) ≠ 0 := slitPlane_ne_zero (slit hw u)

/-- An antiderivative of `B3(u) / (w + u)^3`. -/
def prim (w t : ℂ) : ℂ :=
  t + (-3 * (w + 1 / 2)) * log (w + t) - (3 * w ^ 2 + 3 * w + 1 / 2) * (w + t)⁻¹
    + (w * (w + 1) * (w + 1 / 2) / 2) * ((w + t) ^ 2)⁻¹

lemma hasDerivAt_prim {w : ℂ} (hw : w.im ≠ 0) (u : ℝ) :
    HasDerivAt (fun u : ℝ => prim w u) ((B3 u : ℂ) / (w + u) ^ 3) u := by
  have h0 := ne0 hw u
  have hl : HasDerivAt (fun t : ℂ => w + t) 1 (u : ℂ) := (hasDerivAt_id _).const_add w
  have h2 := (hl.clog (slit hw u)).const_mul (-3 * (w + 1 / 2))
  have h3 := (hl.inv h0).const_mul (3 * w ^ 2 + 3 * w + 1 / 2)
  have h4 := ((hl.pow 2).inv (pow_ne_zero 2 h0)).const_mul (w * (w + 1) * (w + 1 / 2) / 2)
  have H := (((hasDerivAt_id (u : ℂ)).add h2).sub h3).add h4
  have H' := H.comp_ofReal
  convert H' using 1
  · funext y; simp only [prim, Pi.add_apply, Pi.sub_apply, Pi.inv_apply, Pi.pow_apply, id]
  · simp only [B3, Pi.pow_apply]; push_cast; field_simp; ring

lemma continuous_integrand {w : ℂ} (hw : w.im ≠ 0) :
    Continuous fun u : ℝ => (B3 u : ℂ) / (w + u) ^ 3 := by
  refine Continuous.div ?_ (by fun_prop) (fun u => pow_ne_zero 3 (ne0 hw u))
  unfold B3; push_cast; fun_prop

lemma hT_eq_integral {w : ℂ} (hw : w.im ≠ 0) :
    hT w = -(1 / 3) * ∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3 := by
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_prim hw u)
    ((continuous_integrand hw).intervalIntegrable _ _)]
  have hw0 : w ≠ 0 := by simpa using ne0 hw 0
  have hw1 : w + 1 ≠ 0 := by simpa using ne0 hw 1
  simp only [hT, gT, prim, ofReal_one, ofReal_zero, add_zero]
  field_simp
  ring

/-- `phi v s = s / (v^2 * √(s^2 + v^2))`, an antiderivative of `(s^2 + v^2)^(-3/2)`. -/
def phi (v s : ℝ) : ℝ := s / (v ^ 2 * √(s ^ 2 + v ^ 2))

lemma hasDerivAt_phi {v : ℝ} (hv : v ≠ 0) (s : ℝ) :
    HasDerivAt (phi v) (1 / ((s ^ 2 + v ^ 2) * √(s ^ 2 + v ^ 2))) s := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hs : HasDerivAt (fun s : ℝ => s ^ 2 + v ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
  have H := (hasDerivAt_id s).div ((hs.sqrt hq.ne').const_mul (v ^ 2)) (by positivity)
  have hsq := Real.sq_sqrt hq.le
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · symm
    simp only [id]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [hsq]; ring
  all_goals simp [phi]

lemma abs_phi_le {v : ℝ} (hv : v ≠ 0) (s : ℝ) : |phi v s| ≤ 1 / v ^ 2 := by
  have hq : 0 < s ^ 2 + v ^ 2 := by positivity
  have hr : 0 < √(s ^ 2 + v ^ 2) := Real.sqrt_pos.2 hq
  have hv2 : 0 < v ^ 2 := by positivity
  have habs : |s| ≤ √(s ^ 2 + v ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  rw [phi, abs_div, abs_of_pos (by positivity : 0 < v ^ 2 * √(s ^ 2 + v ^ 2)), div_le_div_iff₀
    (by positivity) hv2]
  nlinarith

lemma norm_integrand_le {w : ℂ} (hw : w.im ≠ 0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ‖(B3 u : ℂ) / (w + u) ^ 3‖ ≤ 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
      * √((w.re + u) ^ 2 + w.im ^ 2))) := by
  have hq : 0 < (w.re + u) ^ 2 + w.im ^ 2 := by positivity
  have hn : ‖w + (u : ℂ)‖ = √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  have hcube : ‖w + (u : ℂ)‖ ^ 3 = ((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2) := by
    rw [hn, pow_succ, Real.sq_sqrt hq.le]
  rw [norm_div, norm_pow, hcube, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_one_div (|B3 u|)]
  gcongr
  exact abs_B3_le hu.1 hu.2

lemma norm_hT_le {w : ℂ} (hw : w.im ≠ 0) :
    ‖hT w‖ ≤ 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
  rw [hT_eq_integral hw, norm_mul]
  have hb : ∀ u : ℝ, 0 < (w.re + u) ^ 2 + w.im ^ 2 := fun u => by positivity
  have hcont : Continuous fun u : ℝ =>
      1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2)) := by
    refine Continuous.div continuous_const (by fun_prop) (fun u => ?_)
    have := hb u; positivity
  have hI : ∫ u in (0 : ℝ)..1, 1 / (((w.re + u) ^ 2 + w.im ^ 2) * √((w.re + u) ^ 2 + w.im ^ 2))
      = phi w.im (w.re + 1) - phi w.im w.re := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun u => phi w.im (w.re + u))
      (fun u _ => ((hasDerivAt_phi hw (w.re + u)).comp u
        ((hasDerivAt_id u).const_add w.re)).congr_deriv (by simp))
      (hcont.intervalIntegrable _ _)]
    simp
  calc ‖-(1 / 3 : ℂ)‖ * ‖∫ u in (0 : ℝ)..1, (B3 u : ℂ) / (w + u) ^ 3‖
      ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, ‖(B3 u : ℂ) / (w + u) ^ 3‖ := by
        gcongr
        · norm_num
        · exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ 1 / 3 * ∫ u in (0 : ℝ)..1, 1 / 16 * (1 / (((w.re + u) ^ 2 + w.im ^ 2)
          * √((w.re + u) ^ 2 + w.im ^ 2))) := by
        gcongr
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_integrand hw).norm.intervalIntegrable _ _)
          ((hcont.const_mul _).intervalIntegrable _ _) (fun u hu => norm_integrand_le hw hu)
    _ = 1 / 48 * (phi w.im (w.re + 1) - phi w.im w.re) := by
        rw [intervalIntegral.integral_const_mul, hI]; ring

lemma norm_hT_add_le {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    ‖hT (z + k)‖ ≤ 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) := by
  have hw : (z + k).im ≠ 0 := by simpa using hz
  have := norm_hT_le hw
  simp only [add_re, natCast_re, add_im, natCast_im, add_zero] at this
  push_cast; convert this using 3; ring_nf

lemma sum_norm_hT_le {z : ℂ} (hz : z.im ≠ 0) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) := by
  calc ∑ k ∈ Finset.range n, ‖hT (z + k)‖
      ≤ ∑ k ∈ Finset.range n, 1 / 48 * (phi z.im (z.re + (k + 1 : ℕ)) - phi z.im (z.re + k)) :=
        Finset.sum_le_sum fun k _ => norm_hT_add_le hz k
    _ = 1 / 48 * (phi z.im (z.re + n) - phi z.im (z.re + (0 : ℕ))) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k : ℕ => phi z.im (z.re + k))]
    _ ≤ 1 / 48 * (1 / z.im ^ 2 + 1 / z.im ^ 2) := by
        have h1 := abs_phi_le hz (z.re + n)
        have h2 := abs_phi_le hz (z.re + (0 : ℕ))
        rw [abs_le] at h1 h2
        gcongr; linarith
    _ = 1 / (24 * z.im ^ 2) := by
        have : z.im ^ 2 ≠ 0 := by positivity
        field_simp; ring

lemma summable_hT {z : ℂ} (hz : z.im ≠ 0) : Summable fun k : ℕ => hT (z + k) :=
  Summable.of_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

lemma norm_tsum_hT_le {z : ℂ} (hz : z.im ≠ 0) : ‖∑' k : ℕ, hT (z + k)‖ ≤ 1 / (24 * z.im ^ 2) :=
  (norm_tsum_le_tsum_norm (summable_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))).trans
    (Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _) (sum_norm_hT_le hz))

/-- The Stirling remainder `theta(z) = 1/(12z) + ∑_{k ≥ 0} hT(z + k)`. -/
def theta (z : ℂ) : ℂ := 1 / (12 * z) + ∑' k : ℕ, hT (z + k)

/-- Explicit bound for every `z` off the real axis: `‖theta z‖ ≤ 1/(12|Im z|) + 1/(24 (Im z)^2)`. -/
theorem norm_theta_le {z : ℂ} (hz : z.im ≠ 0) :
    ‖theta z‖ ≤ 1 / (12 * |z.im|) + 1 / (24 * z.im ^ 2) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_tsum_hT_le hz))
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat]
  gcongr
  exact Complex.abs_im_le_norm z

lemma sum_log_eq (z : ℂ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), log (z + j) =
      (z + n + 1 / 2) * log (z + n) - (z - 1 / 2) * log z - n - ∑ k ∈ Finset.range n, gT (z + k) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, gT]
    push_cast
    rw [add_assoc z (n : ℂ) 1]
    ring

lemma GammaSeq_eq_exp {z : ℂ} (hz : z.im ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = cexp (z * (Real.log n : ℂ) + (Real.log (n ! : ℕ) : ℂ)
      - ∑ j ∈ Finset.range (n + 1), log (z + j)) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  rw [GammaSeq, exp_sub, exp_add, exp_sum, cpow_def_of_ne_zero hn', natCast_log, natCast_log,
    exp_log (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))]
  congr 1
  · rw [mul_comm z]
  · exact Finset.prod_congr rfl fun j _ => (exp_log (hj j)).symm

lemma tendsto_log_factorial :
    Tendsto (fun n : ℕ => Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n) atTop
      (𝓝 (Real.log (2 * π) / 2)) := by
  have h := ((Real.continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi).add_const (1 / 2 * Real.log 2)
  have hlim : Real.log √π + 1 / 2 * Real.log 2 = Real.log (2 * π) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) (by positivity)]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp, Stirling.log_stirlingSeq_formula]
  rw [Real.log_mul (by norm_num) hn0.ne', Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma tendsto_log_shift {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop (𝓝 z) := by
  have hz0 : z ≠ 0 := by simpa using ne0 hz 0
  have hu : Tendsto (fun n : ℕ => z / n) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat z, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_ne_zero hz0 (Nat.cast_ne_zero.2 (by omega))
  have hd : HasDerivAt log 1 1 := by
    simpa using hasDerivAt_log (by simp : (1 : ℂ) ∈ slitPlane)
  have hs := hd.tendsto_slope_zero.comp hu
  have hc : Tendsto (fun n : ℕ => z + z * (z + 1 / 2) * (1 / (n : ℂ))) atTop (𝓝 z) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ)).const_mul
      (z * (z + 1 / 2)) |>.const_add z
  have := hc.mul hs
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h1 : (1 : ℂ) + z / n ≠ 0 := by
    have := ne0 hz n
    contrapose! this
    have : z + n = n * (1 + z / n) := by field_simp; ring
    simp_all
  have hsplit : log (z + n) = (Real.log n : ℂ) + log (1 + z / n) := by
    rw [← log_ofReal_mul hn0 h1]; congr 1; push_cast; field_simp; ring
  simp only [Function.comp, log_one, sub_zero, smul_eq_mul, hsplit, add_sub_cancel_left]
  field_simp
  ring

lemma tendsto_sum_gT {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, gT (z + k)) atTop (𝓝 (theta z)) := by
  have hj : ∀ j : ℕ, z + j ≠ 0 := fun j => by simpa using ne0 hz j
  have hf : Tendsto (fun n : ℕ => 1 / (12 * (z + n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (z / n + 1)⁻¹ * (1 / (n : ℂ)) / 12) atTop
        (𝓝 ((0 + 1)⁻¹ * 0 / 12)) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat z).add_const 1).inv₀ (by norm_num)).mul
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℂ))).div_const 12
    simp only [zero_add, inv_one, mul_zero, zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have h2 : z / n + 1 ≠ 0 := by
      intro h; apply hj n; field_simp at h; linear_combination h
    field_simp
  have hS := (summable_hT hz).hasSum.tendsto_sum_nat
  have := (hf.const_sub (1 / (12 * z))).add hS
  simp only [sub_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  have hg : ∀ k : ℕ, gT (z + (k : ℂ)) = (1 / (12 * (z + (k : ℂ)))
      - 1 / (12 * (z + ((k + 1 : ℕ) : ℂ)))) + hT (z + (k : ℂ)) := by
    intro k; simp only [hT]; push_cast; rw [add_assoc]; ring
  have hsum : ∑ k ∈ Finset.range n, gT (z + (k : ℂ)) = (1 / (12 * z) - 1 / (12 * (z + (n : ℂ))))
      + ∑ k ∈ Finset.range n, hT (z + (k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun k _ => hg k), Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun k : ℕ => 1 / (12 * (z + (k : ℂ))))]
    simp
  exact hsum.symm

/-- Stirling's formula with Gudermann remainder, valid for every `z` off the real axis. -/
theorem Gamma_eq_exp {z : ℂ} (hz : z.im ≠ 0) :
    Gamma z = cexp ((z - 1 / 2) * log z - z + (Real.log (2 * π) / 2 : ℝ) + theta z) := by
  have hE : Tendsto (fun n : ℕ => (z - 1 / 2) * log z + ∑ k ∈ Finset.range n, gT (z + k)
      + ((Real.log (n ! : ℕ) - (n + 1 / 2) * Real.log n + n : ℝ) : ℂ)
      - (z + n + 1 / 2) * (log (z + n) - (Real.log n : ℂ))) atTop
      (𝓝 ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z)) :=
    ((((tendsto_sum_gT hz).const_add _).add
      ((continuous_ofReal.tendsto _).comp tendsto_log_factorial)).sub (tendsto_log_shift hz))
  have hG : Tendsto (GammaSeq z) atTop
      (𝓝 (cexp ((z - 1 / 2) * log z + theta z + ((Real.log (2 * π) / 2 : ℝ) : ℂ) - z))) := by
    refine ((continuous_exp.tendsto _).comp hE).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [GammaSeq_eq_exp hz (by omega), Function.comp, sum_log_eq]
    congr 1
    push_cast
    ring
  rw [tendsto_nhds_unique (GammaSeq_tendsto_Gamma z) hG]
  congr 1
  ring

-- ============================================================================
-- Section 2: Functional equation and Dirichlet series for `ζ(s)^2`
-- ============================================================================

/-- The functional-equation factor `χ(s)` satisfying `ζ(s) = χ(s) * ζ(1 - s)`. -/
def chi (s : ℂ) : ℂ :=
  2 * (2 * π) ^ (s - 1) * Gamma (1 - s) * cos (π * (1 - s) / 2)

/-- Functional equation `ζ(s) = χ(s) * ζ(1 - s)` off the real axis. -/
theorem zeta_eq_chi_mul {s : ℂ} (hs : s.im ≠ 0) : riemannZeta s = chi s * riemannZeta (1 - s) := by
  have h1 : ∀ n : ℕ, (1 - s) ≠ -(n : ℂ) := by
    intro n h
    apply hs
    have := congrArg Complex.im h
    simpa using this
  have h2 : (1 - s) ≠ 1 := by
    intro h
    apply hs
    have : s = 0 := by linear_combination -h
    simp [this]
  have := riemannZeta_one_sub h1 h2
  rw [sub_sub_cancel] at this
  rw [this, chi, neg_sub]

/-- `ζ(s)^2 = ∑' n, d(n) / n^s` for `Re s > 1`, with absolute convergence. -/
lemma sq_zeta_eq {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (n.divisors.card : ℂ) / (n : ℂ) ^ s) = riemannZeta s ^ 2 ∧
      Summable (fun n : ℕ => (n.divisors.card : ℂ) / (n : ℂ) ^ s) := by
  open ArithmeticFunction in
  set Z : ArithmeticFunction ℂ :=
    ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)
  have hZ : ⇑Z = fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ) := by
    funext n; simp [Z]
  have h1 : (fun n : ℕ => ((n.divisors.card : ℕ) : ℂ)) = ⇑(Z * Z) := by
    have hsig : (fun n : ℕ => ((n.divisors.card : ℕ) : ℂ)) = fun n => ((sigma 0 n : ℕ) : ℂ) := by
      funext n; simp [sigma_zero_apply]
    rw [hsig, ← zeta_mul_pow_eq_sigma, pow_zero_eq_zeta]
    funext n; simp only [Z, ← natCoe_mul, natCoe_apply]
  have hsZ : LSeriesSummable ⇑Z s := by rw [hZ]; exact LSeriesSummable_zeta_iff.mpr hs
  have hL : LSeries (fun n => ((n.divisors.card : ℕ) : ℂ)) s = riemannZeta s ^ 2 := by
    rw [h1, LSeries_mul' hsZ hsZ, hZ, LSeries_zeta_eq_riemannZeta hs, sq]
  have hS : LSeriesSummable (fun n => ((n.divisors.card : ℕ) : ℂ)) s := by
    rw [h1]; exact LSeriesSummable_mul hsZ hsZ
  have hterm : (fun n : ℕ => LSeries.term (fun k => ((k.divisors.card : ℕ) : ℂ)) s n) =
      (fun n : ℕ => (n.divisors.card : ℂ) / (n : ℂ) ^ s) := by
    funext n
    cases n with
    | zero => simp [LSeries.term]
    | succ k => simp [LSeries.term]
  refine ⟨?_, ?_⟩
  · simpa [LSeries, hterm] using hL
  · simpa [LSeriesSummable, hterm] using hS

lemma norm_divisor_term_eq (n : ℕ) {s : ℂ} :
    ‖(n.divisors.card : ℂ) / (n : ℂ) ^ s‖ = (n.divisors.card : ℝ) / (n : ℝ) ^ s.re := by
  cases n with
  | zero => simp
  | succ k =>
    have hk : 0 < k + 1 := Nat.succ_pos k
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hk]

lemma summable_divisor_real {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => (n.divisors.card : ℝ) / (n : ℝ) ^ σ) := by
  have h := (sq_zeta_eq (s := (σ : ℂ)) (by simpa using hσ)).2.norm
  simpa [norm_divisor_term_eq] using h

lemma norm_zeta_sq_le {σ t : ℝ} (hσ : 1 < σ) :
    ‖riemannZeta ((σ : ℂ) - (t : ℂ) * I) ^ 2‖ ≤
      ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ σ := by
  set w : ℂ := (σ : ℂ) - (t : ℂ) * I
  have hw : 1 < w.re := by simpa [w] using hσ
  obtain ⟨heq, hsum⟩ := sq_zeta_eq hw
  rw [← heq]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans (le_of_eq ?_)
  congr 1
  funext n
  rw [norm_divisor_term_eq]
  simp [w]

-- ============================================================================
-- Section 3: Complex Stirling asymptotic for `χ(-ε + i*t)^2 / (-ε + i*t)`
-- ============================================================================

/-- Leading asymptotic kernel `M(ε, t) = (1 / (2*π)) * (t / (2*π))^(2*ε) * exp(i * t * log(4*π^2*e^2 / t^2))`. -/
def mainKernel (ε t : ℝ) : ℂ :=
  (1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) *
    cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ))

lemma abs_log_one_add_le {u : ℝ} (hu : 0 ≤ u) : |Real.log (1 + u)| ≤ u := by
  rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + u by linarith)
  linarith

lemma abs_arctan_sub_self_le {u : ℝ} (hu : 0 ≤ u) : |Real.arctan u - u| ≤ u ^ 3 / 3 := by
  have hf_mono : MonotoneOn (fun y : ℝ => y - Real.arctan y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun y _ =>
        ((hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)).differentiableAt.differentiableWithinAt
    · intro y _
      have hd : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      rw [hd.deriv]
      have h1 : 1 / (1 + y ^ 2) ≤ 1 := by
        rw [one_div]; exact inv_le_one_of_one_le₀ (by nlinarith)
      linarith
  have hg_mono : MonotoneOn (fun y : ℝ => y ^ 3 / 3 - (y - Real.arctan y)) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 3).div_const 3).sub
        (continuous_id.sub Real.continuous_arctan)).continuousOn
    · intro y _
      have hd1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have hd2 : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · intro y _
      have hd1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y).div_const 3
      have hd2 : HasDerivAt (fun y : ℝ => y - Real.arctan y) (1 - 1 / (1 + y ^ 2)) y :=
        (hasDerivAt_id y).sub (Real.hasDerivAt_arctan y)
      have hd : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - (y - Real.arctan y))
          (y ^ 2 - (1 - 1 / (1 + y ^ 2))) y := hd1.sub hd2
      rw [hd.deriv]
      have hpos : (0 : ℝ) < 1 + y ^ 2 := by positivity
      have heq : y ^ 2 - (1 - 1 / (1 + y ^ 2)) = y ^ 4 / (1 + y ^ 2) := by
        field_simp; ring
      rw [heq]
      positivity
  have h01 : 0 ≤ u - Real.arctan u := by
    have := hf_mono Set.self_mem_Ici hu hu
    simpa using this
  have h02 : u - Real.arctan u ≤ u ^ 3 / 3 := by
    have := hg_mono Set.self_mem_Ici hu hu
    simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.arctan_zero, sub_zero] at this
    linarith
  rw [abs_sub_comm, abs_of_nonneg h01]
  exact h02

lemma arg_sub_mul_I {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    arg ((a : ℂ) - (t : ℂ) * I) = -(π / 2) + Real.arctan (a / t) := by
  set r : ℝ := √(a ^ 2 + t ^ 2)
  set θ : ℝ := -(π / 2) + Real.arctan (a / t)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hat_pos : 0 < Real.arctan (a / t) := Real.arctan_pos.2 (div_pos ha ht)
  have hat_lt : Real.arctan (a / t) < π / 2 := Real.arctan_lt_pi_div_two (a / t)
  have hθ : θ ∈ Ioc (-π) π := by
    dsimp only [θ]
    constructor <;> linarith [Real.pi_pos]
  have hsq : √(1 + (a / t) ^ 2) = r / t := by
    have h1 : 1 + (a / t) ^ 2 = (a ^ 2 + t ^ 2) / t ^ 2 := by field_simp; ring
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]
  have hcos : Real.cos θ = a / r := by
    have hθ' : θ = Real.arctan (a / t) - π / 2 := by ring
    rw [hθ', Real.cos_sub_pi_div_two, Real.sin_arctan, hsq]
    field_simp
  have hsin : Real.sin θ = -(t / r) := by
    have hθ' : θ = Real.arctan (a / t) - π / 2 := by ring
    rw [hθ', Real.sin_sub_pi_div_two, Real.cos_arctan, hsq]
    field_simp
  have hrepr : (a : ℂ) - (t : ℂ) * I = (r : ℂ) * (cos (θ : ℂ) + sin (θ : ℂ) * I) := by
    rw [← ofReal_cos, ← ofReal_sin, hcos, hsin]
    apply Complex.ext <;> simp <;> field_simp
  rw [hrepr]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

lemma log_sub_mul_I {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    log ((a : ℂ) - (t : ℂ) * I) =
      ((Real.log t : ℂ) - ((π / 2 : ℝ) : ℂ) * I + ((a / t : ℝ) : ℂ) * I) +
        (((Real.log (1 + a ^ 2 / t ^ 2) / 2 : ℝ) : ℂ) +
          (((Real.arctan (a / t) - a / t : ℝ) : ℂ) * I)) := by
  have hnorm : ‖(a : ℂ) - (t : ℂ) * I‖ = t * √(1 + a ^ 2 / t ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    have h1 : ((a : ℂ) - (t : ℂ) * I).re ^ 2 + ((a : ℂ) - (t : ℂ) * I).im ^ 2 =
        t ^ 2 * (1 + a ^ 2 / t ^ 2) := by
      simp; field_simp; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  have hre : Real.log ‖(a : ℂ) - (t : ℂ) * I‖ = Real.log t + Real.log (1 + a ^ 2 / t ^ 2) / 2 := by
    rw [hnorm, Real.log_mul ht.ne' (Real.sqrt_pos.2 (by positivity)).ne',
      Real.log_sqrt (by positivity)]
  rw [Complex.log, hre, arg_sub_mul_I ha ht]
  push_cast
  ring

lemma norm_cexp_sub_one_le (z : ℂ) : ‖cexp z - 1‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ => cexp ((u : ℂ) * z)) (z * cexp ((u : ℂ) * z)) u := by
    intro u
    have h1 : HasDerivAt (fun w : ℂ => cexp (w * z)) (cexp ((u : ℂ) * z) * z) (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).mul_const z).cexp
    have h2 := h1.comp_ofReal
    convert h2 using 1
    ring
  have hcont : Continuous (fun u : ℝ => z * cexp ((u : ℂ) * z)) := by fun_prop
  have hftc : ∫ u in (0 : ℝ)..1, z * cexp ((u : ℂ) * z) = cexp z - 1 := by
    rw [integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u) (hcont.intervalIntegrable _ _)]
    simp
  rw [← hftc]
  have hbound : ∀ u ∈ uIoc (0 : ℝ) 1, ‖z * cexp ((u : ℂ) * z)‖ ≤ Real.exp ‖z‖ * ‖z‖ := by
    intro u hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    rw [norm_mul, Complex.norm_exp, mul_comm ‖z‖]
    have hre : ((u : ℂ) * z).re = u * z.re := by simp
    rw [hre]
    gcongr
    have hzre : z.re ≤ ‖z‖ := le_trans (le_abs_self _) (Complex.abs_re_le_norm z)
    have h1 : u * z.re ≤ u * ‖z‖ := mul_le_mul_of_nonneg_left hzre hu.1.le
    have h2 : u * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg z)
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using hint

/-- Uniform complex Stirling asymptotic for `χ(-ε + i*t)^2 / (-ε + i*t)` on `t ≥ 1`, `0 < ε ≤ 1/8`. -/
theorem norm_chi_sq_div_sub_mainKernel_le {ε t : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8) (ht : 1 ≤ t) :
    ‖chi (-(ε : ℂ) + (t : ℂ) * I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * I) - mainKernel ε t‖ ≤
      (96 * Real.exp 12 + 7) * t ^ (2 * ε - 1) := by
  have ht0 : 0 < t := by linarith
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a : ℝ := 1 + ε
  have ha0 : 0 < a := by linarith
  have ha9 : a ≤ 9 / 8 := by linarith
  set s : ℂ := -(ε : ℂ) + (t : ℂ) * I
  set w : ℂ := (a : ℂ) - (t : ℂ) * I
  have hw_eq : 1 - s = w := by simp only [s, w, a]; push_cast; ring
  have hs_ne : s ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
    linarith
  have hw_im : w.im ≠ 0 := by simp [w]; linarith
  -- Gamma Stirling remainder
  set δ1 : ℝ := Real.log (1 + a ^ 2 / t ^ 2) / 2
  set δ2 : ℝ := Real.arctan (a / t) - a / t
  set RΓ : ℂ := I * (((a * (a - 1 / 2) / t : ℝ) : ℂ)) +
    (w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I) + theta w
  set L0 : ℂ := ((a - 1 / 2 : ℝ) : ℂ) * (Real.log t : ℂ) - ((π * t / 2 : ℝ) : ℂ) +
    ((Real.log (2 * π) / 2 : ℝ) : ℂ) +
    I * (((-t * Real.log t + t - π / 2 * (a - 1 / 2) : ℝ) : ℂ))
  have hΓ_exp : Gamma w = cexp L0 * cexp RΓ := by
    rw [Gamma_eq_exp hw_im, ← Complex.exp_add]
    congr 1
    rw [log_sub_mul_I ha0 ht0]
    simp only [L0, RΓ, w, δ1, δ2]
    push_cast
    field_simp [ht0.ne']
    ring_nf
    simp [I_sq]
    ring
  -- Bound on ‖RΓ‖
  have hδ1 : |δ1| ≤ 1 / t ^ 2 := by
    have h1 := abs_log_one_add_le (show 0 ≤ a ^ 2 / t ^ 2 by positivity)
    have h2 : a ^ 2 / 2 ≤ 1 := by nlinarith
    have h3 : |δ1| = |Real.log (1 + a ^ 2 / t ^ 2)| / 2 := by
      simp [δ1, abs_div]
    rw [h3]
    calc |Real.log (1 + a ^ 2 / t ^ 2)| / 2
        ≤ (a ^ 2 / t ^ 2) / 2 := by linarith
      _ = (a ^ 2 / 2) / t ^ 2 := by ring
      _ ≤ 1 / t ^ 2 := by gcongr
  have hδ2 : |δ2| ≤ 1 / t ^ 2 := by
    have h1 := abs_arctan_sub_self_le (show 0 ≤ a / t by positivity)
    have h2 : a ^ 3 / 3 ≤ 1 := by nlinarith [sq_nonneg a]
    have h3 : (a / t) ^ 3 / 3 = (a ^ 3 / 3) / (t ^ 2 * t) := by ring
    have h4 : (a ^ 3 / 3) / (t ^ 2 * t) ≤ 1 / t ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg t]
    exact h1.trans (h3 ▸ h4)
  have hnorm_w_half : ‖w - 1 / 2‖ ≤ 2 * t := by
    have hsub : w - 1 / 2 = ((a - 1 / 2 : ℝ) : ℂ) + ((-(t : ℝ) : ℝ) : ℂ) * I := by
      simp only [w]; push_cast; ring
    rw [hsub]
    calc ‖((a - 1 / 2 : ℝ) : ℂ) + ((-(t : ℝ) : ℝ) : ℂ) * I‖
        ≤ ‖((a - 1 / 2 : ℝ) : ℂ)‖ + ‖((-(t : ℝ) : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |a - 1 / 2| + |t| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
      _ ≤ 1 + t := by
          rw [abs_of_nonneg (by linarith), abs_of_pos ht0]
          linarith
      _ ≤ 2 * t := by linarith
  have hnorm_δ : ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖ ≤ 2 / t ^ 2 := by
    calc ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖
        ≤ ‖(δ1 : ℂ)‖ + ‖(δ2 : ℂ) * I‖ := norm_add_le _ _
      _ = |δ1| + |δ2| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 1 / t ^ 2 + 1 / t ^ 2 := add_le_add hδ1 hδ2
      _ = 2 / t ^ 2 := by ring
  have hnorm_θ : ‖theta w‖ ≤ 1 / t := by
    have h := norm_theta_le hw_im
    have him : |w.im| = t := by simp [w, abs_of_pos ht0]
    have him2 : w.im ^ 2 = t ^ 2 := by simp [w]
    rw [him, him2] at h
    have h1 : 1 / (24 * t ^ 2) ≤ 1 / (24 * t) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h2 : 1 / (12 * t) + 1 / (24 * t) = 1 / (8 * t) := by field_simp; ring
    have h3 : 1 / (8 * t) ≤ 1 / t := one_div_le_one_div_of_le ht0 (by linarith)
    linarith
  have hnorm_term1 : ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ))‖ ≤ 1 / t := by
    have ha_half : 0 < a - 1 / 2 := by linarith
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 : a * (a - 1 / 2) ≤ 1 := by nlinarith
    exact div_le_div_of_nonneg_right h1 ht0.le
  have hnorm_term2 : ‖(w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ ≤ 4 / t := by
    rw [norm_mul]
    calc ‖w - 1 / 2‖ * ‖(δ1 : ℂ) + (δ2 : ℂ) * I‖
        ≤ (2 * t) * (2 / t ^ 2) :=
          mul_le_mul hnorm_w_half hnorm_δ (norm_nonneg _) (by positivity)
      _ = 4 / t := by field_simp; ring
  have hnorm_RΓ : ‖RΓ‖ ≤ 6 / t := by
    calc ‖RΓ‖
        ≤ ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ)) +
            (w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ + ‖theta w‖ := norm_add_le _ _
      _ ≤ ‖I * (((a * (a - 1 / 2) / t : ℝ) : ℂ))‖ +
            ‖(w - 1 / 2) * ((δ1 : ℂ) + (δ2 : ℂ) * I)‖ + ‖theta w‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 1 / t + 4 / t + 1 / t := add_le_add (add_le_add hnorm_term1 hnorm_term2) hnorm_θ
      _ = 6 / t := by ring
  -- Cosine factorization
  set η2 : ℂ := cexp (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ))
  have hcos_eq : cos (π * w / 2) =
      (1 / 2 : ℂ) * cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * (1 + η2) := by
    rw [Complex.cos.eq_1]
    have he1 : (π * w / 2) * I = ((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ) := by
      simp only [w]; push_cast; ring_nf; simp [I_sq]; ring
    have he2 : -(π * w / 2) * I =
        (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) +
          (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ)) := by
      simp only [w]; push_cast; ring_nf; simp [I_sq]; ring
    have hexp2 : cexp (-(π * w / 2) * I) =
        cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * η2 := by
      rw [he2, Complex.exp_add]
    rw [he1, hexp2]
    ring
  have hnorm_η2 : ‖η2‖ ≤ 1 / t := by
    rw [Complex.norm_exp]
    have hre : (-((π * t : ℝ) : ℂ) - I * ((π * a : ℝ) : ℂ)).re = -(π * t) := by simp
    rw [hre, Real.exp_neg]
    have hexp : t ≤ Real.exp (π * t) := by
      have h1 := Real.add_one_le_exp (π * t)
      nlinarith [Real.pi_gt_three]
    rw [one_div]
    exact inv_anti₀ ht0 hexp
  -- Power factor (2 * π) ^ (s - 1)
  have hpow_eq : ((2 * π : ℂ)) ^ (s - 1) =
      cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
        I * ((t * Real.log (2 * π) : ℝ) : ℂ)) := by
    have h2π_ne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2π.ne'
    have hcast : (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, cpow_def_of_ne_zero h2π_ne, ← Complex.ofReal_log h2π.le]
    congr 1
    simp only [s, a]
    push_cast
    ring
  -- Assemble chi(s)^2 / s = mainKernel(ε, t) * (E1^2 * E2^2 * E3)
  set E1 : ℂ := cexp RΓ
  set E2 : ℂ := 1 + η2
  set E3 : ℂ := (I * (t : ℂ)) / s
  have hchi_sq_div :
      chi s ^ 2 / s = mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3) := by
    have hchi_eq : chi s =
        cexp (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
          I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) * (E1 * E2) := by
      rw [chi, hw_eq, hpow_eq, hΓ_exp, hcos_eq]
      have hmul :
          2 * cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
            I * ((t * Real.log (2 * π) : ℝ) : ℂ)) * (cexp L0 * E1) *
            ((1 / 2 : ℂ) * cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ)) * E2) =
          (cexp (((-a : ℝ) : ℂ) * (Real.log (2 * π) : ℂ) +
            I * ((t * Real.log (2 * π) : ℝ) : ℂ)) * cexp L0 *
            cexp (((π * t / 2 : ℝ) : ℂ) + I * ((π * a / 2 : ℝ) : ℂ))) * (E1 * E2) := by ring
      rw [hmul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [Real.log_div ht0.ne' h2π.ne']
      simp only [L0, a]
      push_cast
      ring
    have hmain_exp :
        cexp (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
          I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) ^ 2 =
        (I * (t : ℂ)) * mainKernel ε t := by
      rw [sq, ← Complex.exp_add]
      have hlog_eq :
          2 * (Real.log (2 * π) - Real.log t + 1) =
            Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) := by
        have h4 : 4 * π ^ 2 * Real.exp 2 = (2 * π) ^ 2 * Real.exp 2 := by ring
        rw [h4, Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (Real.exp_pos 2).ne',
          Real.log_pow, Real.log_pow, Real.log_exp]
        ring
      have hexp_split :
          (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) +
          (((1 / 2 + ε : ℝ) : ℂ) * ((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            I * (((t * (Real.log (2 * π) - Real.log t + 1) + π / 4 : ℝ) : ℂ))) =
          (((Real.log (t / (2 * π)) : ℝ) : ℂ) +
            (((2 * ε) * Real.log (t / (2 * π)) : ℝ) : ℂ)) +
          (((π : ℂ) / 2) * I +
            I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) := by
        rw [← hlog_eq]
        push_cast
        ring
      rw [hexp_split, Complex.exp_add, Complex.exp_add, Complex.exp_add,
        ← Complex.ofReal_exp, Real.exp_log (div_pos ht0 h2π),
        ← Complex.ofReal_exp, mul_comm (2 * ε), ← Real.rpow_def_of_pos (div_pos ht0 h2π),
        Complex.exp_pi_div_two_mul_I]
      simp only [mainKernel]
      push_cast
      ring
    rw [hchi_eq, mul_pow, hmain_exp, mul_pow]
    simp only [E3]
    field_simp [hs_ne]
  -- Bound ‖E1^2 * E2^2 * E3 - 1‖
  have hE1_sub : ‖E1 ^ 2 - 1‖ ≤ 12 * Real.exp 12 / t := by
    have hE1_sq : E1 ^ 2 = cexp (2 * RΓ) := by
      simp only [E1, sq, ← Complex.exp_add]; congr 1; ring
    rw [hE1_sq]
    have h2R : ‖2 * RΓ‖ ≤ 12 / t := by
      rw [norm_mul, Complex.norm_ofNat]
      calc (2 : ℝ) * ‖RΓ‖ ≤ 2 * (6 / t) := by linarith
        _ = 12 / t := by ring
    have h2R12 : ‖2 * RΓ‖ ≤ 12 := h2R.trans (div_le_self (by norm_num) ht)
    calc ‖cexp (2 * RΓ) - 1‖
        ≤ Real.exp ‖2 * RΓ‖ * ‖2 * RΓ‖ := norm_cexp_sub_one_le (2 * RΓ)
      _ ≤ Real.exp 12 * (12 / t) :=
          mul_le_mul (Real.exp_le_exp.2 h2R12) h2R (norm_nonneg _) (Real.exp_pos 12).le
      _ = 12 * Real.exp 12 / t := by ring
  have hE2_sub : ‖E2 ^ 2 - 1‖ ≤ 3 / t := by
    have h1 : E2 ^ 2 - 1 = 2 * η2 + η2 ^ 2 := by simp only [E2]; ring
    have hη1 : ‖η2‖ ≤ 1 := hnorm_η2.trans (div_le_self (by norm_num) ht)
    rw [h1]
    calc ‖2 * η2 + η2 ^ 2‖
        ≤ ‖2 * η2‖ + ‖η2 ^ 2‖ := norm_add_le _ _
      _ = 2 * ‖η2‖ + ‖η2‖ * ‖η2‖ := by rw [norm_mul, Complex.norm_ofNat, norm_pow, sq]
      _ ≤ 2 * (1 / t) + 1 * (1 / t) :=
          add_le_add (by linarith) (mul_le_mul hη1 hnorm_η2 (norm_nonneg _) zero_le_one)
      _ = 3 / t := by ring
  have hE2_norm : ‖E2 ^ 2‖ ≤ 4 := by
    have hη1 : ‖η2‖ ≤ 1 := hnorm_η2.trans (div_le_self (by norm_num) ht)
    have hE2_1 : ‖E2‖ ≤ 2 := by
      calc ‖(1 : ℂ) + η2‖ ≤ ‖(1 : ℂ)‖ + ‖η2‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by simp [hη1]
        _ = 2 := by norm_num
    rw [norm_pow]
    nlinarith [norm_nonneg E2]
  have hE3_sub : ‖E3 - 1‖ ≤ 1 / t := by
    have h1 : E3 - 1 = (ε : ℂ) / s := by
      simp only [E3]
      field_simp [hs_ne]
      simp only [s]
      ring
    rw [h1, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hst : t ≤ ‖s‖ := by
      have := Complex.abs_im_le_norm s
      simpa [s, abs_of_pos ht0] using this
    calc ε / ‖s‖ ≤ ε / t := div_le_div_of_nonneg_left hε0.le ht0 hst
      _ ≤ 1 / t := div_le_div_of_nonneg_right (by linarith) ht0.le
  have hE3_norm : ‖E3‖ ≤ 2 := by
    have h1 : ‖E3 - 1‖ ≤ 1 := hE3_sub.trans (div_le_self (by norm_num) ht)
    have h2 : E3 = (E3 - 1) + 1 := by ring
    rw [h2]
    calc ‖(E3 - 1) + 1‖ ≤ ‖E3 - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by simp [h1]
      _ = 2 := by norm_num
  have hprod_sub : ‖E1 ^ 2 * E2 ^ 2 * E3 - 1‖ ≤ (96 * Real.exp 12 + 7) / t := by
    have hsplit : E1 ^ 2 * E2 ^ 2 * E3 - 1 =
        (E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3 + (E3 - 1) := by ring
    rw [hsplit]
    calc ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3 + (E3 - 1)‖
        ≤ ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3 + (E2 ^ 2 - 1) * E3‖ + ‖E3 - 1‖ := norm_add_le _ _
      _ ≤ ‖(E1 ^ 2 - 1) * E2 ^ 2 * E3‖ + ‖(E2 ^ 2 - 1) * E3‖ + ‖E3 - 1‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = ‖E1 ^ 2 - 1‖ * ‖E2 ^ 2‖ * ‖E3‖ + ‖E2 ^ 2 - 1‖ * ‖E3‖ + ‖E3 - 1‖ := by
          simp only [norm_mul]
      _ ≤ (12 * Real.exp 12 / t) * 4 * 2 + (3 / t) * 2 + 1 / t := by
          gcongr
      _ = (96 * Real.exp 12 + 7) / t := by ring
  -- Norm of mainKernel ε t
  have hmain_norm : ‖mainKernel ε t‖ ≤ t ^ (2 * ε) := by
    simp only [mainKernel, norm_mul, norm_div, norm_one]
    have hexp1 : ‖cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have h2π1 : (1 : ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    rw [hexp1, mul_one, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _),
      Real.div_rpow ht0.le h2π.le, one_div]
    have hpow_ge : 1 ≤ (2 * π) ^ (2 * ε) := Real.one_le_rpow h2π1 (by linarith)
    have hdiv_le : t ^ (2 * ε) / (2 * π) ^ (2 * ε) ≤ t ^ (2 * ε) :=
      div_le_self (Real.rpow_nonneg ht0.le _) hpow_ge
    calc (2 * π)⁻¹ * (t ^ (2 * ε) / (2 * π) ^ (2 * ε))
        ≤ 1 * t ^ (2 * ε) :=
          mul_le_mul (inv_le_one_of_one_le₀ h2π1) hdiv_le (by positivity) zero_le_one
      _ = t ^ (2 * ε) := one_mul _
  -- Final assembly
  rw [hchi_sq_div]
  have hfac : mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3) - mainKernel ε t =
      mainKernel ε t * (E1 ^ 2 * E2 ^ 2 * E3 - 1) := by ring
  rw [hfac, norm_mul]
  calc ‖mainKernel ε t‖ * ‖E1 ^ 2 * E2 ^ 2 * E3 - 1‖
      ≤ t ^ (2 * ε) * ((96 * Real.exp 12 + 7) / t) :=
        mul_le_mul hmain_norm hprod_sub (norm_nonneg _) (Real.rpow_nonneg ht0.le _)
    _ = (96 * Real.exp 12 + 7) * (t ^ (2 * ε) / t) := by ring
    _ = (96 * Real.exp 12 + 7) * t ^ (2 * ε - 1) := by
        rw [Real.rpow_sub ht0, Real.rpow_one]

-- ============================================================================
-- Section 4: Term-by-term integration and main asymptotic bound
-- ============================================================================

/-- Pointwise identification of the main series integrand with `Re(M(ε, t) * ζ(1+ε-it)^2 * x^(-ε+it))`. -/
lemma main_series_pointwise {ε x t : ℝ} (hε0 : 0 < ε) (hx : 0 < x) (ht : 0 < t) :
    (1 / (2 * π * x ^ ε)) *
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        ((t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
    (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
      (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re := by
  set w : ℂ := ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I
  set s : ℂ := -(ε : ℂ) + (t : ℂ) * I
  have hw : 1 < w.re := by simp [w, hε0]
  obtain ⟨hzeta, hsum⟩ := sq_zeta_eq hw
  have hsum_all : Summable (fun n : ℕ =>
      mainKernel ε t * ((n.divisors.card : ℂ) / (n : ℂ) ^ w) * (x : ℂ) ^ s) :=
    (hsum.mul_left (mainKernel ε t)).mul_right ((x : ℂ) ^ s)
  have hrhs : mainKernel ε t * riemannZeta w ^ 2 * (x : ℂ) ^ s =
      ∑' n : ℕ, mainKernel ε t * ((n.divisors.card : ℂ) / (n : ℂ) ^ w) * (x : ℂ) ^ s := by
    rw [← hzeta, ← tsum_mul_left, ← tsum_mul_right]
  rw [hrhs, Complex.re_tsum hsum_all, ← tsum_mul_left]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ k =>
    set m : ℕ := k + 1
    have hm0 : (0 : ℝ) < (m : ℝ) := by positivity
    have hmc : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hmw : ((m : ℂ) ^ w)⁻¹ =
        ((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) := by
      have hlogm : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hm0.le]
      rw [cpow_def_of_ne_zero hmc, ← Complex.exp_neg, hlogm]
      have hexp : -((Real.log (m : ℝ) : ℂ) * w) =
          (((-(1 + ε) * Real.log (m : ℝ) : ℝ) : ℂ)) +
            I * ((t * Real.log (m : ℝ) : ℝ) : ℂ) := by
        simp only [w]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
      congr 2
      rw [mul_comm (-(1 + ε)), ← Real.rpow_def_of_pos hm0, Real.rpow_neg hm0.le]
    have hxs : (x : ℂ) ^ s =
        (((x ^ ε)⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log x : ℝ) : ℂ)) := by
      rw [cpow_def_of_ne_zero hxc]
      have hexp : Complex.log (x : ℂ) * s =
          (((-ε * Real.log x : ℝ) : ℂ)) + I * ((t * Real.log x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log hx.le]
        simp only [s]
        push_cast
        ring
      rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
      congr 2
      rw [mul_comm (-ε), ← Real.rpow_def_of_pos hx, Real.rpow_neg hx.le]
    have hlog_sum :
        Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) + Real.log (m : ℝ) + Real.log x =
          Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) := by
      rw [← Real.log_mul (by positivity) hm0.ne', ← Real.log_mul (by positivity) hx.ne']
      congr 1
      ring
    have hprod :
        mainKernel ε t * ((m.divisors.card : ℂ) / (m : ℂ) ^ w) * (x : ℂ) ^ s =
        (((1 / (2 * π * x ^ ε)) * (((m.divisors.card : ℝ) / (m : ℝ) ^ (1 + ε)) *
          (t / (2 * π)) ^ (2 * ε)) : ℝ) : ℂ) *
        cexp (((t * Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) : ℝ) : ℂ) * I) := by
      rw [div_eq_mul_inv, hmw, hxs]
      simp only [mainKernel]
      have hexp_mul :
          cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
            cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
            cexp (I * ((t * Real.log x : ℝ) : ℂ)) =
          cexp (((t * Real.log (4 * π ^ 2 * Real.exp 2 * (m : ℝ) * x / t ^ 2) : ℝ) : ℂ) * I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [← hlog_sum]
        push_cast
        ring
      calc (1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) *
            cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
            ((m.divisors.card : ℂ) * (((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) *
              cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)))) *
            ((((x ^ ε)⁻¹ : ℝ) : ℂ) * cexp (I * ((t * Real.log x : ℝ) : ℂ)))
          = ((1 / (2 * π : ℂ)) * (((t / (2 * π)) ^ (2 * ε) : ℝ) : ℂ) * (m.divisors.card : ℂ) *
              ((((m : ℝ) ^ (1 + ε))⁻¹ : ℝ) : ℂ) * (((x ^ ε)⁻¹ : ℝ) : ℂ)) *
            (cexp (I * ((t * Real.log (4 * π ^ 2 * Real.exp 2 / t ^ 2) : ℝ) : ℂ)) *
              cexp (I * ((t * Real.log (m : ℝ) : ℝ) : ℂ)) *
              cexp (I * ((t * Real.log x : ℝ) : ℂ))) := by ring
        _ = _ := by
            rw [hexp_mul]
            congr 1
            push_cast
            ring
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring

/-- Interchange of `∑'` and `∫` in the oscillatory series term of `H2`. -/
lemma tsum_integral_eq_integral_mainKernel {ε x T : ℝ} (hε0 : 0 < ε) (hx : 0 < x) (hT : 1 ≤ T) :
    (1 / (2 * π ^ 2 * x ^ ε)) *
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (∫ t in (1 : ℝ)..T, (t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
    (1 / π) * ∫ t in (1 : ℝ)..T,
      (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re := by
  let F : ℕ → ℝ → ℝ := fun n t =>
    ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
      ((t / (2 * π)) ^ (2 * ε) *
        Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hF_bound : ∀ (n : ℕ) {t : ℝ}, t ∈ Ioc (1 : ℝ) T →
      ‖F n t‖ ≤ ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) := by
    intro n t ht
    have ht0 : 0 < t := by linarith [ht.1]
    simp only [F, Real.norm_eq_abs, abs_mul]
    have h1 : |(n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)| =
        (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε) :=
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have h2 : |(t / (2 * π)) ^ (2 * ε)| = (t / (2 * π)) ^ (2 * ε) :=
      abs_of_nonneg (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _)
    rw [h1, h2]
    have h3 : (t / (2 * π)) ^ (2 * ε) *
        |Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2))| ≤
        (T / (2 * π)) ^ (2 * ε) := by
      calc (t / (2 * π)) ^ (2 * ε) *
            |Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2))|
          ≤ (t / (2 * π)) ^ (2 * ε) * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
              (Real.rpow_nonneg (div_nonneg ht0.le h2π.le) _)
        _ = (t / (2 * π)) ^ (2 * ε) := mul_one _
        _ ≤ (T / (2 * π)) ^ (2 * ε) :=
            Real.rpow_le_rpow (div_nonneg ht0.le h2π.le)
              (div_le_div_of_nonneg_right ht.2 h2π.le) (by linarith)
    exact mul_le_mul_of_nonneg_left h3
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hF_cont : ∀ n : ℕ, ContinuousOn (F n) (Icc 1 T) := by
    intro n
    cases n with
    | zero =>
      have h0 : F 0 = fun _ => 0 := by funext t; simp [F]
      rw [h0]
      exact continuousOn_const
    | succ k =>
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul ?_ ?_)
      · refine ContinuousOn.rpow_const (continuousOn_id.div_const _) (fun t ht => Or.inl ?_)
        have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos ht0 h2π).ne'
      · refine Real.continuous_cos.comp_continuousOn (continuousOn_id.mul ?_)
        refine ContinuousOn.log ?_ (fun t ht => ?_)
        · exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => by
            have ht0 : 0 < t := by linarith [ht.1]
            positivity)
        · have ht0 : 0 < t := by linarith [ht.1]
          have hm0 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          exact (div_pos (by positivity) (by positivity)).ne'
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioc 1 T) volume :=
    fun n => (hF_cont n).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnorm_sum : Summable (fun n : ℕ => ∫ t in Ioc (1 : ℝ) T, ‖F n t‖) := by
    have hdom : Summable (fun n : ℕ =>
        ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) * (T - 1)) :=
      ((summable_divisor_real (by linarith)).mul_right _).mul_right _
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_) hdom
    have hle : ∫ t in Ioc (1 : ℝ) T, ‖F n t‖ ≤
        ∫ _t in Ioc (1 : ℝ) T,
          ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) * (T / (2 * π)) ^ (2 * ε) := by
      refine setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
        measurableSet_Ioc (fun t ht => hF_bound n ht)
    refine hle.trans (le_of_eq ?_)
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hT, mul_comm]
  have hswap :
      (∑' n : ℕ, ∫ t in Ioc (1 : ℝ) T, F n t) = ∫ t in Ioc (1 : ℝ) T, ∑' n : ℕ, F n t :=
    (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hnorm_sum).tsum_eq
  have hpull :
      (∑' n : ℕ, ((n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)) *
        (∫ t in (1 : ℝ)..T, (t / (2 * π)) ^ (2 * ε) *
          Real.cos (t * Real.log (4 * π ^ 2 * Real.exp 2 * (n : ℝ) * x / t ^ 2)))) =
      ∫ t in Ioc (1 : ℝ) T, ∑' n : ℕ, F n t := by
    rw [← hswap]
    congr 1
    funext n
    rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT]
  rw [hpull, intervalIntegral.integral_of_le hT]
  have hcoeff : (1 / (2 * π ^ 2 * x ^ ε)) = (1 / π) * (1 / (2 * π * x ^ ε)) := by ring
  rw [hcoeff, mul_assoc, ← MeasureTheory.integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
  exact main_series_pointwise hε0 hx (by linarith [ht.1])

lemma continuousOn_zeta_integrand {ε x T : ℝ} (hx : 0 < x) :
    ContinuousOn
      (fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I) /
          (-(ε : ℂ) + (t : ℂ) * I)).re)
      (Icc 1 T) := by
  have hs_cont : Continuous (fun t : ℝ => -(ε : ℂ) + (t : ℂ) * I) := by fun_prop
  refine Complex.continuous_re.comp_continuousOn ?_
  refine ContinuousOn.div ?_ hs_cont.continuousOn (fun t ht => ?_)
  · refine ContinuousOn.mul ?_ ?_
    · refine ContinuousOn.pow (fun t ht => ?_) 2
      have hs1 : -(ε : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h
        have := congrArg Complex.im h
        simp at this
        linarith [ht.1]
      exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => -(ε : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hs1).continuousAt hs_cont.continuousAt).continuousWithinAt
    · exact (continuous_const.cpow hs_cont (fun _ => Or.inl (by simpa using hx))).continuousOn
  · intro h
    have := congrArg Complex.im h
    simp at this
    linarith [ht.1]

lemma continuousOn_mainKernel_integrand {ε x T : ℝ} (hε0 : 0 < ε) (hx : 0 < x) :
    ContinuousOn
      (fun t : ℝ =>
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * I)).re)
      (Icc 1 T) := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hw_cont : Continuous (fun t : ℝ => ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I) := by fun_prop
  have hs_cont : Continuous (fun t : ℝ => -(ε : ℂ) + (t : ℂ) * I) := by fun_prop
  refine Complex.continuous_re.comp_continuousOn ?_
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
  · unfold mainKernel
    refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
    · refine Complex.continuous_ofReal.comp_continuousOn ?_
      refine ContinuousOn.rpow_const (continuousOn_id.div_const _) (fun t ht => Or.inl ?_)
      have ht0 : 0 < t := by linarith [ht.1]
      exact (div_pos ht0 h2π).ne'
    · refine Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn ?_))
      refine continuousOn_id.mul (ContinuousOn.log ?_ (fun t ht => ?_))
      · exact continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => by
          have ht0 : 0 < t := by linarith [ht.1]
          positivity)
      · have ht0 : 0 < t := by linarith [ht.1]
        exact (div_pos (by positivity) (by positivity)).ne'
  · refine ContinuousOn.pow (fun t ht => ?_) 2
    have hw1 : ((1 + ε : ℝ) : ℂ) - (t : ℂ) * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    exact (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => ((1 + ε : ℝ) : ℂ) - (u : ℂ) * I)
      (differentiableAt_riemannZeta hw1).continuousAt hw_cont.continuousAt).continuousWithinAt
  · exact (continuous_const.cpow hs_cont (fun _ => Or.inl (by simpa using hx))).continuousOn

lemma T_ge_one {x : ℝ} (hx : 1 ≤ x) :
    1 ≤ 2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := by
  have hinner : (1 / 2 : ℝ) ≤ ((⌊√x⌋₊ : ℝ) + 1 / 2) * x := by
    have h0 : (0 : ℝ) ≤ (⌊√x⌋₊ : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsq : 1 / 2 ≤ √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := by
    calc (1 / 2 : ℝ) = √(1 / 4) := by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) := Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.pi_gt_three]

lemma T_le_ten_rpow {x : ℝ} (hx : 1 ≤ x) :
    2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x) ≤ 10 * x ^ ((3 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have hsq1 : 1 ≤ √x := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx
  have hfl : (⌊√x⌋₊ : ℝ) ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hinner : ((⌊√x⌋₊ : ℝ) + 1 / 2) * x ≤ 2 * (√x * x) := by nlinarith
  have hprod : √x * x = x ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hx0.ne']
    norm_num
  have hsqrt_prod : √(2 * (√x * x)) = √2 * x ^ ((3 : ℝ) / 4) := by
    rw [hprod, Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (x ^ ((3 : ℝ) / 2)),
      ← Real.rpow_mul hx0.le]
    norm_num
  have hsqrt2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2π : 2 * π * √2 ≤ 10 := by
    nlinarith [Real.pi_lt_d2, Real.sqrt_nonneg 2]
  calc 2 * π * √(((⌊√x⌋₊ : ℝ) + 1 / 2) * x)
      ≤ 2 * π * √(2 * (√x * x)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
    _ = (2 * π * √2) * x ^ ((3 : ℝ) / 4) := by rw [hsqrt_prod]; ring
    _ ≤ 10 * x ^ ((3 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right h2π (Real.rpow_nonneg hx0.le _)

end

end DirichletDivisorH2

theorem OMA.solution : OMA.R_DirichletDivisorProblem_dirichlet_divisor_problem_R1_H1_R1.H2 := by
  intro ε hε0 hε8
  open DirichletDivisorH2 in
  let S : ℝ := ∑' n : ℕ, (n.divisors.card : ℝ) / (n : ℝ) ^ (1 + ε)
  have hS0 : 0 ≤ S := tsum_nonneg fun n =>
    div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C : ℝ := (1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (10 / (2 * ε))
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun x hx => ?_⟩⟩
  have hx0 : 0 < x := by linarith
  set T : ℝ := 2 * Real.pi * Real.sqrt (((⌊Real.sqrt x⌋₊ : ℝ) + 1 / 2) * x)
  have hT1 : 1 ≤ T := T_ge_one hx
  have hT10 : T ≤ 10 * x ^ ((3 : ℝ) / 4) := T_le_ten_rpow hx
  rw [tsum_integral_eq_integral_mainKernel hε0 hx0 hT1]
  have hsub_int :
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..T,
          (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) -
      (1 / Real.pi) *
        (∫ t in (1 : ℝ)..T,
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) =
      (1 / Real.pi) *
        ∫ t in (1 : ℝ)..T,
          ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((continuousOn_zeta_integrand hx0).intervalIntegrable_of_Icc hT1)
      ((continuousOn_mainKernel_integrand hε0 hx0).intervalIntegrable_of_Icc hT1)]
  rw [hsub_int, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  have hdiff_cont : ContinuousOn
      (fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)
      (Set.Icc 1 T) :=
    (continuousOn_zeta_integrand hx0).sub (continuousOn_mainKernel_integrand hε0 hx0)
  have hpt : ∀ t ∈ Set.Icc (1 : ℝ) T,
      |(riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
        (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
      (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re| ≤
      ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by
    intro t ht
    have hs_im : (-(ε : ℂ) + (t : ℂ) * Complex.I).im ≠ 0 := by simp; linarith [ht.1]
    have h1s : 1 - (-(ε : ℂ) + (t : ℂ) * Complex.I) = ((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I := by
      push_cast; ring
    have hfe : riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) =
        chi (-(ε : ℂ) + (t : ℂ) * Complex.I) *
          riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) := by
      rw [zeta_eq_chi_mul hs_im, h1s]
    have halg :
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re =
        ((chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
          mainKernel ε t) *
          riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re := by
      rw [← Complex.sub_re, hfe, mul_pow]
      congr 1
      ring
    rw [halg]
    have hre_le := Complex.abs_re_le_norm
      ((chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
        mainKernel ε t) *
        riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
        (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I))
    have hxn : ‖(x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)‖ = x ^ (-ε) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp
    refine hre_le.trans ?_
    rw [norm_mul, norm_mul, hxn]
    have hst := norm_chi_sq_div_sub_mainKernel_le hε0 hε8 ht.1
    have hzt : ‖riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2‖ ≤ S :=
      norm_zeta_sq_le (by linarith)
    have ht0 : 0 < t := by linarith [ht.1]
    calc ‖chi (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 / (-(ε : ℂ) + (t : ℂ) * Complex.I) -
            mainKernel ε t‖ *
          ‖riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2‖ * x ^ (-ε)
        ≤ ((96 * Real.exp 12 + 7) * t ^ (2 * ε - 1)) * S * x ^ (-ε) := by
          gcongr
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by ring
  have hrpow_cont : ContinuousOn (fun t : ℝ => t ^ (2 * ε - 1)) (Set.Icc 1 T) :=
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (by linarith [ht.1]))
  have hint_bound :
      |∫ t in (1 : ℝ)..T,
        ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)| ≤
      ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε)) := by
    have hni := intervalIntegral.norm_integral_le_integral_norm (μ := MeasureTheory.volume)
      (f := fun t : ℝ =>
        (riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
          (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
        (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
          (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re) hT1
    calc |∫ t in (1 : ℝ)..T,
            ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
            (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)|
        ≤ ∫ t in (1 : ℝ)..T,
            |(riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
              (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
            (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
              (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re| := by
          simpa only [Real.norm_eq_abs] using hni
      _ ≤ ∫ t in (1 : ℝ)..T, ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * t ^ (2 * ε - 1) := by
          refine intervalIntegral.integral_mono_on hT1
            (hdiff_cont.abs.intervalIntegrable_of_Icc hT1)
            ((hrpow_cont.const_mul _).intervalIntegrable_of_Icc hT1) hpt
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * ∫ t in (1 : ℝ)..T, t ^ (2 * ε - 1) :=
          intervalIntegral.integral_const_mul _ _
      _ = ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) *
            ((T ^ (2 * ε - 1 + 1) - (1 : ℝ) ^ (2 * ε - 1 + 1)) / (2 * ε - 1 + 1)) := by
          rw [integral_rpow (Or.inl (by linarith))]
      _ ≤ ((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε)) := by
          have hsub1 : (T ^ (2 * ε - 1 + 1) - (1 : ℝ) ^ (2 * ε - 1 + 1)) / (2 * ε - 1 + 1) ≤
              T ^ (2 * ε) / (2 * ε) := by
            have he : 2 * ε - 1 + 1 = 2 * ε := by ring
            rw [he, Real.one_rpow]
            exact div_le_div_of_nonneg_right (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left hsub1 (by positivity)
  have hT_pow : x ^ (-ε) * T ^ (2 * ε) ≤ 10 * x ^ ((1 : ℝ) / 4 + ε) := by
    have h1 : T ^ (2 * ε) ≤ (10 * x ^ ((3 : ℝ) / 4)) ^ (2 * ε) :=
      Real.rpow_le_rpow (by linarith) hT10 (by linarith)
    have h2 : (10 * x ^ ((3 : ℝ) / 4)) ^ (2 * ε) = 10 ^ (2 * ε) * x ^ ((3 : ℝ) / 2 * ε) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul hx0.le]
      congr 2; ring
    have h10 : (10 : ℝ) ^ (2 * ε) ≤ 10 := by
      calc (10 : ℝ) ^ (2 * ε) ≤ (10 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 10 := Real.rpow_one 10
    have h3 : x ^ (-ε) * x ^ ((3 : ℝ) / 2 * ε) = x ^ (ε / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    have h4 : x ^ (ε / 2) ≤ x ^ ((1 : ℝ) / 4 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    calc x ^ (-ε) * T ^ (2 * ε)
        ≤ x ^ (-ε) * (10 ^ (2 * ε) * x ^ ((3 : ℝ) / 2 * ε)) :=
          mul_le_mul_of_nonneg_left (h1.trans_eq h2) (Real.rpow_nonneg hx0.le _)
      _ = 10 ^ (2 * ε) * (x ^ (-ε) * x ^ ((3 : ℝ) / 2 * ε)) := by ring
      _ = 10 ^ (2 * ε) * x ^ (ε / 2) := by rw [h3]
      _ ≤ 10 * x ^ ((1 : ℝ) / 4 + ε) :=
          mul_le_mul h10 h4 (Real.rpow_nonneg hx0.le _) (by norm_num)
  calc (1 / Real.pi) *
        |∫ t in (1 : ℝ)..T,
          ((riemannZeta (-(ε : ℂ) + (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I) /
            (-(ε : ℂ) + (t : ℂ) * Complex.I)).re -
          (mainKernel ε t * riemannZeta (((1 + ε : ℝ) : ℂ) - (t : ℂ) * Complex.I) ^ 2 *
            (x : ℂ) ^ (-(ε : ℂ) + (t : ℂ) * Complex.I)).re)|
      ≤ (1 / Real.pi) * (((96 * Real.exp 12 + 7) * S * x ^ (-ε)) * (T ^ (2 * ε) / (2 * ε))) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = ((1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (1 / (2 * ε))) * (x ^ (-ε) * T ^ (2 * ε)) := by
        ring
    _ ≤ ((1 / Real.pi) * (96 * Real.exp 12 + 7) * S * (1 / (2 * ε))) *
          (10 * x ^ ((1 : ℝ) / 4 + ε)) :=
        mul_le_mul_of_nonneg_left hT_pow (by positivity)
    _ = C * x ^ ((1 : ℝ) / 4 + ε) := by
        dsimp only [C]; ring
