import OMAReductions.R_oeis_a354246_R1
import Mathlib

/-!
# Fixed-argument Fejér estimates for A354246

The even generating function factors into an analytic factor and the
Laguerre generating function. The analytic factor is positive at one and
its coefficients have a summable first moment.

The Bessel integral represents the Laguerre coefficients as gamma averages.
A quadratic substitution and comparison with a complex Gaussian give the
leading Bessel oscillation. The gamma moments control its linearization in
L². The centered gamma transform then gives the coefficient and first
difference limits.
-/

-- Credit: @jknollm

/-!
# Laguerre coefficients and the sign changes of A354246

With `z = 2*x/π` and `t = z^2`, the even generating function has the
form `H(t) * exp(-2*t/(1-t))/(1-t)`. Near `z=1`, the singular
terms in the logarithm of `H` cancel because
`-z/(1-z) + 2*z^2/(1-z^2) = -z/(1+z)`. Evenness gives the
same cancellation at `z=-1`. Thus `H` is analytic for `|t| < 9` and
`H(1) = 4 * exp(-1/2) / π`. Its Taylor coefficients have an absolutely
summable first moment.

The Laguerre generating function supplies the convolution in the first
hypothesis. The second hypothesis is the fixed-argument Fejér estimate at
2 (DLMF 18.15.14), for the ordinary Laguerre coefficients and their first
differences. The first difference at index `n ≥ 1` is
`L_n^(-1)(2) = -(2/n)*L_(n-1)^(1)(2)`.
-/


namespace OMA.A354246ConvolutionTransfer

open OMA.S_oeis_a354246

open Filter Topology

private noncomputable def weight (β : ℝ) (n : ℕ) : ℝ := ((n:ℝ)+2)^β

private theorem div_shift_limit (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2)) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hd : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := ((tendsto_const_nhds (x := (k:ℝ))).div_atTop hd).const_add 1
  rw [add_zero] at h
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add]
  field_simp
  ring

private theorem scaled_bound {β C : ℝ} {f u : ℕ → ℝ}
    (hf : ∀ n, |f n| ≤ C)
    (hlim : Tendsto (fun n => weight β n * u n - f n) atTop (𝓝 0)) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ n, |f n| ≤ M) ∧ ∀ n, |weight β n * u n| ≤ M := by
  have habs : Tendsto (fun n => |weight β n*u n-f n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_abs.tendsto (0:ℝ)).comp hlim
  obtain ⟨N,hN⟩ := eventually_atTop.mp (habs.eventually_lt_const (by norm_num : (0:ℝ)<1))
  let S := ∑ j ∈ Finset.range N, |weight β j * u j|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hf 0)
  refine ⟨C+1+S, by linarith, fun n => (hf n).trans (by linarith), ?_⟩
  intro n
  by_cases hn : N ≤ n
  · have hsmall := hN n hn
    calc
      |weight β n * u n| = |(weight β n * u n - f n) + f n| := by ring_nf
      _ ≤ |weight β n*u n-f n| + |f n| := abs_add_le _ _
      _ ≤ C+1+S := by linarith [hf n]
  · have hS' : |weight β n*u n| ≤ S := by
      exact Finset.single_le_sum (f := fun j : ℕ => |weight β j * u j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : n < N))
    linarith

private theorem scale_product {β : ℝ} (n k : ℕ) :
    weight β n =
      (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β * weight β (n-k) := by
  have hd : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  unfold weight
  rw [← Real.mul_rpow (by positivity) hd.le, div_mul_cancel₀ _ hd.ne']

private theorem scale_upper {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) {n k : ℕ}
    (hk : k ≤ n) : (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β ≤ (k:ℝ)+1 := by
  have hk' : (n:ℝ) = ((n-k:ℕ):ℝ)+k := by rw [Nat.cast_sub hk]; ring
  have hden : 0 < ((n-k:ℕ):ℝ)+2 := by positivity
  have hnon : 0 ≤ (k:ℝ)*((n-k:ℕ):ℝ) := by positivity
  have hdiv : ((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2) ≤ (k:ℝ)+1 := by
    rw [div_le_iff₀ hden, hk']
    nlinarith
  exact (Real.rpow_le_rpow (by positivity) hdiv hβ).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k] : 1 ≤ (k:ℝ)+1) hβ')

theorem convolution_tendsto {β C : ℝ} {f u h : ℕ → ℝ}
    (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hf : ∀ n, |f n| ≤ C)
    (hslow : ∀ k, Tendsto (fun n : ℕ => f (n-k)-f n) atTop (𝓝 0))
    (hlim : Tendsto (fun n => weight β n*u n-f n) atTop (𝓝 0))
    (hs : Summable (fun k : ℕ => |h k| * ((k:ℝ)+1))) :
    Tendsto (fun n : ℕ =>
      weight β n * (∑ k ∈ Finset.range (n+1), h k * u (n-k)) - (∑' k, h k) * f n)
      atTop (𝓝 0) := by
  obtain ⟨M,hM,hfb,hub⟩ := scaled_bound hf hlim
  let term (n k : ℕ) : ℝ := if k ≤ n then weight β n*u (n-k) else 0
  have hterm (k : ℕ) : Tendsto (fun n => term n k - f n) atTop (𝓝 0) := by
    let R (n : ℕ) := (((n:ℝ)+2) / (((n-k:ℕ):ℝ)+2))^β
    have hr : Tendsto R atTop (𝓝 1) := by
      simpa [R, Function.comp_def] using (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp
        (div_shift_limit k)
    have he := hlim.comp (tendsto_sub_atTop_nat k)
    have h₁ : Tendsto (fun n : ℕ => R n * (weight β (n-k)*u (n-k)-f (n-k)))
        atTop (𝓝 0) := by simpa [Function.comp_def] using hr.mul he
    have hm : Tendsto (fun n => |R n-1| * M) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => R n-1) atTop (𝓝 0) := by
        simpa using hr.sub (tendsto_const_nhds (x := (1:ℝ)))
      simpa [Function.comp_def] using ((continuous_abs.tendsto (0:ℝ)).comp h0).mul (tendsto_const_nhds (x := M))
    have h₂ : Tendsto (fun n : ℕ => (R n-1)*f (n-k)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ hm
      intro n
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
    have ht := (h₁.add h₂).add (hslow k)
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    simp only [term, if_pos hn]
    rw [scale_product (β := β) n k]
    change _ = R n * weight β (n-k) * u (n-k) - f n
    ring
  have h_bound (n k : ℕ) : |term n k - f n| ≤ ((k:ℝ)+1)*(2*M) := by
    have h1 : |term n k| ≤ ((k:ℝ)+1)*M := by
      by_cases hk : k ≤ n
      · simp only [term, if_pos hk]
        rw [scale_product (β := β) n k, mul_assoc, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (scale_upper hβ hβ' hk) (hub _) (abs_nonneg _) (by positivity)
      · simp only [term, if_neg hk, abs_zero]
        exact mul_nonneg (by positivity) hM
    have hkM : 0 ≤ (k:ℝ) * M := mul_nonneg (Nat.cast_nonneg _) hM
    calc
      |term n k - f n| ≤ |term n k| + |f n| := by simpa [sub_eq_add_neg] using abs_add_le (term n k) (-f n)
      _ ≤ ((k:ℝ)+1)*M + M := add_le_add h1 (hfb n)
      _ ≤ _ := by nlinarith
  have H : Tendsto (fun n => ∑' k, h k * (term n k - f n)) atTop (𝓝 0) := by
    have H' := tendsto_tsum_of_dominated_convergence
      (f := fun n k => h k * (term n k-f n)) (g := fun _ => (0:ℝ)) (hs.mul_right (2*M))
      (fun k => by simpa using (tendsto_const_nhds (x := h k)).mul (hterm k))
      (Eventually.of_forall (fun n k => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h_bound n k) (abs_nonneg _)))
    simpa using H'
  have hh : Summable h := by
    refine hs.of_norm_bounded fun k => ?_
    rw [Real.norm_eq_abs]
    have h0 : 0 ≤ |h k| * (k:ℝ) := by positivity
    nlinarith
  refine H.congr fun n => ?_
  have hzero (k : ℕ) (hk : k ∉ Finset.range (n+1)) : h k * term n k = 0 := by
    simp [term, show ¬ k ≤ n by simpa [Finset.mem_range] using hk]
  have hh' : Summable (fun k : ℕ => h k * term n k) :=
    summable_of_ne_finset_zero (s := Finset.range (n+1)) hzero
  simp_rw [mul_sub]
  rw [hh'.tsum_sub (hh.mul_right (f n)), tsum_mul_right, tsum_eq_sum hzero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp [term, hk']
  ring

open Filter Topology Real

private noncomputable def phase (n : ℕ) : ℝ := √(8*((n:ℝ)+2)) + π/4 - π/2

theorem phase_shift (k : ℕ) :
    Tendsto (fun n : ℕ => phase (n-k) - phase n) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have hs : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2))) atTop atTop := by
    have hc : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using tendsto_sqrt_atTop.comp (hc.const_mul_atTop (by norm_num : (0:ℝ)<8))
  have hden : Tendsto (fun n : ℕ => √(8*((n:ℝ)+2)) + √(8*((n:ℝ)+k+2))) atTop atTop := by
    apply tendsto_atTop_mono _ hs
    intro n
    exact le_add_of_nonneg_right (sqrt_nonneg _)
  have h := (tendsto_const_nhds (x := -8*(k:ℝ))).div_atTop hden
  refine h.congr (fun n => ?_)
  simp only [Nat.add_sub_cancel, Nat.cast_add, phase]
  let r : ℝ := √(8*((n:ℝ)+2))
  let s : ℝ := √(8*((n:ℝ)+k+2))
  change -8*(k:ℝ)/(r+s) = (r+π/4-π/2) - (s+π/4-π/2)
  have hr : 0 < r := sqrt_pos.2 (by positivity)
  have hs' : 0 ≤ s := sqrt_nonneg _
  have hr2 : r^2 = 8*((n:ℝ)+2) := sq_sqrt (by positivity)
  have hs2 : s^2 = 8*((n:ℝ)+k+2) := sq_sqrt (by positivity)
  apply (div_eq_iff (show r+s ≠ 0 by linarith)).2
  nlinarith

theorem phase_cos_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*cos (phase (n-k)) - c*cos (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_cos_sub_cos_le _ _) (abs_nonneg _)

theorem phase_sin_shift (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c*sin (phase (n-k)) - c*sin (phase n)) atTop (𝓝 0) := by
  have hl : Tendsto (fun n : ℕ => |c| * |phase (n-k)-phase n|) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_const_nhds (x := |c|)).mul ((continuous_abs.tendsto (0:ℝ)).comp (phase_shift k))
  refine squeeze_zero_norm (fun n => ?_) hl
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) (abs_nonneg _)

private noncomputable def laguerreZero (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * (-2:ℝ)^j / (j.factorial:ℝ)

private noncomputable def firstDiff (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | n+1 => u (n+1) - u n

private noncomputable def coeff (n : ℕ) : ℝ :=
  A (n+1) * ((π/2)^(2*n) / ((2*n).factorial:ℝ))

private theorem convolution_firstDiff (h u : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n+1+1), h k * firstDiff u (n+1-k)) =
      (∑ k ∈ Finset.range (n+1+1), h k * u (n+1-k)) -
        (∑ k ∈ Finset.range (n+1), h k * u (n-k)) := by
  rw [Finset.sum_range_succ (fun k => h k * firstDiff u (n+1-k)) (n+1),
    Finset.sum_range_succ (fun k => h k * u (n+1-k)) (n+1)]
  have hEq : (∑ k ∈ Finset.range (n+1), h k * firstDiff u (n+1-k)) =
      ∑ k ∈ Finset.range (n+1), (h k * u (n+1-k) - h k * u (n-k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hsub : n+1-k=(n-k)+1 := by have := Finset.mem_range.mp hk; omega
    rw [hsub, firstDiff, mul_sub]
  rw [hEq, Finset.sum_sub_distrib, Nat.sub_self, firstDiff]
  ring

/-- Convolution with the Taylor coefficients of the analytic factor. -/
def H1 : Prop :=
  ∃ h : ℕ → ℝ, Summable (fun k : ℕ => |h k| * ((k:ℝ)+1)) ∧ 0 < ∑' k, h k ∧
    ∀ n : ℕ, coeff n = ∑ k ∈ Finset.range (n+1), h k * laguerreZero (n-k)

/-- The fixed-argument Laguerre estimates for the phase and its first difference. -/
def H2 : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    Tendsto (fun n : ℕ => weight (1/4) n * laguerreZero n - c*cos (phase n)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n + d*sin (phase n)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a354246_R1.H2 := by
  rintro ⟨h,hs,hpos,hcoeff⟩ ⟨c,d,hc,hd,hl0,hl1⟩
  have hbound0 (n : ℕ) : |c*cos (phase n)| ≤ c := by
    rw [abs_mul, abs_of_nonneg hc.le]
    simpa using mul_le_mul_of_nonneg_left (abs_cos_le_one (phase n)) hc.le
  have hbound1 (n : ℕ) : |-d*sin (phase n)| ≤ d := by
    rw [abs_mul, abs_neg, abs_of_nonneg hd.le]
    simpa using mul_le_mul_of_nonneg_left (abs_sin_le_one (phase n)) hd.le
  have h0 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤1/4)
    (by norm_num : (1/4:ℝ)≤1) hbound0 (phase_cos_shift c) hl0 hs
  have hl1' : Tendsto (fun n : ℕ => weight (3/4) n * firstDiff laguerreZero n - (-d)*sin (phase n))
      atTop (𝓝 0) := by simpa only [neg_mul, sub_neg_eq_add] using hl1
  have h1 := convolution_tendsto (h := h) (by norm_num : (0:ℝ)≤3/4)
    (by norm_num : (3/4:ℝ)≤1) hbound1 (phase_sin_shift (-d)) hl1' hs
  unfold OMA.R_oeis_a354246_R1.H2
  dsimp only
  refine ⟨(∑' k, h k)*c, (∑' k, h k)*d, mul_pos hpos hc, mul_pos hpos hd, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat 2).mp
    refine h0.congr (fun n => ?_)
    rw [← hcoeff, weight, coeff, phase, mul_assoc]
    simp [Nat.cast_add, show n+2-1=n+1 by omega]
  · apply (tendsto_add_atTop_iff_nat 2).mp
    apply h1.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : n-1+1=n := by omega
    have hdiff := convolution_firstDiff h laguerreZero (n-1)
    rw [hn'] at hdiff
    have hprev := hcoeff (n-1)
    rw [hn'] at hprev
    rw [hdiff, ← hcoeff n, ← hprev, coeff, coeff, weight, phase]
    simp [Nat.cast_add,show n+2-1=n+1 by omega,show n+1-1=n by omega,
      show n+1-2=n-1 by omega, show n-1+1=n by omega] <;> ring

end OMA.A354246ConvolutionTransfer

/-! The analytic factor obtained by cancelling the first two cosine zeros. -/

namespace OMA.FejerAnalyticFactor
open Filter Topology
open scoped ComplexConjugate NNReal ENNReal

private noncomputable def removeRoots (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dslope (dslope f 1) (-1) z

private theorem removeRoots_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (removeRoots f) := by
  rw [← differentiableOn_univ]
  unfold removeRoots
  have hi := (Complex.differentiableOn_dslope (c := (1:ℂ)) Filter.univ_mem).mpr hf.differentiableOn
  exact ((Complex.differentiableOn_dslope (c := (-1:ℂ)) Filter.univ_mem).mpr hi).neg

private theorem first_slope_neg_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) :
    dslope f 1 (-1) = 0 := by
  rw [dslope_of_ne _ (by norm_num : (-1:ℂ)≠1), slope_def_field, h₁, h₂]
  simp

private theorem mul_removeRoots_eq {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) (z : ℂ) :
    removeRoots f z * (1-z^2) = f z := by
  by_cases hz : z = 1
  · simp [hz,h₁]
  by_cases hm : z = -1
  · simp [hm,h₂]
  rw [removeRoots, dslope_of_ne _ hm, slope_def_field, first_slope_neg_one h₁ h₂,
    dslope_of_ne _ hz, slope_def_field, h₁, sub_zero, sub_zero]
  field_simp [sub_ne_zero.mpr hz, sub_ne_zero.mpr hm]
  ring

private theorem removeRoots_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0) :
    removeRoots f 1 = -deriv f 1/2 := by
  rw [removeRoots, dslope_of_ne _ (by norm_num : (1:ℂ)≠-1), slope_def_field,
    dslope_same, first_slope_neg_one h₁ h₂]
  norm_num only [sub_zero, sub_neg_eq_add, one_add_one_eq_two]
  ring

private theorem removeRoots_neg_one {f : ℂ → ℂ} (h₁ : f 1 = 0) (h₂ : f (-1) = 0)
    {v : ℂ} (hv : HasDerivAt f v (-1)) :
    removeRoots f (-1) = v/2 := by
  have hloc : dslope f 1 =ᶠ[𝓝 (-1)] fun z => f z/(z-1) := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1:ℂ)≠1)] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, h₁, sub_zero]
  have hD : HasDerivAt (fun z : ℂ => f z/(z-1)) (-v/2) (-1) := by
    convert hv.div ((hasDerivAt_id (-1:ℂ)).sub_const 1) (by norm_num) using 1
    all_goals try rfl
    rw [h₂]
    norm_num [id]
    ring
  rw [removeRoots, dslope_same, (hD.congr_of_eventuallyEq hloc).deriv]
  ring

private noncomputable def R : ℂ := (Real.pi:ℂ)/2
private noncomputable def rescaledCos (z : ℂ) : ℂ := Complex.cos (R*z)
private noncomputable def P : ℂ → ℂ := removeRoots rescaledCos

private theorem R_ne_zero : R ≠ 0 := by
  unfold R
  have h : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero h (by norm_num)

private theorem rescaledCos_one : rescaledCos 1 = 0 := by simp [rescaledCos,R]
private theorem rescaledCos_neg_one : rescaledCos (-1) = 0 := by simp [rescaledCos,R]

private theorem rescaledCos_derivative (z : ℂ) :
    HasDerivAt rescaledCos (-(Complex.sin (R*z))*R) z := by
  change HasDerivAt (Complex.cos ∘ fun w : ℂ => R*w) (-(Complex.sin (R*z))*R) z
  simpa only [mul_one] using (Complex.hasDerivAt_cos (R*z)).comp z
    ((hasDerivAt_id z).const_mul R)

private theorem P_differentiable : Differentiable ℂ P :=
  removeRoots_differentiable (fun z => (rescaledCos_derivative z).differentiableAt)

private theorem P_one : P 1 = R/2 := by
  rw [P, removeRoots_one rescaledCos_one rescaledCos_neg_one, (rescaledCos_derivative 1).deriv]
  simp [R]

private theorem P_neg_one : P (-1) = R/2 := by
  have h : HasDerivAt rescaledCos R (-1) := by simpa [R] using rescaledCos_derivative (-1)
  exact removeRoots_neg_one rescaledCos_one rescaledCos_neg_one h

private theorem rescaledCos_ne_zero {z : ℂ} (hz : ‖z‖ < 3) (h₁ : z ≠ 1) (h₂ : z ≠ -1) :
    rescaledCos z ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
  have hk' : R*z = R*((2*k+1:ℤ):ℂ) := by
    rw [hk]
    unfold R
    push_cast
    ring
  have hz' : z = ((2*k+1:ℤ):ℂ) := mul_left_cancel₀ R_ne_zero hk'
  rw [hz', Complex.norm_intCast] at hz
  have hInt : |2*k+1| < 3 := by exact_mod_cast hz
  have hkCase : k = 0 ∨ k = -1 := by
    have hbounds := abs_lt.mp hInt
    omega
  rcases hkCase with rfl | rfl
  · exact h₁ (by simpa using hz')
  · exact h₂ (by simpa using hz')

private theorem P_ne_zero {z : ℂ} (hz : ‖z‖ < 3) : P z ≠ 0 := by
  by_cases hp : z = 1
  · rw [hp,P_one]
    exact div_ne_zero R_ne_zero (by norm_num)
  by_cases hm : z = -1
  · rw [hm,P_neg_one]
    exact div_ne_zero R_ne_zero (by norm_num)
  intro h
  have hmul := mul_removeRoots_eq rescaledCos_one rescaledCos_neg_one z
  change P z * (1-z^2) = rescaledCos z at hmul
  rw [h, zero_mul] at hmul
  exact rescaledCos_ne_zero hz hp hm hmul.symm


private theorem P_mul (z : ℂ) : P z * (1-z^2) = rescaledCos z :=
  mul_removeRoots_eq rescaledCos_one rescaledCos_neg_one z

private theorem one_sub_sq_ne_zero {z : ℂ} (hp : z ≠ 1) (hm : z ≠ -1) :
    1-z^2 ≠ 0 := by
  have h : 1-z^2 = -(z-1)*(z-(-1)) := by ring
  rw [h]
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hp)) (sub_ne_zero.mpr hm)

private theorem P_even (z : ℂ) : P (-z) = P z := by
  by_cases hp : z = 1
  · simp [hp, P_one, P_neg_one]
  by_cases hm : z = -1
  · simp [hm, P_one, P_neg_one]
  apply mul_right_cancel₀ (one_sub_sq_ne_zero hp hm)
  have h := P_mul (-z)
  rw [neg_sq] at h
  rw [h, P_mul]
  simp [rescaledCos, mul_neg]

private noncomputable def N (z : ℂ) : ℂ :=
  -R*z * Complex.sin (R*z) + 2*z^2*P z

private theorem N_differentiable : Differentiable ℂ N := by
  unfold N
  exact (show Differentiable ℂ (fun z => -R*z*Complex.sin (R*z)) by fun_prop).add
    ((show Differentiable ℂ (fun z : ℂ => (2:ℂ)*z^2) by fun_prop).mul P_differentiable)

private theorem N_one : N 1 = 0 := by
  rw [N, P_one]
  simp [R]
  ring

private theorem N_neg_one : N (-1) = 0 := by
  rw [N, P_neg_one]
  simp [R]
  ring

private noncomputable def Q : ℂ → ℂ := removeRoots N
private noncomputable def H (z : ℂ) : ℂ := (P z)⁻¹ * Complex.exp (Q z / P z)

private theorem Q_differentiable : Differentiable ℂ Q :=
  removeRoots_differentiable N_differentiable

private theorem H_differentiableOn : DifferentiableOn ℂ H (Metric.ball 0 3) := by
  have hne (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) 3) : P z ≠ 0 :=
    P_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  exact (P_differentiable.differentiableOn.inv hne).mul
    ((Q_differentiable.differentiableOn.div P_differentiable.differentiableOn hne).cexp)

private theorem analytic_factor_identity {z : ℂ} (hz : ‖z‖ < 3)
    (hp : z ≠ 1) (hm : z ≠ -1) :
    H z * (Complex.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      Complex.exp (-R*z*Complex.tan (R*z)) / rescaledCos z := by
  have hP := P_ne_zero hz
  have hmul := P_mul z
  have hQ : Q z * (1-z^2) = N z := mul_removeRoots_eq N_one N_neg_one z
  have hsz := one_sub_sq_ne_zero hp hm
  have hcz := rescaledCos_ne_zero hz hp hm
  have hV : Q z/P z - 2*z^2/(1-z^2) = -R*z*Complex.tan (R*z) := by
    rw [Complex.tan, ← show rescaledCos z = Complex.cos (R*z) from rfl, ← hmul,
      ← div_eq_of_eq_mul hsz hQ.symm, N]
    field_simp
    ring
  calc
    H z * (Complex.exp (-2*z^2/(1-z^2))/(1-z^2)) =
        Complex.exp (Q z/P z - 2*z^2/(1-z^2)) / (P z*(1-z^2)) := by
          rw [H]
          have he : Q z/P z + -2*z^2/(1-z^2) = Q z/P z - 2*z^2/(1-z^2) := by ring
          rw [← he, Complex.exp_add]
          field_simp
    _ = _ := by rw [hV, hmul]

private theorem roots_compl_dense : Dense ({(1:ℂ), -1} : Set ℂ)ᶜ :=
  (Set.countable_singleton (-1:ℂ)).insert 1 |>.dense_compl ℂ

private theorem roots_compl_eq {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ z : ℂ, z ≠ 1 → z ≠ -1 → f z = g z) (z : ℂ) : f z = g z := by
  have hs : ({(1:ℂ), -1} : Set ℂ)ᶜ ⊆ {w | f w = g w} := by
    intro w hw
    have hm : w ≠ 1 ∧ w ≠ -1 := by simpa using hw
    exact h w hm.1 hm.2
  have hz : z ∈ closure (({(1:ℂ), -1} : Set ℂ)ᶜ) := by rw [roots_compl_dense.closure_eq]; trivial
  exact closure_minimal hs (isClosed_eq hf hg) hz

private theorem N_even (z : ℂ) : N (-z) = N z := by
  simp only [N, mul_neg, neg_sq, P_even, Complex.sin_neg]
  ring

private theorem Q_even (z : ℂ) : Q (-z) = Q z := by
  refine roots_compl_eq (Q_differentiable.continuous.comp continuous_neg)
    Q_differentiable.continuous (fun w hw hm => ?_) z
  change Q (-w) = Q w
  apply mul_right_cancel₀ (one_sub_sq_ne_zero hw hm)
  have hq (v : ℂ) : Q v * (1-v^2) = N v := mul_removeRoots_eq N_one N_neg_one v
  have h' := hq (-w)
  rw [neg_sq] at h'
  rw [h', hq, N_even]

private theorem H_even (z : ℂ) : H (-z) = H z := by simp [H, P_even, Q_even]

private theorem removeRoots_conj {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h₁ : f 1 = 0) (h₂ : f (-1) = 0) (hc : ∀ z, f (conj z) = conj (f z))
    (z : ℂ) : removeRoots f (conj z) = conj (removeRoots f z) := by
  have hr := (removeRoots_differentiable hf).continuous
  refine roots_compl_eq (hr.comp Complex.continuous_conj)
    (Complex.continuous_conj.comp hr) (fun w hw hm => ?_) z
  have hn : conj (1-w^2) ≠ 0 := by
    rw [ne_eq, map_eq_zero]
    exact one_sub_sq_ne_zero hw hm
  change removeRoots f (conj w) = conj (removeRoots f w)
  apply mul_right_cancel₀ hn
  have hp := congrArg conj (mul_removeRoots_eq h₁ h₂ w)
  rw [map_mul, ← hc] at hp
  rw [hp, map_sub, map_one, map_pow, mul_removeRoots_eq h₁ h₂]

private theorem R_conj : conj R = R := by simp [R, map_ofNat]

private theorem P_conj (z : ℂ) : P (conj z) = conj (P z) := by
  apply removeRoots_conj (fun w => (rescaledCos_derivative w).differentiableAt)
    rescaledCos_one rescaledCos_neg_one
  intro w
  simp [rescaledCos, ← Complex.cos_conj, R_conj]

private theorem Q_conj (z : ℂ) : Q (conj z) = conj (Q z) := by
  apply removeRoots_conj N_differentiable N_one N_neg_one
  intro w
  simp [N, ← Complex.sin_conj, R_conj, P_conj, map_ofNat]

private theorem H_one_pos : 0 < (H 1).re := by
  have hq : ((Q 1).re : ℂ) = Q 1 := Complex.conj_eq_iff_re.mp (by simpa using (Q_conj 1).symm)
  have hp : P 1 = ((Real.pi/4:ℝ):ℂ) := by rw [P_one]; push_cast [R]; ring
  rw [H, hp, ← hq, ← Complex.ofReal_div, ← Complex.ofReal_exp, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr (by linarith [Real.pi_pos])) (Real.exp_pos _)

private noncomputable def hpSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  cauchyPowerSeries H 0 (5/2)

private theorem H_series : HasFPowerSeriesOnBall H hpSeries 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
  refine (H_differentiableOn.mono ?_).hasFPowerSeriesOnBall (R := (5/2:ℝ≥0)) (c := 0) (by norm_num)
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right, NNReal.coe_div, NNReal.coe_ofNat] at hz
  simpa [Metric.mem_ball, dist_zero_right] using hz.trans_lt (by norm_num : (5/2:ℝ) < 3)

private noncomputable def hComplex (n : ℕ) : ℂ := hpSeries.coeff n

private theorem hComplex_summable_with_weight :
    Summable (fun n : ℕ => ‖hComplex (2*n)‖ * ((n:ℝ)+1)) := by
  have hr : ((2:ℝ≥0):ℝ≥0∞) < hpSeries.radius :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (by norm_num)) H_series.r_le
  have hs := (hpSeries.summable_norm_mul_pow hr).comp_injective
    (mul_right_injective₀ (two_ne_zero' ℕ))
  refine hs.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  have hc : ‖hComplex (2*n)‖ ≤ ‖hpSeries (2*n)‖ := by
    rw [FormalMultilinearSeries.norm_apply_eq_norm_coef]
    exact le_rfl
  have hpow (k : ℕ) : (k:ℝ)+1 ≤ 2^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) k]
  have hn : (n:ℝ) ≤ (↑(2*n:ℕ):ℝ) := by norm_cast; omega
  exact mul_le_mul hc ((show (n:ℝ)+1 ≤ (↑(2*n:ℕ):ℝ)+1 by linarith).trans (hpow (2*n))) (by positivity) (norm_nonneg _)

private theorem hComplex_odd (n : ℕ) : hComplex (2*n+1) = 0 := by
  let L : ℂ →L[ℂ] ℂ := -ContinuousLinearMap.id ℂ ℂ
  have hat : HasFPowerSeriesAt H hpSeries (L 0) := by simpa [L] using H_series.hasFPowerSeriesAt
  have hc := hat.compContinuousLinearMap (u := L)
  have hEq : H ∘ L = H := funext H_even
  rw [hEq] at hc
  have h := hc.eq_formalMultilinearSeries H_series.hasFPowerSeriesAt
  have h' := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p (2*n+1) (fun _ => 1)) h
  change hpSeries (2*n+1) (fun _ => (-1:ℂ)) = hComplex (2*n+1) at h'
  have hm := (hpSeries (2*n+1)).map_smul_univ (fun _ => (-1:ℂ)) (fun _ => 1)
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hm
  have hodd : Odd (2*n+1) := ⟨n, by omega⟩
  rw [hm, hodd.neg_one_pow] at h'
  change (-1:ℂ) * hComplex (2*n+1) = hComplex (2*n+1) at h'
  linear_combination -(1/2:ℂ)*h'

private theorem hComplex_hasSum : HasSum (fun n => hComplex (2*n)) (H 1) := by
  have hball : (1:ℂ) ∈ Metric.eball 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
    simp only [Metric.mem_eball, edist_zero_right, enorm_one]
    change ((1:ℝ≥0):ℝ≥0∞) < _
    exact ENNReal.coe_lt_coe.mpr (by norm_num)
  have hs : HasSum hComplex (H 1) := by
    change HasSum (fun n => hpSeries.coeff n) (H 1)
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, one_pow, one_smul, zero_add]
      using H_series.hasSum hball
  have he := hs.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : HasSum (fun n => hComplex (2*n+1)) 0 := by simp [hComplex_odd]
  have hh := he.hasSum.even_add_odd ho
  rw [add_zero] at hh
  rw [hs.unique hh]
  exact he.hasSum

noncomputable def hReal (n : ℕ) : ℝ := (hComplex (2*n)).re

theorem hReal_summable : Summable (fun n : ℕ => |hReal n| * ((n:ℝ)+1)) := by
  refine hComplex_summable_with_weight.of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)

theorem hReal_tsum_pos : 0 < ∑' n, hReal n := by
  have h := Complex.reCLM.hasSum hComplex_hasSum
  change HasSum hReal (H 1).re at h
  rw [h.tsum_eq]
  exact H_one_pos

noncomputable def Hreal (z : ℝ) : ℝ := (H z).re

theorem hReal_hasSumAt (z : ℝ) (hz : ‖z‖ < 1) :
    HasSum (fun n => hReal n * z^(2*n)) (Hreal z) := by
  have hball : (z:ℂ) ∈ Metric.eball 0 ((5/2:ℝ≥0):ℝ≥0∞) := by
    rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_lt_coe]
    rw [← NNReal.coe_lt_coe, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_ofNat,
      coe_nnnorm, Complex.norm_real]
    exact hz.trans (by norm_num)
  let g (n : ℕ) : ℂ := hComplex n * (z:ℂ)^n
  have hs : HasSum g (H z) := by
    simpa only [g, hComplex, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      smul_eq_mul, mul_comm, zero_add] using H_series.hasSum hball
  have he := hs.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : HasSum (fun n => g (2*n+1)) 0 := by simp [g, hComplex_odd]
  have hh := he.hasSum.even_add_odd ho
  rw [add_zero] at hh
  have he' : HasSum (fun n => g (2*n)) (H z) := hs.unique hh ▸ he.hasSum
  refine (Complex.reCLM.hasSum he').congr fun n => ?_
  simp [g, hReal, ← Complex.ofReal_pow]

theorem real_factor (z : ℝ) (hz : ‖z‖ < 1) :
    Hreal z * (Real.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      Real.exp (-((Real.pi/2)*z)*Real.tan ((Real.pi/2)*z)) / Real.cos ((Real.pi/2)*z) := by
  have hnorm : ‖(z:ℂ)‖ < 1 := by simpa using hz
  have hpos : (z:ℂ) ≠ 1 := by intro h; rw [h, norm_one] at hnorm; linarith
  have hneg : (z:ℂ) ≠ -1 := by intro h; rw [h, norm_neg, norm_one] at hnorm; linarith
  have h := analytic_factor_identity (hnorm.trans (by norm_num)) hpos hneg
  have hR : R = ((Real.pi/2:ℝ):ℂ) := by push_cast [R]; rfl
  rw [rescaledCos, hR, ← Complex.ofReal_mul] at h
  have hK : Complex.exp (-2*(z:ℂ)^2/(1-(z:ℂ)^2))/(1-(z:ℂ)^2) =
      ((Real.exp (-2*z^2/(1-z^2))/(1-z^2):ℝ):ℂ) := by
    push_cast
    rfl
  rw [hK] at h
  have hF : Complex.exp (-((Real.pi/2*z:ℝ):ℂ)*Complex.tan (↑(Real.pi/2*z):ℂ)) /
        Complex.cos (↑(Real.pi/2*z):ℂ) =
      ((Real.exp (-(Real.pi/2*z)*Real.tan (Real.pi/2*z))/Real.cos (Real.pi/2*z):ℝ):ℂ) := by
    push_cast
    rfl
  have hto : -((Real.pi/2:ℝ):ℂ)*(z:ℂ) = -((Real.pi/2*z:ℝ):ℂ) := by
    push_cast
    ring
  rw [hto, hF] at h
  simpa only [Hreal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using congrArg Complex.re h


end OMA.FejerAnalyticFactor

/-! The ordinary Laguerre generating function, derived by summing over the
    choice index and the remaining degree. -/

namespace OMA.FejerLaguerreGenerating

noncomputable def laguerre (a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * a^j / (j.factorial:ℝ)

private noncomputable def term (a y : ℝ) (p : ℕ × ℕ) : ℝ :=
  ((p.1+p.2).choose p.1:ℝ) * a^p.1 / (p.1.factorial:ℝ) * y^(p.1+p.2)

private theorem exp_hasSum (x : ℝ) : HasSum (fun j : ℕ => x^j / (j.factorial:ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem row_hasSum (a : ℝ) {y : ℝ} (hy : ‖y‖ < 1) (j : ℕ) :
    HasSum (fun k => term a y (j,k))
      ((a*y/(1-y))^j / (j.factorial:ℝ) / (1-y)) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one j hy).mul_left
    ((a*y)^j / (j.factorial:ℝ))
  convert h using 1
  all_goals try rfl
  · funext k
    simp only [term, Nat.add_comm j k, mul_pow, pow_add]
    ring
  · have hne : 1-y ≠ 0 := sub_ne_zero.mpr (by
      intro he
      rw [← he, norm_one] at hy
      linarith)
    rw [div_pow, pow_succ]
    field_simp

private theorem term_norm (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (p : ℕ × ℕ) :
    ‖term a y p‖ = term |a| y p := by
  simp [term, Real.norm_eq_abs, abs_of_nonneg hy]

private theorem terms_summable (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    Summable (fun p : ℕ × ℕ => ‖term a y p‖) := by
  have hb : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy]
  let F := fun p : ℕ × ℕ => ‖term a y p‖
  apply (summable_prod_of_nonneg (f := F) (fun _ => norm_nonneg _)).mpr
  simp only [F, term_norm a hy]
  refine ⟨fun j => (row_hasSum |a| hb j).summable, ?_⟩
  simp_rw [(row_hasSum |a| hb _).tsum_eq]
  exact ((exp_hasSum (|a| * y/(1-y))).div_const (1-y)).summable

private theorem sum_diagonal (a y : ℝ) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, term a y p) = laguerre a n * y^n := by
  rw [laguerre, Finset.sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have he : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
  simp [term, he]

set_option maxHeartbeats 700000 in
theorem laguerre_generating (a : ℝ) {y : ℝ} (hy : 0 ≤ y) (hy' : y < 1) :
    HasSum (fun n : ℕ => laguerre a n * y^n)
      (Real.exp (a*y/(1-y)) / (1-y)) ∧
    Summable (fun n : ℕ => ‖laguerre a n * y^n‖) := by
  have hb : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy]
  have hn := terms_summable a hy hy'
  have hs := hn.of_norm
  have hrows := ((exp_hasSum (a*y/(1-y))).div_const (1-y))
  have hprod : HasSum (term a y) (Real.exp (a*y/(1-y))/(1-y)) := by
    rw [← (hs.hasSum.prod_fiberwise (fun j => row_hasSum a hb j)).unique hrows]
    exact hs.hasSum
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have regroup {g : ℕ × ℕ → ℝ} {x : ℝ} (hg : HasSum g x) :
      HasSum (fun n : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, g p) x := by
    refine (e.hasSum_iff.mpr hg).sigma (fun n => ?_)
    rw [← Finset.sum_finset_coe g (Finset.HasAntidiagonal.antidiagonal n)]
    exact hasSum_fintype _
  have hp := regroup hprod
  simp_rw [sum_diagonal] at hp
  refine ⟨hp, (regroup hn.hasSum).summable.of_norm_bounded (fun n => ?_)⟩
  rw [Real.norm_of_nonneg (norm_nonneg _), ← sum_diagonal]
  exact norm_sum_le _ _


end OMA.FejerLaguerreGenerating

/-! Convolution for the normalized even Taylor coefficients in A354246. -/
namespace OMA.FejerFactorConvolution

open Filter Topology
open OMA.FejerAnalyticFactor OMA.FejerLaguerreGenerating

private noncomputable def rho : ℝ := Real.pi/2

private theorem rho_pos : 0 < rho := div_pos Real.pi_pos (by norm_num)

private noncomputable def conv (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n+1), hReal k * laguerre (-2) (n-k)

private noncomputable def scaled (m : ℕ) : ℝ :=
  if Even m then conv (m/2) / rho^m else 0

private theorem scaled_even (n : ℕ) : scaled (2*n) = conv n / rho^(2*n) := by
  have he : Even (2*n) := ⟨n, by omega⟩
  simp only [scaled, if_pos he]
  congr 2; omega

private theorem scaled_odd (n : ℕ) : scaled (2*n+1) = 0 := by
  have ho : ¬ Even (2*n+1) := by
    rintro ⟨k,hk⟩
    omega
  simp [scaled, ho]

private theorem hReal_at_summable_norm (z : ℝ) (hz : ‖z‖ < 1) :
    Summable (fun n => ‖hReal n * (z^2)^n‖) := by
  refine hReal_summable.of_norm_bounded fun n => ?_
  rw [norm_norm, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs (hReal n)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  exact (pow_le_one₀ (by positivity) hp).trans (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem conv_hasSum (z : ℝ) (hz : ‖z‖ < 1) :
    HasSum (fun n => conv n * z^(2*n)) (OMA.S_oeis_a354246.f (rho*z)) := by
  have hz2 : z^2 < 1 := by
    rw [Real.norm_eq_abs] at hz
    have hz' := abs_lt.mp hz
    nlinarith [mul_pos (sub_pos.mpr hz'.2) (show 0 < 1+z by linarith)]
  obtain ⟨hL, hLabs⟩ := laguerre_generating (-2) (sq_nonneg z) hz2
  have hH : HasSum (fun n => hReal n * (z^2)^n) (Hreal z) := by
    simpa only [pow_mul] using hReal_hasSumAt z hz
  have h := hasSum_sum_range_mul_of_summable_norm (hReal_at_summable_norm z hz) hLabs
  rw [hH.tsum_eq, hL.tsum_eq] at h
  have hf : Hreal z * (Real.exp (-2*z^2/(1-z^2))/(1-z^2)) =
      OMA.S_oeis_a354246.f (rho*z) := by
    simpa only [rho, OMA.S_oeis_a354246.f, neg_mul] using real_factor z hz
  rw [hf] at h
  refine h.congr_fun fun n => ?_
  rw [conv, Finset.sum_mul, pow_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k+(n-k)=n := by have := Finset.mem_range.mp hk; omega
  have hp : (z^2)^n = (z^2)^k * (z^2)^(n-k) := by rw [← pow_add, hkn]
  rw [hp]
  ring

private theorem scaled_even_hasSum (x : ℝ) (hx : ‖x‖ < rho) :
    HasSum (fun n => x^(2*n) * scaled (2*n)) (OMA.S_oeis_a354246.f x) := by
  let z := x/rho
  have hz : ‖z‖ < 1 := by
    change ‖x/rho‖ < 1
    rw [norm_div, Real.norm_of_nonneg rho_pos.le, div_lt_one rho_pos]
    exact hx
  have h := conv_hasSum z hz
  have hnorm : rho*z = x := by dsimp [z]; field_simp [rho_pos.ne']
  rw [hnorm] at h
  refine h.congr_fun fun n => ?_
  rw [scaled_even]
  dsimp [z]
  rw [div_pow]
  ring

private theorem scaled_hasSum (x : ℝ) (hx : ‖x‖ < rho) :
    HasSum (fun n => x^n * scaled n) (OMA.S_oeis_a354246.f x) := by
  have he := scaled_even_hasSum x hx
  have ho : HasSum (fun n => x^(2*n+1) * scaled (2*n+1)) 0 := by simp [scaled_odd]
  have hh := HasSum.even_add_odd (f := fun n : ℕ => x^n * scaled n) he ho
  rwa [add_zero] at hh

private theorem scaled_hasFPowerSeriesAt :
    HasFPowerSeriesAt OMA.S_oeis_a354246.f (FormalMultilinearSeries.ofScalars ℝ scaled) 0 := by
  apply hasFPowerSeriesAt_iff.mpr
  refine eventually_of_mem (Metric.ball_mem_nhds (0:ℝ) rho_pos) ?_
  intro x hx
  have hx' : ‖x‖ < rho := by simpa [Metric.mem_ball, dist_zero_right] using hx
  simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add]
    using scaled_hasSum x hx'

theorem coefficient_convolution (n : ℕ) :
    OMA.S_oeis_a354246.A (n+1) * ((Real.pi/2)^(2*n) / ((2*n).factorial:ℝ)) = conv n := by
  have h := scaled_hasFPowerSeriesAt.eq_formalMultilinearSeries
    scaled_hasFPowerSeriesAt.analyticAt.hasFPowerSeriesAt
  have he := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff (2*n)) h
  simp only [FormalMultilinearSeries.coeff_ofScalars, scaled_even] at he
  have hidx : 2*(n+1)-2=2*n := by omega
  rw [OMA.S_oeis_a354246.A, hidx]
  change iteratedDeriv (2*n) OMA.S_oeis_a354246.f 0 * (rho^(2*n)/↑(2*n).factorial) =
    conv n
  calc
    _ = (iteratedDeriv (2*n) OMA.S_oeis_a354246.f 0 / ↑(2*n).factorial) * rho^(2*n) := by ring
    _ = conv n := by rw [← he, div_mul_cancel₀ _ (pow_ne_zero _ rho_pos.ne')]

theorem weighted_coefficient_convolution :
    ∃ h : ℕ → ℝ, Summable (fun k : ℕ => |h k| * ((k:ℝ)+1)) ∧ 0 < ∑' k, h k ∧
      ∀ n : ℕ, OMA.S_oeis_a354246.A (n+1) * ((Real.pi/2)^(2*n) / ((2*n).factorial:ℝ)) =
        ∑ k ∈ Finset.range (n+1), h k * laguerre (-2) (n-k) :=
  ⟨hReal, hReal_summable, hReal_tsum_pos, coefficient_convolution⟩


end OMA.FejerFactorConvolution

theorem OMA.FejerFactorConvolution.exact_H1 : OMA.A354246ConvolutionTransfer.H1 :=
  weighted_coefficient_convolution

/-! The explicit characteristic-function limit for the gamma integrals
    appearing in the Fejér asymptotics. -/
namespace OMA.FejerGammaPhase

open Filter Topology Asymptotics

private theorem exp_div_one_add_taylor :
    (fun z : ℂ => Complex.exp z/(1+z) - (1+z^2/2)) =o[𝓝 0] fun z => z^2 := by
  have ht (z : ℂ) :
      (∑ k ∈ Finset.range (2+1), z^k/(k.factorial:ℂ))=1+z+z^2/2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have he := (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).congr_left
    (fun z => by rw [ht])
  have h3 := (isLittleO_pow_pow (𝕜 := ℂ) (show 2<3 by decide)).const_mul_left (1/2:ℂ)
  have hc : Tendsto (fun z : ℂ => (1+z)⁻¹) (𝓝 0) (𝓝 1) := by
    have h : Tendsto (fun z : ℂ => 1+z) (𝓝 0) (𝓝 1) := by
      simpa using (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0)).const_add 1
    simpa using h.inv₀ one_ne_zero
  have hd : (fun z : ℂ => (1+z)⁻¹) =O[𝓝 0] (fun _ => (1:ℂ)) := hc.isBigO_one (F := ℂ)
  have hh := (he.sub h3).mul_isBigO hd
  refine hh.congr' ?_ (Eventually.of_forall fun z => by simp)
  filter_upwards [isOpen_ne.mem_nhds (by norm_num : (0:ℂ) ≠ -1)] with z hz
  have hne : 1+z ≠ 0 := by
    intro h
    exact hz (eq_neg_iff_add_eq_zero.mpr (by rwa [add_comm]))
  field_simp
  ring

private noncomputable def shift (c : ℝ) (n : ℕ) : ℂ :=
  -((c:ℂ)*Complex.I)*(↑(Real.sqrt (n:ℝ)):ℂ)⁻¹

private theorem shift_tendsto (c : ℝ) : Tendsto (shift c) atTop (𝓝 0) := by
  have hR : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hC := (Complex.continuous_ofReal.tendsto (0:ℝ)).comp hR
  change Tendsto (fun n : ℕ => -((c:ℂ)*Complex.I)*(↑(Real.sqrt (n:ℝ)):ℂ)⁻¹) atTop (𝓝 0)
  simpa only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_zero, mul_zero]
    using hC.const_mul (-((c:ℂ)*Complex.I))

private theorem shift_sq (c : ℝ) (n : ℕ) : shift c n^2 = -((c:ℂ)^2)/(n:ℂ) := by
  have hS : ((↑(Real.sqrt (n:ℝ)):ℂ))^2 = (n:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  rw [shift, mul_pow, inv_pow, hS, neg_sq, mul_pow, Complex.I_sq]
  ring

private theorem pow_phase (c : ℝ) :
    Tendsto (fun n : ℕ => (Complex.exp (shift c n)/(1+shift c n))^n)
      atTop (𝓝 (Complex.exp (-((c:ℂ)^2)/2))) := by
  apply Complex.tendsto_pow_exp_of_isLittleO_sub_add_div
  have h0 := exp_div_one_add_taylor.comp_tendsto (shift_tendsto c)
  have h1 : (fun n : ℕ => shift c n^2) =O[atTop] fun n => 1/(n:ℂ) := by
    refine ((isBigO_refl (fun n : ℕ => 1/(n:ℂ)) atTop).const_mul_left (-((c:ℂ)^2))).congr_left ?_
    intro n
    rw [shift_sq, div_eq_mul_inv, one_mul, div_eq_mul_inv]
  have h2 := h0.trans_isBigO h1
  refine h2.congr_left (fun n => ?_)
  simp only [Function.comp_apply, shift_sq]
  ring

noncomputable def standardizedGammaPhase (c : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ))/(1+shift c n)^(n+1)

theorem standardizedGammaPhase_tendsto (c : ℝ) :
    Tendsto (standardizedGammaPhase c) atTop (𝓝 (Complex.exp (-((c:ℂ)^2)/2))) := by
  have hden : Tendsto (fun n : ℕ => (1+shift c n)⁻¹) atTop (𝓝 1) := by
    have h : Tendsto (fun n : ℕ => 1+shift c n) atTop (𝓝 1) := by
      simpa using (shift_tendsto c).const_add 1
    simpa using h.inv₀ one_ne_zero
  have h := (pow_phase c).mul hden
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hS : ((↑(Real.sqrt (n:ℝ)):ℂ))^2 = (n:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_cast
  have hS0 : (↑(Real.sqrt (n:ℝ)):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hn').ne'
  have hmul : (n:ℂ)*shift c n = -((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ) := by
    rw [shift, ← hS]
    field_simp
  rw [standardizedGammaPhase, div_pow, ← Complex.exp_nat_mul, hmul, pow_succ]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]


end OMA.FejerGammaPhase

/-! Laplace moments of the gamma density and its first difference. -/
namespace OMA.FejerGammaIntegrals

open Filter Topology MeasureTheory Set
open OMA.FejerGammaPhase

private noncomputable def gammaTerm (a : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t:ℂ)^n * Complex.exp (-a*(t:ℂ))

private theorem gammaTerm_continuous (a : ℂ) (n : ℕ) : Continuous (gammaTerm a n) := by
  unfold gammaTerm
  fun_prop

private theorem gammaTerm_norm (a : ℂ) (ha : a.re = 1) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖gammaTerm a n t‖ = Real.exp (-t) * t^n := by
  simp [gammaTerm, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp,
    Complex.mul_re, ha, mul_comm]

private theorem gammaTerm_integrable (a : ℂ) (ha : a.re = 1) (n : ℕ) :
    IntegrableOn (gammaTerm a n) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^n) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      (Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity))
  apply (integrable_norm_iff (gammaTerm_continuous a n).aestronglyMeasurable).mp
  apply h.congr
  refine (ae_restrict_iff' measurableSet_Ioi).mpr ?_
  filter_upwards with t ht
  exact (gammaTerm_norm a ha n ht.le).symm

private theorem gammaTerm_tendsto (a : ℂ) (ha : a.re = 1) (n : ℕ) :
    Tendsto (gammaTerm a n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [gammaTerm_norm a ha n ht, mul_comm]

private theorem gamma_laplace_integral (a : ℂ) (ha : a.re = 1) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaTerm a n t) = (n.factorial:ℂ)/a^(n+1) := by
  have han : a ≠ 0 := by intro h; simp [h] at ha
  induction n with
  | zero =>
    have har : (-a).re < 0 := by simp [ha]
    have h := integral_exp_mul_complex_Ioi har 0
    simpa [gammaTerm] using h
  | succ n ih =>
    let u (t : ℝ) : ℂ := (t:ℂ)^(n+1)
    let du (t : ℝ) : ℂ := (↑(n+1:ℕ):ℂ)*(t:ℂ)^n
    let v (t : ℝ) : ℂ := Complex.exp (-a*(t:ℂ))
    let dv (t : ℝ) : ℂ := -a*Complex.exp (-a*(t:ℂ))
    have hu (x : ℝ) : HasDerivAt u (du x) x := by
      simpa only [u, du, Nat.add_sub_cancel] using ((hasDerivAt_pow (n+1) (x:ℂ)).comp_ofReal)
    have hv (x : ℝ) : HasDerivAt v (dv x) x := by
      have h := ((Complex.hasDerivAt_exp (-a*(x:ℂ))).comp (x:ℂ) ((hasDerivAt_id (x:ℂ)).const_mul (-a))).comp_ofReal
      simpa [v,dv,Function.comp_def,mul_comm] using h
    have he0 : u*v = gammaTerm a (n+1) := rfl
    have he1 : u*dv = fun t => -a*gammaTerm a (n+1) t := funext fun t => by
      simp [u,dv,gammaTerm,mul_left_comm]
    have he2 : du*v = fun t => (↑(n+1:ℕ):ℂ)*gammaTerm a n t := funext fun t => by
      simp [du,v,gammaTerm,mul_assoc]
    have h1 : IntegrableOn (u*dv) (Ioi (0:ℝ)) := by
      rw [he1]
      exact (gammaTerm_integrable a ha (n+1)).const_mul _
    have h2 : IntegrableOn (du*v) (Ioi (0:ℝ)) := by
      rw [he2]
      exact (gammaTerm_integrable a ha n).const_mul _
    have hzer : Tendsto (u*v) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
      rw [he0]
      simpa [gammaTerm] using
        (gammaTerm_continuous a (n+1)).continuousAt.continuousWithinAt.tendsto (x := (0:ℝ))
    have hinf : Tendsto (u*v) atTop (𝓝 (0:ℂ)) := he0 ▸ gammaTerm_tendsto a ha (n+1)
    have hp := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0:ℝ))
      (fun x _ => hu x) (fun x _ => hv x) h1 h2 hzer hinf
    change (∫ t in Ioi (0:ℝ), (u*dv) t) = 0-0-∫ t in Ioi (0:ℝ), (du*v) t at hp
    rw [he1,he2,integral_const_mul,integral_const_mul,zero_sub,neg_zero,zero_sub,ih] at hp
    apply (mul_left_cancel₀ han)
    have hp' : a * (∫ t in Ioi (0:ℝ), gammaTerm a (n+1) t) =
        (↑(n+1:ℕ):ℂ)*((n.factorial:ℂ)/a^(n+1)) := by linear_combination -hp
    rw [hp', Nat.factorial_succ, Nat.cast_mul, show n.succ+1 = (n+1)+1 by omega, pow_succ]
    field_simp
    simp [pow_succ, mul_assoc]

noncomputable def gammaDensity (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-t)*t^n/n.factorial

private theorem density_exp_shift (n : ℕ) (u : ℝ) :
    (fun t : ℝ => (gammaDensity n t : ℂ)*Complex.exp ((u:ℂ)*Complex.I*(t:ℂ))) =
      fun t => (n.factorial:ℂ)⁻¹*gammaTerm (1-(u:ℂ)*Complex.I) n t := by
  funext t
  rw [gammaTerm, show -(1-(u:ℂ)*Complex.I)*(t:ℂ) = -(t:ℂ)+(u:ℂ)*Complex.I*(t:ℂ) by ring,
    Complex.exp_add]
  push_cast [gammaDensity]
  ring

private theorem density_exp_integrable (n : ℕ) (u : ℝ) :
    IntegrableOn (fun t : ℝ => (gammaDensity n t : ℂ)*Complex.exp ((u:ℂ)*Complex.I*(t:ℂ))) (Ioi 0) := by
  rw [density_exp_shift]
  exact (gammaTerm_integrable _ (by simp [Complex.mul_re]) n).const_mul _

theorem gamma_transform (n : ℕ) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), (gammaDensity n t : ℂ)*Complex.exp ((u:ℂ)*Complex.I*(t:ℂ))) =
      ((1-(u:ℂ)*Complex.I)^ (n+1))⁻¹ := by
  rw [density_exp_shift, integral_const_mul, gamma_laplace_integral _ (by simp [Complex.mul_re]) n]
  have hne : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem gamma_difference_transform (n : ℕ) (u : ℝ) :
    (∫ t in Ioi (0:ℝ), ((gammaDensity (n+1) t-gammaDensity n t : ℝ):ℂ)*
      Complex.exp ((u:ℂ)*Complex.I*(t:ℂ))) =
      (u:ℂ)*Complex.I*((1-(u:ℂ)*Complex.I)^(n+2))⁻¹ := by
  simp only [Complex.ofReal_sub, sub_mul]
  rw [integral_sub (density_exp_integrable (n+1) u) (density_exp_integrable n u),
    gamma_transform, gamma_transform]
  let a := 1-(u:ℂ)*Complex.I
  have ha : a ≠ 0 := by
    have hre : a.re = 1 := by simp [a,Complex.mul_re]
    intro h
    simp [h] at hre
  have he : (u:ℂ)*Complex.I = 1-a := by unfold a; ring
  change (a^(n+2))⁻¹-(a^(n+1))⁻¹ = (u:ℂ)*Complex.I*(a^(n+2))⁻¹
  rw [he, show n+2=(n+1)+1 by omega, pow_succ]
  field_simp


end OMA.FejerGammaIntegrals

/-! Exact centered transforms, including the factor from taking a first
    difference of the gamma density. -/
namespace OMA.FejerGammaCentered

open Filter Topology MeasureTheory Set
open OMA.FejerGammaPhase OMA.FejerGammaIntegrals

noncomputable def centeredExponential (c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp ((c:ℂ)*Complex.I*((((t-(n:ℝ))/Real.sqrt (n:ℝ)):ℝ):ℂ))

private theorem sqrt_pos (n : ℕ) (hn : 0 < n) : 0 < Real.sqrt (n:ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast hn)

private theorem centered_exp_split (c : ℝ) (n : ℕ) (hn : 0 < n) (t : ℝ) :
    centeredExponential c n t =
      Complex.exp (-((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ)) *
        Complex.exp (((c/Real.sqrt (n:ℝ):ℝ):ℂ)*Complex.I*(t:ℂ)) := by
  let s := Real.sqrt (n:ℝ)
  have hs : s ≠ 0 := (sqrt_pos n hn).ne'
  have hsq : s^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have hq : (t-(n:ℝ))/s=t/s-s := by
    rw [sub_div, ← hsq, pow_two, mul_div_cancel_right₀ _ hs]
  have he : (c:ℂ)*Complex.I*((((t-(n:ℝ))/s):ℝ):ℂ) =
        -((c:ℂ)*Complex.I)*(s:ℂ)+((c/s:ℝ):ℂ)*Complex.I*(t:ℂ) := by
    rw [hq]
    push_cast
    ring
  unfold centeredExponential
  change Complex.exp _ = Complex.exp _ * Complex.exp _
  rw [he, Complex.exp_add]

private theorem standardized_factor (c : ℝ) (n : ℕ) :
    standardizedGammaPhase c n =
      Complex.exp (-((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ)) *
        ((1-((c/Real.sqrt (n:ℝ):ℝ):ℂ)*Complex.I)^(n+1))⁻¹ := by
  let s := Real.sqrt (n:ℝ)
  have he : 1 + (-((c:ℂ)*Complex.I)*(s:ℂ)⁻¹) = 1-((c/s:ℝ):ℂ)*Complex.I := by
    push_cast
    ring
  change Complex.exp _/(1 + (-((c:ℂ)*Complex.I)*(s:ℂ)⁻¹))^(n+1) = _
  rw [he, div_eq_mul_inv]

private theorem centered_integral_factor (c : ℝ) (n : ℕ) (hn : 0 < n) (f : ℝ → ℝ) :
    (∫ t in Ioi (0:ℝ), (f t:ℂ)*centeredExponential c n t) =
      Complex.exp (-((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ)) *
        ∫ t in Ioi (0:ℝ), (f t:ℂ)*Complex.exp (((c/Real.sqrt (n:ℝ):ℝ):ℂ)*Complex.I*(t:ℂ)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  rw [centered_exp_split c n hn]
  ring

theorem centered_gamma_transform (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (∫ t in Ioi (0:ℝ), (gammaDensity n t:ℂ)*centeredExponential c n t) =
      standardizedGammaPhase c n := by
  rw [centered_integral_factor c n hn, gamma_transform, standardized_factor]

theorem centered_gamma_difference_transform (c : ℝ) (n : ℕ) (hn : 0 < n) :
    (Real.sqrt (n:ℝ):ℂ) *
      (∫ t in Ioi (0:ℝ), ((gammaDensity n t-gammaDensity (n-1) t:ℝ):ℂ)*
        centeredExponential c n t) =
      (c:ℂ)*Complex.I*standardizedGammaPhase c n := by
  have h1 : n-1+1=n := by omega
  have h2 : n-1+2=n+1 := by omega
  have h := gamma_difference_transform (n-1) (c/Real.sqrt (n:ℝ))
  rw [h1,h2] at h
  rw [centered_integral_factor c n hn, h, standardized_factor]
  have hS : (↑(Real.sqrt (n:ℝ)):ℂ)*((c/Real.sqrt (n:ℝ):ℝ):ℂ) = (c:ℂ) := by
    have hs : Real.sqrt (n:ℝ) ≠ 0 := (sqrt_pos n hn).ne'
    exact_mod_cast (show Real.sqrt (n:ℝ)*(c/Real.sqrt (n:ℝ))=c by field_simp)
  calc
    _ = ((↑(Real.sqrt (n:ℝ)):ℂ)*((c/Real.sqrt (n:ℝ):ℝ):ℂ))*Complex.I*
         (Complex.exp (-((c:ℂ)*Complex.I)*(Real.sqrt (n:ℝ):ℂ)) *
           ((1-((c/Real.sqrt (n:ℝ):ℝ):ℂ)*Complex.I)^(n+1))⁻¹) := by ring
    _ = _ := by rw [hS]


end OMA.FejerGammaCentered

/-! Vandermonde converts the exponential generating series of diagonal
    binomial coefficients to a Laguerre polynomial times an exponential. -/
namespace OMA.FejerFactorialSeries

open OMA.FejerLaguerreGenerating

private noncomputable def leftTerm (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (n.choose j:ℝ)*x^j/(j.factorial:ℝ)

private noncomputable def expTerm (x : ℝ) (k : ℕ) : ℝ := x^k/(k.factorial:ℝ)

private theorem leftTerm_zero (n : ℕ) (x : ℝ) (j : ℕ)
    (hj : j ∉ Finset.range (n+1)) : leftTerm n x j = 0 := by
  have hlt : n < j := by
    rw [Finset.mem_range] at hj
    omega
  simp [leftTerm, Nat.choose_eq_zero_of_lt hlt]

private theorem expTerm_hasSum (x : ℝ) : HasSum (expTerm x) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private theorem expTerm_summable_norm (x : ℝ) : Summable (fun k => ‖expTerm x k‖) := by
  have h : Summable (fun k : ℕ => |x|^k/(k.factorial:ℝ)) := (expTerm_hasSum |x|).summable
  simpa [expTerm, Real.norm_eq_abs, abs_div, abs_pow] using h

private theorem cauchy_choose (n k : ℕ) (x : ℝ) :
    (∑ j ∈ Finset.range (k+1), leftTerm n x j * expTerm x (k-j)) =
      ((n+k).choose k:ℝ)*expTerm x k := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ k := by have := Finset.mem_range.mp hj; omega
  have hV : (k.choose j:ℝ)*(j.factorial:ℝ)*((k-j).factorial:ℝ) = (k.factorial:ℝ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle)
  have hpow : x^j * x^(k-j) = x^k := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [Nat.choose_symm hle]
  push_cast [leftTerm, expTerm]
  have hjf : (j.factorial:ℝ) ≠ 0 := by positivity
  have hkf : ((k-j).factorial:ℝ) ≠ 0 := by positivity
  have hfac : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t*(n.choose j:ℝ)*x^k) hV,
    congrArg (fun t : ℝ => t*(n.choose j:ℝ)*(k.factorial:ℝ)) hpow]

theorem factorial_weighted_series (n : ℕ) (x : ℝ) :
    HasSum (fun k : ℕ => ((n+k).factorial:ℝ)*x^k /
      ((n.factorial:ℝ)*(k.factorial:ℝ)^2)) (laguerre x n*Real.exp x) := by
  have hA : Summable (fun j => ‖leftTerm n x j‖) := by
    refine summable_of_ne_finset_zero (s := Finset.range (n+1)) (fun j hj => ?_)
    simp [leftTerm_zero n x j hj]
  have hsum : (∑' j, leftTerm n x j) = laguerre x n :=
    tsum_eq_sum (s := Finset.range (n+1)) (leftTerm_zero n x)
  have h := hasSum_sum_range_mul_of_summable_norm hA (expTerm_summable_norm x)
  rw [hsum, (expTerm_hasSum x).tsum_eq] at h
  refine h.congr_fun (fun k => ?_)
  rw [cauchy_choose]
  have hfac : ((n+k).choose k:ℝ)*(k.factorial:ℝ)*(n.factorial:ℝ) =
      ((n+k).factorial:ℝ) := by
    have hh := Nat.choose_mul_factorial_mul_factorial (n := n+k) (k := k) (by omega)
    rw [show n+k-k=n by omega] at hh
    exact_mod_cast hh
  rw [← hfac, expTerm]
  have hn : (n.factorial:ℝ) ≠ 0 := by positivity
  have hk : (k.factorial:ℝ) ≠ 0 := by positivity
  field_simp


end OMA.FejerFactorialSeries

/-! The exact Laguerre integral against the Bessel power series. -/
namespace OMA.FejerBesselIntegral

open MeasureTheory Set
open OMA.FejerLaguerreGenerating OMA.FejerFactorialSeries OMA.FejerGammaIntegrals

noncomputable def besselKernel (x t : ℝ) : ℝ :=
  ∑' k : ℕ, ((-x)*t)^k / (k.factorial:ℝ)^2

private theorem natGamma_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t)*t^n) (Ioi 0) := by
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using
    Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)

private theorem natGamma_integral (n : ℕ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-t)*t^n) = (n.factorial:ℝ) := by
  have h := Real.Gamma_nat_eq_factorial n
  rw [Real.Gamma_eq_integral (show 0<(n:ℝ)+1 by positivity)] at h
  simpa only [add_sub_cancel_right,Real.rpow_natCast] using h

private noncomputable def term (n : ℕ) (x : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ((-x)^k / ((n.factorial:ℝ)*(k.factorial:ℝ)^2)) * (Real.exp (-t)*t^(n+k))

private theorem term_integrable (n : ℕ) (x : ℝ) (k : ℕ) :
    IntegrableOn (term n x k) (Ioi 0) :=
  (natGamma_integrable (n+k)).const_mul _

private theorem term_integral (n : ℕ) (x : ℝ) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), term n x k t) =
      ((n+k).factorial:ℝ)*(-x)^k / ((n.factorial:ℝ)*(k.factorial:ℝ)^2) := by
  unfold term
  rw [integral_const_mul, natGamma_integral]
  ring

private theorem term_norm_integral (n : ℕ) (x : ℝ) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), ‖term n x k t‖) =
      ((n+k).factorial:ℝ)*|x|^k / ((n.factorial:ℝ)*(k.factorial:ℝ)^2) := by
  calc
    _ =
      ∫ t in Ioi (0:ℝ), (|x|^k/((n.factorial:ℝ)*(k.factorial:ℝ)^2))*(Real.exp (-t)*t^(n+k)) := by
        refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
        have ht' : 0 ≤ t := ht.le
        simp [term, Real.norm_eq_abs, abs_of_nonneg ht']
    _ = _ := by rw [integral_const_mul,natGamma_integral]; ring

theorem laguerre_bessel_integral (n : ℕ) (x : ℝ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t * besselKernel x t) =
      laguerre (-x) n * Real.exp (-x) := by
  have hn : Summable (fun k => ∫ t in Ioi (0:ℝ), ‖term n x k t‖) := by
    simp_rw [term_norm_integral]
    exact (factorial_weighted_series n |x|).summable
  have h := integral_tsum_of_summable_integral_norm (term_integrable n x) hn
  have he (t : ℝ) : gammaDensity n t * besselKernel x t = ∑' k, term n x k t := by
    rw [besselKernel, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [gammaDensity, term, mul_pow, pow_add]
    ring
  simp_rw [he]
  rw [← h]
  simp_rw [term_integral]
  exact (factorial_weighted_series n (-x)).tsum_eq


end OMA.FejerBesselIntegral

/-! Angular integral for the Bessel kernel and the uniform bound it gives. -/
namespace OMA.FejerBesselAngular

open MeasureTheory Set
open OMA.FejerBesselIntegral

private theorem cosine_even_moment (n : ℕ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos θ^(2*n)) =
      Real.pi*((2*n).factorial:ℝ)/(4^n*(n.factorial:ℝ)^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega, integral_cos_pow, Real.sin_zero, Real.sin_pi,
      mul_zero,mul_zero,sub_self,zero_div,zero_add,ih]
    simp only [show 2*n+2=(2*n+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    field_simp
    ring

private noncomputable def cosTerm (z : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  (-1:ℝ)^k*(z*Real.cos θ)^(2*k)/((2*k).factorial:ℝ)

private theorem cosTerm_continuous (z : ℝ) (k : ℕ) : Continuous (cosTerm z k) := by
  unfold cosTerm
  fun_prop

private theorem cosTerm_bound_pointwise (z : ℝ) (k : ℕ) (θ : ℝ) :
    ‖cosTerm z k θ‖ ≤ |z|^(2*k)/((2*k).factorial:ℝ) := by
  have h : |z*Real.cos θ| ≤ |z| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg z)
  simp only [cosTerm, Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    Nat.abs_cast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by simpa [abs_mul] using h) _) (by positivity)

private theorem cosTerm_integral_norm_bound (z : ℝ) (k : ℕ) :
    (∫ θ in Ioc (0:ℝ) Real.pi, ‖cosTerm z k θ‖) ≤
      Real.pi * (|z|^(2*k)/((2*k).factorial:ℝ)) := by
  have hF := (cosTerm_continuous z k).norm.intervalIntegrable (μ := volume) 0 Real.pi
  have hc : Continuous (fun _ : ℝ => |z|^(2*k)/((2*k).factorial:ℝ)) := continuous_const
  have hG := hc.intervalIntegrable (μ := volume) 0 Real.pi
  have h := intervalIntegral.integral_mono_on Real.pi_pos.le hF hG
    (fun θ _ => cosTerm_bound_pointwise z k θ)
  rw [intervalIntegral.integral_of_le Real.pi_pos.le] at h
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using h

private theorem cosTerm_integral_norm_summable (z : ℝ) :
    Summable (fun k => ∫ θ in Ioc (0:ℝ) Real.pi, ‖cosTerm z k θ‖) := by
  have hk := (NormedSpace.expSeries_div_hasSum_exp |z|).summable.comp_injective
    (mul_right_injective₀ (two_ne_zero' ℕ))
  have hs : Summable (fun k : ℕ => Real.pi * (|z|^(2*k)/((2*k).factorial:ℝ))) := hk.mul_left _
  refine hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun k => cosTerm_integral_norm_bound z k)

private theorem cosTerm_integral (z : ℝ) (k : ℕ) :
    (∫ θ in Ioc (0:ℝ) Real.pi, cosTerm z k θ) =
      Real.pi*((-1:ℝ)^k*z^(2*k)/(4^k*(k.factorial:ℝ)^2)) := by
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
  have hf : cosTerm z k = fun θ => ((-1:ℝ)^k*z^(2*k)/((2*k).factorial:ℝ))*Real.cos θ^(2*k) := by
    funext θ
    rw [cosTerm, mul_pow]
    ring
  rw [hf, intervalIntegral.integral_const_mul, cosine_even_moment]
  have hfac : ((2*k).factorial:ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def besselAngular (z : ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..Real.pi, Real.cos (z*Real.cos θ)) / Real.pi

theorem besselAngular_series (z : ℝ) :
    besselAngular z = ∑' k : ℕ, (-1:ℝ)^k*z^(2*k)/(4^k*(k.factorial:ℝ)^2) := by
  unfold besselAngular
  rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  have he (θ : ℝ) : Real.cos (z*Real.cos θ) = ∑' k, cosTerm z k θ :=
    Real.cos_eq_tsum (z*Real.cos θ)
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm
    (fun k => ((cosTerm_continuous z k).intervalIntegrable (μ := volume) 0 Real.pi).1)
    (cosTerm_integral_norm_summable z)]
  simp_rw [cosTerm_integral]
  rw [tsum_mul_left, mul_div_cancel_left₀ _ Real.pi_ne_zero]

theorem besselKernel_eq_angular {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    besselKernel x t = besselAngular (2*Real.sqrt (x*t)) := by
  rw [besselAngular_series,besselKernel]
  refine tsum_congr (fun k => ?_)
  have h : (2*Real.sqrt (x*t))^2 = 4*(x*t) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx ht)]
    ring
  rw [pow_mul, h, mul_pow 4, show (-x)*t=(-1)*(x*t) by ring, mul_pow (-1)]
  have h4 : (4:ℝ)^k ≠ 0 := by positivity
  field_simp

theorem besselAngular_abs_le_one (z : ℝ) : |besselAngular z| ≤ 1 := by
  rw [besselAngular, abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := Real.pi) (f := fun θ => Real.cos (z*Real.cos θ))
    (C := 1) (fun θ _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (z*Real.cos θ))
  simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using h


end OMA.FejerBesselAngular

/-! A normalized complex Gaussian integral for the leading Bessel asymptotic. -/
namespace OMA.FejerGaussianLimit

open Filter Topology MeasureTheory Set Complex

private theorem real_mul_cpow {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ((r : ℂ) * z)^w = (r : ℂ)^w * z^w := by
  have hrc : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  rw [cpow_def_of_ne_zero (mul_ne_zero hrc hz), log_ofReal_mul hr hz,
    cpow_def_of_ne_zero hrc, cpow_def_of_ne_zero hz, ofReal_log hr.le, add_mul, exp_add]

private theorem ofReal_sqrt_eq_cpow {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) = (r : ℂ)^(1/2 : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hr]
  push_cast
  rfl

noncomputable def gaussian (s : ℝ) : ℂ :=
  ∫ u in Ioi (0:ℝ), Complex.exp (-((1+(s:ℂ)*I)/2)*(u:ℂ)^2)

theorem normalized_gaussian_eq {s : ℝ} (hs : 0 < s) :
    (Real.sqrt s : ℂ)*gaussian s =
      ((2*(Real.pi:ℂ))/((s⁻¹:ℝ)+I))^(1/2:ℂ)/2 := by
  have hb : 0 < (((1+(s:ℂ)*I)/2) : ℂ).re := by
    rw [← Complex.ofReal_ofNat]
    simp [Complex.mul_re]
  have hs' : (s:ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hd : ((s⁻¹:ℝ):ℂ)+I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have h1 : (1+(s:ℂ)*I)/2 = (s:ℂ)*(((s⁻¹:ℝ):ℂ)+I)/2 := by
    push_cast
    field_simp
  have h2 : (2*(Real.pi:ℂ))/(((s⁻¹:ℝ):ℂ)+I) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) hd
  have h3 : (Real.pi:ℂ)/((1+(s:ℂ)*I)/2) =
      ((s⁻¹:ℝ):ℂ)*((2*(Real.pi:ℂ))/(((s⁻¹:ℝ):ℂ)+I)) := by
    rw [h1]
    push_cast
    field_simp
  rw [gaussian, integral_gaussian_complex_Ioi hb, h3, real_mul_cpow (inv_pos.mpr hs) h2,
    ← ofReal_sqrt_eq_cpow (inv_nonneg.mpr hs.le), ← mul_div_assoc, ← mul_assoc,
    ← ofReal_mul, ← Real.sqrt_mul hs.le, mul_inv_cancel₀ hs.ne', Real.sqrt_one, ofReal_one, one_mul]

private theorem gaussian_limit_value :
    ((2*(Real.pi:ℂ))/I)^(1/2:ℂ)/2 =
      (Real.sqrt (Real.pi/2):ℂ)*Complex.exp (-I*(Real.pi:ℂ)/4) := by
  rw [div_eq_mul_inv _ I, inv_I]
  have hbase : 2*(Real.pi:ℂ)*(-I) = (↑(2*Real.pi):ℂ)*(-I) := by push_cast; rfl
  rw [hbase, real_mul_cpow (by positivity) (neg_ne_zero.mpr I_ne_zero),
    ← ofReal_sqrt_eq_cpow (by positivity), cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero),
    log_neg_I]
  rw [show -(↑Real.pi / 2) * I * (1 / 2) = -I * (Real.pi:ℂ) / 4 by ring]
  have h : Real.sqrt (2*Real.pi) = 2*Real.sqrt (Real.pi/2) := by
    calc
      Real.sqrt (2*Real.pi) = Real.sqrt (2^2*(Real.pi/2)) := by congr 1; ring
      _ = 2*Real.sqrt (Real.pi/2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]
  push_cast
  ring

theorem normalized_gaussian_tendsto :
    Tendsto (fun s : ℝ => (Real.sqrt s : ℂ)*gaussian s) atTop
      (𝓝 ((Real.sqrt (Real.pi/2):ℂ)*Complex.exp (-I*(Real.pi:ℂ)/4))) := by
  have hi : Tendsto (fun s : ℝ => ((s⁻¹:ℝ):ℂ)+I) atTop (𝓝 I) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa using h.add_const I
  have hz : (2*(Real.pi:ℂ))/I ∈ slitPlane := by
    right
    simp [div_eq_mul_inv, Complex.mul_im, Complex.mul_re, Real.pi_ne_zero]
  have h := ((continuousAt_cpow_const (b := (1/2:ℂ)) hz).tendsto.comp
    (tendsto_const_nhds.div hi I_ne_zero)).div_const 2
  rw [gaussian_limit_value] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  exact (normalized_gaussian_eq hs).symm


end OMA.FejerGaussianLimit

/-! Quadratic phase coordinates for the half-angle Bessel integral. -/
namespace OMA.FejerBesselQuadratic

open Set MeasureTheory
open OMA.FejerBesselAngular

noncomputable def amplitude (u : ℝ) : ℝ := (Real.sqrt (1-u^2/4))⁻¹

noncomputable def phase (s u : ℝ) : ℂ := Complex.exp (-Complex.I*(s:ℂ)*(u:ℂ)^2/2)

private theorem half_angle (s : ℝ) :
    (∫ θ in (0:ℝ)..Real.pi, Real.cos (s*Real.cos θ)) =
      2*(∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (s*Real.cos θ)) := by
  let f (θ : ℝ) := Real.cos (s*Real.cos θ)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : (fun θ => f (Real.pi-θ)) = f := by
    funext θ
    simp [f, Real.cos_pi_sub, mul_neg, Real.cos_neg]
  have hb := intervalIntegral.integral_comp_sub_left (f := f) (a := (0:ℝ))
    (b := Real.pi/2) Real.pi
  rw [hf, sub_zero, show Real.pi-Real.pi/2 = Real.pi/2 by ring] at hb
  change (∫ θ in (0:ℝ)..Real.pi, f θ) = 2*(∫ θ in (0:ℝ)..(Real.pi/2), f θ)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), ← hb]
  ring

theorem cutoff_pos : 0 < Real.sqrt 2 := by positivity

theorem amplitude_denom_pos {u : ℝ} (hu : u ∈ Icc (0:ℝ) (Real.sqrt 2)) :
    0 < 1-u^2/4 := by
  have h2 : u^2 ≤ 2 := by
    calc
      u^2 ≤ (Real.sqrt 2)^2 := pow_le_pow_left₀ hu.1 hu.2 _
      _ = 2 := Real.sq_sqrt (by norm_num)
  linarith

theorem amplitude_continuousOn : ContinuousOn amplitude (Icc (0:ℝ) (Real.sqrt 2)) := by
  unfold amplitude
  have hc : Continuous (fun u : ℝ => Real.sqrt (1-u^2/4)) := by fun_prop
  exact hc.continuousOn.inv₀ (fun u hu => (Real.sqrt_pos.2 (amplitude_denom_pos hu)).ne')

private theorem quadratic_substitution (s : ℝ) :
    (∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (s*Real.cos θ)) =
      ∫ u in (0:ℝ)..Real.sqrt 2, Real.cos (s*(1-u^2/2))*amplitude u := by
  let f (θ : ℝ) := 2*Real.sin (θ/2)
  let f' (θ : ℝ) := Real.cos (θ/2)
  let g (u : ℝ) := Real.cos (s*(1-u^2/2))*amplitude u
  have hpi : 0 ≤ Real.pi/2 := by positivity
  have hf (θ : ℝ) : HasDerivAt f (f' θ) θ := by
    have h := (((Real.hasDerivAt_sin (θ/2)).comp θ ((hasDerivAt_id θ).div_const 2)).const_mul 2)
    have he : 2 * (Real.cos (θ/2) * (2:ℝ)⁻¹) = Real.cos (θ/2) := by ring
    simpa [f,f',Function.comp_def,he] using h
  have hc : Continuous f' := by unfold f'; fun_prop
  have himage : f '' uIcc 0 (Real.pi/2) ⊆ Icc 0 (Real.sqrt 2) := by
    rw [uIcc_of_le hpi]
    rintro u ⟨θ,hθ,rfl⟩
    have hpos : 0 ≤ Real.sin (θ/2) := Real.sin_nonneg_of_nonneg_of_le_pi
      (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
    have hupper : Real.sin (θ/2) ≤ Real.sin (Real.pi/4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hθ.1, Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith [hθ.2])
    rw [Real.sin_pi_div_four] at hupper
    exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
  have hcos : Continuous (fun u : ℝ => Real.cos (s*(1-u^2/2))) := by fun_prop
  have hg : ContinuousOn g (f '' uIcc 0 (Real.pi/2)) :=
    (hcos.continuousOn.mul amplitude_continuousOn).mono himage
  have h := intervalIntegral.integral_comp_mul_deriv' (fun θ _ => hf θ) hc.continuousOn hg
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f (Real.pi/2) = Real.sqrt 2 := by
    unfold f
    rw [show Real.pi/2/2=Real.pi/4 by ring, Real.sin_pi_div_four]
    ring
  rw [h0, h1] at h
  change (∫ θ in (0:ℝ)..(Real.pi/2), Real.cos (s*Real.cos θ)) = ∫ u in (0:ℝ)..Real.sqrt 2, g u
  rw [← h]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hpi]
  intro θ hθ
  have hcp : 0 < Real.cos (θ/2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hden : Real.sqrt (1-(f θ)^2/4) = Real.cos (θ/2) := by
    have hs := Real.sin_sq_add_cos_sq (θ/2)
    rw [show 1-(f θ)^2/4=(Real.cos (θ/2))^2 by unfold f; nlinarith]
    exact Real.sqrt_sq hcp.le
  have hphase : 1-(f θ)^2/2 = Real.cos θ := by
    rw [show θ=2*(θ/2) by ring, Real.cos_two_mul']
    unfold f
    rw [show 2*(θ/2)/2 = θ/2 by ring]
    nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
  simp [g, f', amplitude, hden, hphase, hcp.ne']

theorem phase_continuous (s : ℝ) : Continuous (phase s) := by unfold phase; fun_prop

theorem besselAngular_quadratic (s : ℝ) :
    besselAngular s = (2/Real.pi) *
      (Complex.exp (Complex.I*(s:ℂ)) *
        (∫ u in (0:ℝ)..Real.sqrt 2, phase s u*(amplitude u:ℂ))).re := by
  rw [besselAngular, half_angle, quadratic_substitution]
  let f (u : ℝ) : ℂ := Complex.exp (Complex.I*(s:ℂ))*(phase s u*(amplitude u:ℂ))
  have hc : ContinuousOn f (uIcc (0:ℝ) (Real.sqrt 2)) := by
    rw [uIcc_of_le cutoff_pos.le]
    exact continuousOn_const.mul ((phase_continuous s).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn amplitude_continuousOn))
  have hI := intervalIntegral.intervalIntegral_re (𝕜 := ℂ) (hc.intervalIntegrable (μ := volume))
  change (∫ u in (0:ℝ)..Real.sqrt 2, (f u).re) = (∫ u in (0:ℝ)..Real.sqrt 2, f u).re at hI
  have he (u : ℝ) : (f u).re = Real.cos (s*(1-u^2/2))*amplitude u := by
    unfold f phase
    rw [← mul_assoc, ← Complex.exp_add]
    have he' : Complex.I*(s:ℂ)+ -(Complex.I)*(s:ℂ)*(u:ℂ)^2/2 =
        ((s*(1-u^2/2):ℝ):ℂ)*Complex.I := by push_cast; ring
    rw [he', Complex.mul_re, Complex.exp_ofReal_mul_I_re]
    simp
  simp_rw [← he]
  rw [hI]
  unfold f
  rw [intervalIntegral.integral_const_mul]
  ring


end OMA.FejerBesselQuadratic

/-! Bounds from a single integration by parts in quadratic phase coordinates. -/
namespace OMA.FejerBesselErrors

open Complex Filter Topology MeasureTheory Set Asymptotics
open OMA.FejerBesselQuadratic

noncomputable def damping (u : ℝ) : ℂ := Complex.exp (-(u:ℂ)^2/2)

private noncomputable def allowed : Set ℝ := {u | 0 < 1-u^2/4}

private theorem allowed_open : IsOpen allowed := by
  have hc : Continuous (fun u : ℝ => 1-u^2/4) := by fun_prop
  exact isOpen_Ioi.preimage hc

private theorem interval_allowed : uIcc (0:ℝ) (Real.sqrt 2) ⊆ allowed := by
  rw [uIcc_of_le cutoff_pos.le]
  exact fun _ hu => amplitude_denom_pos hu

private noncomputable def residual (u : ℝ) : ℂ :=
  (↑(u/(4*Real.sqrt (1-u^2/4)*(1+Real.sqrt (1-u^2/4)))):ℂ) +
    (u:ℂ)/2 * dslope Complex.exp 0 (-(u:ℂ)^2/2)

private theorem dslope_exp_contDiff :
    ContDiff ℂ 1 (dslope Complex.exp (0:ℂ)) := by
  have h := (Complex.differentiableOn_dslope (c := (0:ℂ)) Filter.univ_mem).mpr
    Complex.differentiable_exp.differentiableOn
  exact (differentiableOn_univ.mp h).contDiff

private theorem residual_contDiff : ContDiffOn ℝ 1 residual allowed := by
  let b (u : ℝ) := 1-u^2/4
  have hb : ContDiff ℝ 1 b := by unfold b; fun_prop
  have hs : ContDiffOn ℝ 1 (fun u => Real.sqrt (b u)) allowed :=
    hb.contDiffOn.sqrt (fun _ h => (show 0 < b _ from h).ne')
  have hh := ((contDiff_id.contDiffOn (s := allowed)).div
    (((contDiff_const (c := (4:ℝ))).contDiffOn.mul hs).mul
      (contDiff_const.contDiffOn.add hs))
    (fun u hu => by have h := Real.sqrt_pos.2 (show 0 < b u from hu); positivity) :
    ContDiffOn ℝ 1 (fun u => u/(4*Real.sqrt (b u)*(1+Real.sqrt (b u)))) allowed)
  have hleft := Complex.ofRealCLM.contDiff.comp_contDiffOn hh
  have hcast : ContDiff ℝ 1 ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hc : ContDiff ℝ 1 (fun u : ℝ => -(u:ℂ)^2/2) := (hcast.pow 2).neg.div_const 2
  have hright := (dslope_exp_contDiff.restrict_scalars ℝ).comp hc
  have hcoef : ContDiff ℝ 1 (fun u : ℝ => (u:ℂ)/2) := hcast.div_const 2
  exact hleft.add (hcoef.mul hright).contDiffOn

private theorem damping_residual {u : ℝ} (hu : u ∈ allowed) :
    (amplitude u : ℂ) - damping u = (u:ℂ)*residual u := by
  by_cases h0 : u = 0
  · simp [h0,amplitude,damping]
  have huc : (u:ℂ) ≠ 0 := ofReal_ne_zero.mpr h0
  have hy : (-(u:ℂ)^2/2) ≠ 0 := by exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 huc)) (by norm_num)
  have hp : 0 < Real.sqrt (1-u^2/4) := Real.sqrt_pos.2 hu
  have hsq := Real.sq_sqrt (show 0 ≤ 1-u^2/4 from le_of_lt hu)
  have hR : amplitude u - 1 =
      u*(u/(4*Real.sqrt (1-u^2/4)*(1+Real.sqrt (1-u^2/4)))) := by
    let r := Real.sqrt (1-u^2/4)
    change r⁻¹-1=u*(u/(4*r*(1+r)))
    have hr : 0 < r := hp
    have hr2 : r^2 = 1-u^2/4 := hsq
    have hne : 1+r ≠ 0 := by positivity
    field_simp [hr.ne',hne]
    nlinarith
  rw [residual, dslope_of_ne _ hy, slope_def_field, sub_zero, Complex.exp_zero]
  have he : (u:ℂ)*((u:ℂ)/2*((damping u-1)/(-(u:ℂ)^2/2))) = 1-damping u := by
    field_simp [huc]
    ring
  change (amplitude u : ℂ)-damping u =
    (u:ℂ)*(↑(u/(4*Real.sqrt (1-u^2/4)*(1+Real.sqrt (1-u^2/4))))+
      (u:ℂ)/2*((damping u-1)/(-(u:ℂ)^2/2)))
  rw [mul_add, he, ← Complex.ofReal_mul, ← hR, Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem phase_norm (s u : ℝ) : ‖phase s u‖ = 1 := by
  rw [phase, Complex.norm_exp]
  rw [show -(I)*(s:ℂ)*(u:ℂ)^2/2 = ((-s*u^2/2:ℝ):ℂ)*I by push_cast; ring]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

theorem phase_derivative (s u : ℝ) :
    HasDerivAt (phase s) (-(I)*(s:ℂ)*(u:ℂ)*phase s u) u := by
  have hp := ((hasDerivAt_pow 2 (u:ℂ)).const_mul (-(I)*(s:ℂ))).div_const 2
  have h := ((Complex.hasDerivAt_exp (-(I)*(s:ℂ)*(u:ℂ)^2/2)).comp (u:ℂ) hp).comp_ofReal
  convert h using 1
  · rfl
  · simp only [Nat.cast_ofNat, pow_one, Nat.reduceSub, phase]
    ring

theorem finite_error_isBigO :
    (fun s : ℝ => ∫ u in (0:ℝ)..Real.sqrt 2, phase s u*((amplitude u:ℂ)-damping u))
      =O[atTop] (fun s : ℝ => s⁻¹) := by
  let A := Real.sqrt 2
  let g := deriv residual
  have hg : ContinuousOn g (uIcc 0 A) :=
    (residual_contDiff.continuousOn_deriv_of_isOpen allowed_open le_rfl).mono interval_allowed
  let C := ‖residual A‖+‖residual 0‖+∫ u in (0:ℝ)..A, ‖g u‖
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  let f (u : ℝ) := phase s u*((amplitude u:ℂ)-damping u)
  let B := -(I)*(s:ℂ)
  let p' (u : ℝ) := B*(u:ℂ)*phase s u
  have hD (u : ℝ) (hu : u ∈ uIcc (0:ℝ) A) : HasDerivAt residual (g u) u :=
    (residual_contDiff.differentiableOn one_ne_zero u (interval_allowed hu)
      |>.differentiableAt (allowed_open.mem_nhds (interval_allowed hu))).hasDerivAt
  have hp' : Continuous p' := by unfold p'; have := phase_continuous s; fun_prop
  have hb : ‖B‖ = s := by simp [B, Real.norm_eq_abs, abs_of_pos hs]
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := (0:ℝ)) (b := A) hD (fun u _ => phase_derivative s u)
    hg.intervalIntegrable (hp'.intervalIntegrable _ _)
  have hmul : (∫ u in (0:ℝ)..A, residual u*p' u) = B*(∫ u in (0:ℝ)..A, f u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu
    change residual u*(B*(u:ℂ)*phase s u) = B*(phase s u*((amplitude u:ℂ)-damping u))
    rw [damping_residual (interval_allowed hu)]
    ring
  change (∫ u in (0:ℝ)..A, residual u*p' u) =
    residual A*phase s A-residual 0*phase s 0-∫ u in (0:ℝ)..A, g u*phase s u at hp
  rw [hmul] at hp
  have hnorm : ‖∫ u in (0:ℝ)..A, g u*phase s u‖ ≤ ∫ u in (0:ℝ)..A, ‖g u‖ := by
    simpa only [norm_mul, phase_norm, mul_one] using
      (intervalIntegral.norm_integral_le_integral_norm (f := fun u => g u*phase s u) cutoff_pos.le)
  have hbound : ‖B*(∫ u in (0:ℝ)..A, f u)‖ ≤ C := by
    rw [hp]
    calc
      _ ≤ ‖residual A*phase s A-residual 0*phase s 0‖+‖∫ u in (0:ℝ)..A, g u*phase s u‖ :=
        norm_sub_le _ _
      _ ≤ (‖residual A*phase s A‖+‖residual 0*phase s 0‖) + ∫ u in (0:ℝ)..A, ‖g u‖ :=
        add_le_add (norm_sub_le _ _) hnorm
      _ = C := by simp [C, phase_norm]
  rw [norm_mul, hb, mul_comm] at hbound
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_mul_inv]
  exact (le_div_iff₀ hs).2 hbound


end OMA.FejerBesselErrors

/-! Integration by parts bounds the tail omitted from the Gaussian comparison. -/
namespace OMA.FejerBesselTail

open Complex Filter Topology MeasureTheory Set Asymptotics
open OMA.FejerBesselQuadratic OMA.FejerBesselErrors

private noncomputable def tailRatio (u : ℝ) : ℂ := damping u/(u:ℂ)

private noncomputable def tailRatioDeriv (u : ℝ) : ℂ := -damping u*(1+((u:ℂ)^2)⁻¹)

theorem damping_norm (u : ℝ) : ‖damping u‖ = Real.exp (-(1/2)*(u^2)) := by
  rw [damping, Complex.norm_exp]
  congr 1
  rw [show -(u:ℂ)^2/2 = ((-(1/2)*(u^2):ℝ):ℂ) by push_cast; ring, Complex.ofReal_re]

theorem damping_continuous : Continuous damping := by unfold damping; fun_prop

private theorem damping_hasDerivAt (u : ℝ) : HasDerivAt damping (-(u:ℂ)*damping u) u := by
  have hp := ((hasDerivAt_pow 2 (u:ℂ)).neg.div_const 2)
  have h := ((Complex.hasDerivAt_exp (-(u:ℂ)^2/2)).comp (u:ℂ) hp).comp_ofReal
  convert h using 1
  · rfl
  · simp only [damping, Nat.cast_ofNat, pow_one, Nat.reduceSub]
    ring

private theorem tailRatio_hasDerivAt {u : ℝ} (hu : 0 < u) :
    HasDerivAt tailRatio (tailRatioDeriv u) u := by
  have h0 : (u:ℂ) ≠ 0 := ofReal_ne_zero.2 hu.ne'
  have h := (damping_hasDerivAt u).div ((hasDerivAt_id (u:ℂ)).comp_ofReal) h0
  convert h using 1 <;> first
  | rfl
  | unfold tailRatioDeriv
    simp only [id_eq]
    field_simp [h0]
    ring

private theorem tailRatioDeriv_bound {A u : ℝ} (hA : 0 < A) (hu : A ≤ u) :
    ‖tailRatioDeriv u‖ ≤ (1+(A^2)⁻¹)*‖damping u‖ := by
  have hu' := hA.trans_le hu
  rw [tailRatioDeriv, norm_mul, norm_neg, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := norm_add_le (1:ℂ) (((u:ℂ)^2)⁻¹)
  simp only [norm_one, norm_inv, norm_pow, norm_real, Real.norm_of_nonneg hu'.le] at h
  exact h.trans (add_le_add_right
    (inv_anti₀ (pow_pos hA _) (pow_le_pow_left₀ hA.le hu 2)) _)

private theorem dampingPhase_integrable (A s : ℝ) :
    IntegrableOn (fun u : ℝ => damping u*phase s u) (Ioi A) := by
  have hnorm : IntegrableOn (fun u : ℝ => ‖damping u * phase s u‖) (Ioi A) := by
    simp_rw [norm_mul,phase_norm,mul_one,damping_norm]
    exact (integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).integrableOn
  have hc := damping_continuous.mul (phase_continuous s)
  exact (integrable_norm_iff hc.aestronglyMeasurable).1 hnorm

private theorem tailRatioDeriv_integrable {A : ℝ} (hA : 0 < A) (s : ℝ) :
    IntegrableOn (fun u : ℝ => tailRatioDeriv u*phase s u) (Ioi A) := by
  have hG : IntegrableOn (fun u : ℝ => (1+(A^2)⁻¹)*‖damping u‖) (Ioi A) := by
    simp_rw [damping_norm]
    exact ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).const_mul _).integrableOn
  have hmeas : Measurable (fun u : ℝ => tailRatioDeriv u*phase s u) := by
    unfold tailRatioDeriv
    unfold damping phase
    fun_prop
  apply hG.mono' hmeas.aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
  filter_upwards with u hu
  rw [norm_mul,phase_norm,mul_one]
  exact tailRatioDeriv_bound hA (mem_Ioi.mp hu).le

private theorem tailRatio_phase_tendsto (s : ℝ) :
    Tendsto (tailRatio * phase s) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hp : Tendsto (fun u : ℝ => -(1/2)*u^2) atTop atBot :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).const_mul_atTop_of_neg (by norm_num)
  have hex := Real.tendsto_exp_atBot.comp hp
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun u : ℝ => Real.exp (-(1/2)*u^2)) ?_ hex
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  simp only [Pi.mul_apply, tailRatio,norm_mul,phase_norm,mul_one,norm_div,norm_real,
    Real.norm_of_nonneg (zero_le_one.trans hu),damping_norm]
  exact div_le_self (by positivity) hu

theorem tail_error_isBigO {A : ℝ} (hA : 0 < A) :
    (fun s : ℝ => ∫ u in Ioi A, damping u*phase s u) =O[atTop] (fun s : ℝ => s⁻¹) := by
  let C := ‖tailRatio A‖ + ∫ u in Ioi A, (1+(A^2)⁻¹)*‖damping u‖
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  let B := -(I)*(s:ℂ)
  let p' (u : ℝ) := B*(u:ℂ)*phase s u
  have hproduct {u : ℝ} (hu : u ∈ Ioi A) :
      (tailRatio * p') u = B*(damping u*phase s u) := by
    have huc : (u:ℂ) ≠ 0 := ofReal_ne_zero.2 (hA.trans (mem_Ioi.mp hu)).ne'
    change damping u/(u:ℂ)*(B*(u:ℂ)*phase s u) = B*(damping u*phase s u)
    field_simp
  have hae : (tailRatio * p') =ᵐ[volume.restrict (Ioi A)]
      (fun u => B*(damping u*phase s u)) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ hu => hproduct hu)
  have hl : IntegrableOn (tailRatio * p') (Ioi A) :=
    ((dampingPhase_integrable A s).const_mul B).congr hae.symm
  have hr : IntegrableOn (tailRatioDeriv * phase s) (Ioi A) := tailRatioDeriv_integrable hA s
  have hcont : ContinuousAt (tailRatio * phase s) A := by
    exact (damping_continuous.continuousAt.div Complex.continuous_ofReal.continuousAt
      (ofReal_ne_zero.2 hA.ne')).mul (phase_continuous s).continuousAt
  have hparts := integral_Ioi_mul_deriv_eq_deriv_mul (a := A)
    (fun _ hu => tailRatio_hasDerivAt (hA.trans (mem_Ioi.mp hu)))
    (fun u _ => phase_derivative s u) hl hr
    hcont.continuousWithinAt.tendsto (tailRatio_phase_tendsto s)
  rw [show (∫ u in Ioi A, tailRatio u*p' u) = B*(∫ u in Ioi A, damping u*phase s u) from
    (integral_congr_ae hae).trans (integral_const_mul _ _)] at hparts
  have habs : ‖∫ u in Ioi A, tailRatioDeriv u*phase s u‖ ≤
      ∫ u in Ioi A, (1+(A^2)⁻¹)*‖damping u‖ := by
    apply norm_integral_le_of_norm_le
    · simp_rw [damping_norm]
      exact ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1/2:ℝ))).const_mul _).integrableOn
    · refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
      filter_upwards with u hu
      rw [norm_mul,phase_norm,mul_one]
      exact tailRatioDeriv_bound hA (mem_Ioi.mp hu).le
  have hbound : ‖B * (∫ u in Ioi A, damping u*phase s u)‖ ≤ C := by
    rw [hparts, zero_sub]
    calc
      _ ≤ ‖-(tailRatio * phase s) A‖ + ‖∫ u in Ioi A, tailRatioDeriv u*phase s u‖ :=
        norm_sub_le _ _
      _ ≤ C := by
        simp only [Pi.mul_apply, norm_neg, norm_mul,phase_norm,mul_one,C]
        exact add_le_add_right habs _
  have hb : ‖B‖ = s := by simp [B, Real.norm_eq_abs, abs_of_pos hs]
  rw [norm_mul, hb, mul_comm] at hbound
  rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_mul_inv]
  exact (le_div_iff₀ hs).2 hbound


end OMA.FejerBesselTail

/-! Leading oscillatory asymptotic for the zeroth Bessel function. -/
namespace OMA.FejerBesselAsymptotic

open Complex Filter Topology MeasureTheory Set Asymptotics
open OMA.FejerBesselQuadratic OMA.FejerBesselErrors OMA.FejerBesselTail
open OMA.FejerGaussianLimit OMA.FejerBesselAngular

private noncomputable def quadraticIntegral (s : ℝ) : ℂ :=
  ∫ u in (0:ℝ)..Real.sqrt 2, phase s u*(amplitude u:ℂ)

private theorem quadraticIntegral_error (s : ℝ) :
    quadraticIntegral s - gaussian s =
      (∫ u in (0:ℝ)..Real.sqrt 2, phase s u*((amplitude u:ℂ)-damping u)) -
      ∫ u in Ioi (Real.sqrt 2), damping u*phase s u := by
  let A := Real.sqrt 2
  let f (u : ℝ) := damping u*phase s u
  have he : gaussian s = ∫ u in Ioi (0:ℝ), f u := by
    unfold gaussian
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    unfold f damping phase
    rw [← Complex.exp_add]
    ring
  have hfull : Integrable f := by
    have hcont : Continuous f := damping_continuous.mul (phase_continuous s)
    apply (integrable_norm_iff hcont.aestronglyMeasurable).1
    change Integrable (fun u : ℝ => ‖f u‖)
    simp_rw [show ∀ u, ‖f u‖ = Real.exp (-(1/2)*u^2) by
      intro u
      simp only [f,norm_mul,phase_norm,mul_one,damping_norm]]
    exact integrable_exp_neg_mul_sq (by norm_num)
  rw [← Ioc_union_Ioi_eq_Ioi cutoff_pos.le, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hfull.integrableOn hfull.integrableOn,
    ← intervalIntegral.integral_of_le cutoff_pos.le] at he
  have hf : IntervalIntegrable (fun u => phase s u*(amplitude u:ℂ)) volume 0 A := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le cutoff_pos.le]
    exact (phase_continuous s).continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn amplitude_continuousOn)
  have hg : IntervalIntegrable (fun u => f u) volume 0 A :=
    (damping_continuous.mul (phase_continuous s)).intervalIntegrable _ _
  rw [he, quadraticIntegral]
  simp_rw [mul_sub, mul_comm (phase s _) (damping _)]
  rw [intervalIntegral.integral_sub hf hg]
  ring

private theorem quadraticIntegral_isBigO_error :
    (fun s => quadraticIntegral s - gaussian s) =O[atTop] (fun s : ℝ => s⁻¹) := by
  simp_rw [quadraticIntegral_error]
  exact finite_error_isBigO.sub (tail_error_isBigO cutoff_pos)

private theorem sqrt_mul_inv_tendsto :
    Tendsto (fun s : ℝ => Real.sqrt s * s⁻¹) atTop (𝓝 0) := by
  refine ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change (Real.sqrt s)⁻¹ = Real.sqrt s * s⁻¹
  have hr : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  field_simp [hs.ne',hr.ne']
  rw [Real.sq_sqrt hs.le]

private noncomputable def gaussianLimit : ℂ :=
  (Real.sqrt (Real.pi/2):ℂ)*Complex.exp (-I*(Real.pi:ℂ)/4)

private theorem normalized_quadraticIntegral_tendsto :
    Tendsto (fun s : ℝ => (Real.sqrt s : ℂ)*quadraticIntegral s) atTop (𝓝 gaussianLimit) := by
  have hsqrt : (fun s : ℝ => (Real.sqrt s : ℂ)) =O[atTop] (fun s : ℝ => Real.sqrt s) := by
    refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun s => ?_⟩
    simp
  have hsmall : Tendsto (fun s : ℝ => (Real.sqrt s : ℂ)*(quadraticIntegral s-gaussian s))
      atTop (𝓝 0) := (hsqrt.mul quadraticIntegral_isBigO_error).trans_tendsto sqrt_mul_inv_tendsto
  have h := hsmall.add normalized_gaussian_tendsto
  rw [zero_add] at h
  refine h.congr fun s => ?_
  ring

private theorem leading_constant :
    (2/Real.pi)*Real.sqrt (Real.pi/2) = Real.sqrt (2/Real.pi) := by
  have h : Real.pi/2 > 0 := by positivity
  rw [show 2/Real.pi = (Real.pi/2)⁻¹ by ring, Real.sqrt_inv]
  have hs : 0 < Real.sqrt (Real.pi/2) := Real.sqrt_pos.2 h
  field_simp [Real.pi_ne_zero, h.ne',hs.ne']
  rw [Real.sq_sqrt h.le]
  ring

theorem besselAngular_leading :
    Tendsto (fun s : ℝ => Real.sqrt s*besselAngular s -
      Real.sqrt (2/Real.pi)*Real.cos (s-Real.pi/4)) atTop (𝓝 0) := by
  have herr : Tendsto (fun s : ℝ => (Real.sqrt s : ℂ)*quadraticIntegral s-gaussianLimit)
      atTop (𝓝 0) := by
    simpa only [sub_self] using normalized_quadraticIntegral_tendsto.sub_const gaussianLimit
  have hosc : Tendsto (fun s : ℝ => Complex.exp (I*(s:ℂ))*
      ((Real.sqrt s : ℂ)*quadraticIntegral s-gaussianLimit)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := tendsto_zero_iff_norm_tendsto_zero.mp herr
    refine h.congr (fun s => ?_)
    rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h := (Complex.continuous_re.continuousAt.tendsto.comp hosc).const_mul (2/Real.pi)
  simp only [Complex.zero_re,mul_zero,Function.comp_def] at h
  refine h.congr (fun s => ?_)
  rw [besselAngular_quadratic]
  change (2/Real.pi) * (Complex.exp (I*(s:ℂ)) *
    ((Real.sqrt s : ℂ)*quadraticIntegral s-gaussianLimit)).re =
    Real.sqrt s*((2/Real.pi)*(Complex.exp (I*(s:ℂ))*quadraticIntegral s).re) -
      Real.sqrt (2/Real.pi)*Real.cos (s-Real.pi/4)
  have hfirst : (Complex.exp (I*(s:ℂ))*((Real.sqrt s:ℂ)*quadraticIntegral s)).re =
      Real.sqrt s*(Complex.exp (I*(s:ℂ))*quadraticIntegral s).re := by
    rw [mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsecond : (Complex.exp (I*(s:ℂ))*gaussianLimit).re =
      Real.sqrt (Real.pi/2)*Real.cos (s-Real.pi/4) := by
    rw [gaussianLimit, mul_left_comm, ← Complex.exp_add]
    have he : I*(s:ℂ)+ -I*(Real.pi:ℂ)/4 = ((s-Real.pi/4:ℝ):ℂ)*I := by push_cast; ring
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  rw [mul_sub, Complex.sub_re, hfirst, hsecond, ← leading_constant]
  ring


end OMA.FejerBesselAsymptotic

/-! Pointwise error for the Laguerre integral after linearizing the Bessel phase. -/
namespace OMA.FejerBesselLinearization

open Filter Topology
open OMA.FejerBesselAngular OMA.FejerBesselAsymptotic

noncomputable def quarterRoot (x : ℝ) := Real.sqrt (Real.sqrt x)

theorem quarterRoot_nonneg (x : ℝ) : 0 ≤ quarterRoot x := Real.sqrt_nonneg _

theorem quarterRoot_pos {x : ℝ} (hx : 0 < x) : 0 < quarterRoot x :=
  Real.sqrt_pos.2 (Real.sqrt_pos.2 hx)

theorem quarterRoot_fourth {x : ℝ} (hx : 0 ≤ x) : quarterRoot x^4 = x := by
  rw [quarterRoot, show (4:ℕ)=2*2 by decide, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

theorem quarterRoot_eq_rpow {x : ℝ} (hx : 0 ≤ x) : quarterRoot x = x^(1/4:ℝ) := by
  rw [quarterRoot, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

private theorem quarterRoot_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    quarterRoot x ≤ Real.sqrt x := by
  unfold quarterRoot
  apply le_trans (Real.sqrt_le_sqrt (show Real.sqrt x ≤ x by
    have hn := Real.sqrt_nonneg x
    have he := Real.sq_sqrt (show 0 ≤ x by linarith)
    have hge : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hge)]))
  rfl

noncomputable def frequency (c t : ℝ) := 2*c*Real.sqrt t

noncomputable def phaseAt (c t : ℝ) := frequency c t - Real.pi/4

noncomputable def linearPhase (c n t : ℝ) := phaseAt c n + c*((t-n)/Real.sqrt n)

noncomputable def amplitudeConst (c : ℝ) := Real.sqrt (2/Real.pi)/Real.sqrt (2*c)

theorem besselAngular_continuous : Continuous besselAngular := by
  apply (show LipschitzWith 1 besselAngular from LipschitzWith.of_dist_le_mul ?_).continuous
  intro s t
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have hcont (x : ℝ) : Continuous (fun θ : ℝ => Real.cos (x*Real.cos θ)) := by fun_prop
  rw [besselAngular,besselAngular, ← sub_div, ← intervalIntegral.integral_sub
    ((hcont s).intervalIntegrable _ _) ((hcont t).intervalIntegrable _ _),
    abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := Real.pi) (C := |s-t|)
    (f := fun θ => Real.cos (s*Real.cos θ)-Real.cos (t*Real.cos θ))
    (fun θ _ => by
      rw [Real.norm_eq_abs]
      refine (Real.abs_cos_sub_cos_le _ _).trans ?_
      rw [← sub_mul, abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg (s-t)))
  simpa [Real.norm_eq_abs, abs_of_pos Real.pi_pos] using hh

noncomputable def residualAt (c t : ℝ) :=
  quarterRoot t*besselAngular (frequency c t) - amplitudeConst c*Real.cos (phaseAt c t)

theorem amplitudeConst_pos {c : ℝ} (hc : 0 < c) : 0 < amplitudeConst c := by
  unfold amplitudeConst
  positivity

theorem residualAt_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (residualAt c) atTop (𝓝 0) := by
  have hf : Tendsto (frequency c) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop (by positivity)
  have hs : 0 < Real.sqrt (2*c) := by positivity
  have h := (besselAngular_leading.comp hf).const_mul (Real.sqrt (2*c))⁻¹
  rw [mul_zero] at h
  exact h.congr (fun t => by
    unfold residualAt amplitudeConst phaseAt frequency quarterRoot
    simp only [Function.comp_apply]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*c)]
    field_simp)

private theorem linearization_identity {c n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    phaseAt c t - linearPhase c n t =
      -c*(Real.sqrt t-Real.sqrt n)^2/Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  unfold phaseAt frequency linearPhase
  unfold phaseAt frequency
  field_simp [hs.ne']
  linear_combination (4*c)*Real.sq_sqrt ht - (4*c)*Real.sq_sqrt hn.le

private theorem root_difference_le {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    |Real.sqrt t-Real.sqrt n| ≤ |t-n|/Real.sqrt n := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have hts := Real.sqrt_nonneg t
  have he : t-n = (Real.sqrt t-Real.sqrt n)*(Real.sqrt t+Real.sqrt n) := by
    nlinarith [Real.sq_sqrt ht, Real.sq_sqrt hn.le]
  apply (le_div_iff₀ hs).2
  rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t+Real.sqrt n)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private theorem cosine_change_le {c n t : ℝ} (hc : 0 < c) (hn : 0 < n) (ht : 0 ≤ t) :
    |Real.cos (phaseAt c t)-Real.cos (linearPhase c n t)| ≤
      c*(t-n)^2/(n*Real.sqrt n) := by
  have hs := Real.sqrt_pos.2 hn
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  rw [linearization_identity hn ht, abs_div, abs_mul, abs_neg, abs_of_pos hc, abs_of_pos hs,
    abs_pow]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (root_difference_le hn ht) 2
  apply (div_le_iff₀ hs).2
  have hm : |(t-n)|^2/(Real.sqrt n)^2 = (t-n)^2/n := by
    rw [sq_abs, Real.sq_sqrt hn.le]
  rw [div_pow, hm] at hh
  have h' := mul_le_mul_of_nonneg_left hh hc.le
  convert h' using 1
  field_simp [hs.ne',hn.ne']

private theorem quarterRoot_ratio_bounds {n t : ℝ} (hn : 0 < n) (ht : n/2 ≤ t) :
    quarterRoot n / quarterRoot t ≤ 2 ∧
      |quarterRoot n / quarterRoot t - 1| ≤ 2*|t-n|/n := by
  have ht' : 0 < t := by linarith
  let r := quarterRoot n / quarterRoot t
  have hr : 0 ≤ r := div_nonneg (quarterRoot_nonneg _) (quarterRoot_nonneg _)
  have hr4 : r^4 = n/t := by
    unfold r
    rw [div_pow, quarterRoot_fourth hn.le, quarterRoot_fourth ht'.le]
  have h4 : r^4 ≤ 2 := by rw [hr4, div_le_iff₀ ht']; linarith
  have hR : r ≤ 2 := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h (by norm_num : 0 ≤ (2:ℝ)) (by decide : 4 ≠ 0)
    norm_num at hh
    linarith
  refine ⟨hR, ?_⟩
  have he : r^4-1 = (r-1)*((r+1)*(r^2+1)) := by ring
  have hP : 1 ≤ (r+1)*(r^2+1) := one_le_mul_of_one_le_of_one_le (by linarith) (by nlinarith [sq_nonneg r])
  have hI : |r-1| ≤ |r^4-1| := by
    rw [he, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (r+1)*(r^2+1))]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP (abs_nonneg (r-1))
  refine hI.trans ?_
  rw [hr4, div_sub_one ht'.ne', abs_div, abs_of_pos ht']
  apply (div_le_iff₀ ht').2
  have h := mul_le_mul_of_nonneg_left (show n ≤ 2*t by linarith) (abs_nonneg (t-n))
  rw [abs_sub_comm n t]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hn).2
  nlinarith

noncomputable def linearizedError (c n t : ℝ) :=
  quarterRoot n*besselAngular (frequency c t) - amplitudeConst c*Real.cos (linearPhase c n t)

private theorem central_error {c n t η : ℝ} (hc : 0 < c) (hn : 0 < n)
    (ht : n/2 ≤ t) (hη : |residualAt c t| ≤ η) :
    |linearizedError c n t| ≤
      2*η+2*amplitudeConst c*|t-n|/n+amplitudeConst c*c*(t-n)^2/(n*Real.sqrt n) := by
  have ht' : 0 < t := by linarith
  have hK := (amplitudeConst_pos hc).le
  let K := amplitudeConst c
  let r := quarterRoot n / quarterRoot t
  have hr : 0 ≤ r := div_nonneg (quarterRoot_nonneg _) (quarterRoot_nonneg _)
  have hratio := quarterRoot_ratio_bounds hn ht
  have he : linearizedError c n t = r*residualAt c t +
      (r-1)*K*Real.cos (phaseAt c t)+
        K*(Real.cos (phaseAt c t)-Real.cos (linearPhase c n t)) := by
    unfold linearizedError residualAt r K
    field_simp [(quarterRoot_pos ht').ne']
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg hr]
      exact mul_le_mul hratio.1 hη (abs_nonneg _) (by norm_num)
    · rw [abs_mul,abs_mul,abs_of_nonneg hK]
      have ha : |r-1| * K * |Real.cos (phaseAt c t)| ≤ |r-1| * K := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (mul_nonneg (abs_nonneg _) hK)
      exact ha.trans (by
        have hb := mul_le_mul_of_nonneg_right hratio.2 hK
        convert hb using 1; ring)
  · rw [abs_mul,abs_of_nonneg hK]
    have h := mul_le_mul_of_nonneg_left (cosine_change_le hc hn ht'.le) hK
    convert h using 1; ring

theorem linearizedError_eventual_bound {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ t > 0,
      |linearizedError c n t| ≤ 2*η +
        (2*amplitudeConst c/(n:ℝ))*|t-n| +
        ((amplitudeConst c*c+4*(1+amplitudeConst c))/((n:ℝ)*Real.sqrt (n:ℝ)))*(t-n)^2 := by
  have he := (tendsto_zero_iff_norm_tendsto_zero.mp (residualAt_tendsto hc)).eventually
    (gt_mem_nhds hη)
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  have hcast : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℕ), hcast.eventually (eventually_ge_atTop T)] with n hn hN
  intro t ht
  have hN' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hk := (amplitudeConst_pos hc).le
  have hs := Real.sqrt_pos.2 hn'
  have hs1 : 1 ≤ Real.sqrt (n:ℝ) := by simpa using Real.sqrt_le_sqrt hN'
  have hden : 0 < (n:ℝ)*Real.sqrt (n:ℝ) := by positivity
  by_cases hcentral : (n:ℝ)/2 ≤ t
  · have hres : |residualAt c t| ≤ η := by
      simpa [Real.norm_eq_abs] using (hT t (hN.trans hcentral)).le
    refine (central_error hc hn' hcentral hres).trans ?_
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show amplitudeConst c*c ≤ amplitudeConst c*c+4*(1+amplitudeConst c) by linarith) hden.le)
      (sq_nonneg (t-(n:ℝ)))
    convert add_le_add_left h (2*η+2*amplitudeConst c*|t-n|/(n:ℝ)) using 1 <;> ring
  · have hsmall : 0 < (n:ℝ)/2-t := sub_pos.mpr (lt_of_not_ge hcentral)
    have h1 : |linearizedError c n t| ≤ quarterRoot (n:ℝ)+amplitudeConst c := by
      let u := quarterRoot (n:ℝ)*besselAngular (frequency c t)
      let v := amplitudeConst c*Real.cos (linearPhase c n t)
      change |u-v| ≤ quarterRoot (n:ℝ)+amplitudeConst c
      have habs : |u-v| ≤ |u|+|v| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le u v
      refine habs.trans ?_
      unfold u v
      rw [abs_mul, abs_mul, abs_of_nonneg (quarterRoot_nonneg _), abs_of_nonneg hk]
      have hB := mul_le_mul_of_nonneg_left (besselAngular_abs_le_one (frequency c t))
        (quarterRoot_nonneg (n:ℝ))
      have hC := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (linearPhase c n t)) hk
      simp only [mul_one] at hB hC
      exact add_le_add hB hC
    have h2 : quarterRoot (n:ℝ)+amplitudeConst c ≤ (1+amplitudeConst c)*Real.sqrt (n:ℝ) := by
      have hc' := mul_le_mul_of_nonneg_left hs1 hk
      nlinarith [quarterRoot_le_sqrt_of_one_le hN']
    have h3 : (1+amplitudeConst c)*Real.sqrt (n:ℝ) ≤
        (4*(1+amplitudeConst c)/((n:ℝ)*Real.sqrt (n:ℝ)))*(t-n)^2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      have hsq : (Real.sqrt (n:ℝ))^2 = (n:ℝ) := Real.sq_sqrt hn'.le
      have hv : (n:ℝ)^2 ≤ 4*(t-n)^2 := by
        nlinarith [mul_nonneg hsmall.le (show 0 ≤ 3*(n:ℝ)/2-t by linarith)]
      have h := mul_le_mul_of_nonneg_left hv (show 0 ≤ 1+amplitudeConst c by linarith)
      calc
        _ = (1+amplitudeConst c)*(n:ℝ)*(Real.sqrt (n:ℝ))^2 := by ring
        _ = (1+amplitudeConst c)*(n:ℝ)^2 := by rw [hsq]; ring
        _ ≤ _ := by nlinarith only [h]
    refine h1.trans (h2.trans (h3.trans ?_))
    have h := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (show 4*(1+amplitudeConst c) ≤ amplitudeConst c*c+4*(1+amplitudeConst c) by linarith [mul_nonneg hk hc.le])
      hden.le) (sq_nonneg (t-(n:ℝ)))
    exact h.trans (le_add_of_nonneg_left (by positivity))


end OMA.FejerBesselLinearization

/-! Exact moments used to control the Bessel integral away from its main phase. -/
namespace OMA.FejerGammaMoments

open MeasureTheory Set
open OMA.FejerGammaIntegrals

theorem gamma_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => gammaDensity n t) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^n) (Ioi (0:ℝ)) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (s := (n:ℝ)+1) (by positivity)
  unfold gammaDensity
  exact h.div_const (n.factorial:ℝ)

theorem gamma_mul_pow (n k : ℕ) (t : ℝ) :
    gammaDensity n t * t^k = (↑(n+k).factorial / n.factorial : ℝ) * gammaDensity (n+k) t := by
  unfold gammaDensity
  rw [pow_add]
  have h : ((n+k).factorial:ℝ) ≠ 0 := by positivity
  field_simp

theorem rawMoment_integrable (n k : ℕ) :
    IntegrableOn (fun t : ℝ => gammaDensity n t * t^k) (Ioi 0) := by
  simp_rw [gamma_mul_pow]
  exact (gamma_integrable (n+k)).const_mul _

theorem gamma_mass (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t) = 1 := by
  simp only [gammaDensity, integral_div]
  have hg := Real.Gamma_eq_integral (s := (n:ℝ)+1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at hg
  simp only [add_sub_cancel_right, Real.rpow_natCast] at hg
  rw [← hg, div_self (by positivity)]

theorem rawMoment (n k : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t * t^k) = ↑(n+k).factorial / n.factorial := by
  simp_rw [gamma_mul_pow, integral_const_mul, gamma_mass, mul_one]

private theorem ratio_succ (n k : ℕ) :
    (↑(n+(k+1)).factorial / n.factorial : ℝ) =
      (n+k+1:ℕ) * (↑(n+k).factorial / n.factorial) := by
  rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, mul_div_assoc]

private theorem ratio_zero (n : ℕ) : (↑(n+0).factorial / n.factorial : ℝ) = 1 := by
  rw [Nat.add_zero, div_self (by positivity)]

private theorem integralWeightedPolynomial (n : ℕ) (a b c d e : ℝ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t*(a*t^4+b*t^3+c*t^2+d*t+e)) =
        a * ((n:ℝ)+4) * (n+3) * (n+2) * (n+1) +
        b * (n+3) * (n+2) * (n+1) + c * (n+2) * (n+1) + d * (n+1) + e := by
  have he :
      (fun t : ℝ => gammaDensity n t*(a*t^4+b*t^3+c*t^2+d*t+e)) =
      (fun t : ℝ => a*(gammaDensity n t*t^4)+b*(gammaDensity n t*t^3)+
        c*(gammaDensity n t*t^2)+d*(gammaDensity n t*t^1)+e*gammaDensity n t) := by
    funext t
    ring
  rw [he]
  have h4 := (rawMoment_integrable n 4).const_mul a
  have h3 := (rawMoment_integrable n 3).const_mul b
  have h2 := (rawMoment_integrable n 2).const_mul c
  have h1 := (rawMoment_integrable n 1).const_mul d
  have h0 := (gamma_integrable n).const_mul e
  have e4 := integral_add h4 h3
  have e3 := integral_add (h4.add h3) h2
  have e2 := integral_add ((h4.add h3).add h2) h1
  have e1 := integral_add (((h4.add h3).add h2).add h1) h0
  simp only [Pi.add_apply] at e4 e3 e2 e1
  rw [e1, e2, e3, e4]
  simp only [integral_const_mul, rawMoment, gamma_mass]
  repeat rw [ratio_succ]
  simp only [ratio_zero, Nat.cast_add, Nat.cast_one]
  ring

theorem gamma_centered_second (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t * (t-n)^2) = n+2 := by
  simp_rw [show ∀ t : ℝ, (t-n)^2 = 0*t^4+0*t^3+1*t^2+(-2*(n:ℝ))*t+(n:ℝ)^2 by intro; ring]
  rw [integralWeightedPolynomial]
  ring

theorem gamma_centered_fourth (n : ℕ) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t * (t-n)^4) = 3*(n:ℝ)^2+26*n+24 := by
  simp_rw [show ∀ t : ℝ, (t-n)^4 =
    1*t^4+(-4*(n:ℝ))*t^3+(6*(n:ℝ)^2)*t^2+(-4*(n:ℝ)^3)*t+(n:ℝ)^4 by intro; ring]
  rw [integralWeightedPolynomial]
  ring

theorem gamma_div_pow {n k : ℕ} (hk : k ≤ n) {t : ℝ} (ht : 0 < t) :
    gammaDensity n t / t^k = (↑(n-k).factorial / n.factorial : ℝ) * gammaDensity (n-k) t := by
  have hh := gamma_mul_pow (n-k) k t
  rw [Nat.sub_add_cancel hk] at hh
  have hfac : ((n-k).factorial:ℝ) ≠ 0 := by positivity
  have hfac' : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp [ht.ne']
  field_simp at hh
  linear_combination -hh

private theorem gamma_div_pow_ae (n k : ℕ) (hk : k ≤ n) :
    (fun t : ℝ => gammaDensity n t / t^k) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ => (↑(n-k).factorial / n.factorial : ℝ) * gammaDensity (n-k) t) :=
  (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun _ ht =>
    gamma_div_pow hk (mem_Ioi.mp ht))

theorem gamma_div_pow_integrable (n k : ℕ) (hk : k ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t / t^k) (Ioi 0) :=
  ((gamma_integrable (n-k)).const_mul _).congr (gamma_div_pow_ae n k hk).symm

theorem inverseMoment (n k : ℕ) (hk : k ≤ n) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t / t^k) = ↑(n-k).factorial / n.factorial := by
  rw [integral_congr_ae (gamma_div_pow_ae n k hk), integral_const_mul, gamma_mass, mul_one]

noncomputable def gammaWeight (n : ℕ) (t : ℝ) : ℝ := 1-(n:ℝ)/t

theorem gamma_difference_weight {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    gammaDensity n t-gammaDensity (n-1) t = gammaDensity n t*gammaWeight n t := by
  have hh := gamma_div_pow hn (t := t) ht
  rw [pow_one] at hh
  have hfac : n.factorial = n*(n-1).factorial := by
    nth_rewrite 1 [show n=(n-1)+1 by omega]
    rw [Nat.factorial_succ, show n-1+1=n by omega]
  rw [hfac, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at hh
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp [hn'] at hh
  rw [gammaWeight, mul_sub,mul_one, ← mul_div_assoc]
  field_simp [ht.ne']
  linear_combination hh

private theorem gamma_square_weight_expansion (n : ℕ) :
    (fun t : ℝ => gammaDensity n t*(gammaWeight n t)^2) =
    fun t => gammaDensity n t + (-2*(n:ℝ))*(gammaDensity n t/t^1) +
      (n:ℝ)^2*(gammaDensity n t/t^2) := by
  funext t
  simp only [gammaWeight, div_eq_mul_inv, pow_one]
  ring

theorem gamma_square_weight_integrable {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun t : ℝ => gammaDensity n t*(gammaWeight n t)^2) (Ioi 0) := by
  rw [gamma_square_weight_expansion]
  exact ((gamma_integrable n).add ((gamma_div_pow_integrable n 1 (by omega)).const_mul _)).add
    ((gamma_div_pow_integrable n 2 hn).const_mul _)

theorem gamma_square_weight {n : ℕ} (hn : 2 ≤ n) :
    (∫ t in Ioi (0:ℝ), gammaDensity n t*(gammaWeight n t)^2) = 1/((n:ℝ)-1) := by
  have h0 := gamma_integrable n
  have h1 := (gamma_div_pow_integrable n 1 (by omega)).const_mul (-2*(n:ℝ))
  have h2 := (gamma_div_pow_integrable n 2 hn).const_mul ((n:ℝ)^2)
  have e1 := integral_add h0 h1
  have e2 := integral_add (h0.add h1) h2
  simp only [Pi.add_apply] at e1 e2
  rw [gamma_square_weight_expansion, e2,e1, integral_const_mul, integral_const_mul,
    gamma_mass, inverseMoment n 1 (by omega), inverseMoment n 2 hn]
  have hf1 : n.factorial = n*(n-1).factorial := by
    nth_rewrite 1 [show n=(n-1)+1 by omega]
    rw [Nat.factorial_succ, show n-1+1=n by omega]
  have hf2 : (n-1).factorial = (n-1)*(n-2).factorial := by
    nth_rewrite 1 [show n-1=(n-2)+1 by omega]
    rw [Nat.factorial_succ, show n-2+1=n-1 by omega]
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hfac : ((n-2).factorial:ℝ) ≠ 0 := by positivity
  rw [hf1,hf2]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  field_simp [hfac, show (n:ℝ)-1 ≠ 0 by linarith, show (n:ℝ) ≠ 0 by positivity]
  ring


end OMA.FejerGammaMoments

/-! The gamma probability measure and its (L^2) bounds. -/
namespace OMA.FejerGammaMeasure

open Set MeasureTheory Filter
open OMA.FejerGammaIntegrals OMA.FejerGammaMoments

noncomputable def gammaMeasure (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal (gammaDensity n t))

private theorem density_continuous (n : ℕ) : Continuous (gammaDensity n) := by
  unfold gammaDensity
  fun_prop

private theorem density_measurable (n : ℕ) :
    Measurable (fun t : ℝ => ENNReal.ofReal (gammaDensity n t)) :=
  (density_continuous n).measurable.ennreal_ofReal

private theorem density_nonneg {n : ℕ} {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaDensity n t := by
  unfold gammaDensity
  positivity

theorem gammaMeasure_ae_pos (n : ℕ) : ∀ᵐ t ∂gammaMeasure n, 0 < t := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun _ h => h)

instance gammaMeasure_finite (n : ℕ) : IsFiniteMeasure (gammaMeasure n) :=
  isFiniteMeasure_withDensity_ofReal (gamma_integrable n).2

theorem integral_gammaMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (n : ℕ) (f : ℝ → E) :
    (∫ t, f t ∂gammaMeasure n) = ∫ t in Ioi (0:ℝ), gammaDensity n t • f t := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (density_measurable n)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [ENNReal.toReal_ofReal (density_nonneg (mem_Ioi.mp ht).le)]

theorem integral_gammaMeasure_real (n : ℕ) (f : ℝ → ℝ) :
    (∫ t, f t ∂gammaMeasure n) = ∫ t in Ioi (0:ℝ), gammaDensity n t * f t :=
  integral_gammaMeasure n f

theorem integral_gammaMeasure_one (n : ℕ) : (∫ _ : ℝ, (1:ℝ) ∂gammaMeasure n) = 1 := by
  rw [integral_gammaMeasure_real]
  simpa only [mul_one] using gamma_mass n

theorem integral_gammaMeasure_second (n : ℕ) :
    (∫ t, (t-(n:ℝ))^2 ∂gammaMeasure n) = n+2 := by
  rw [integral_gammaMeasure_real,gamma_centered_second]

theorem integral_gammaMeasure_fourth (n : ℕ) :
    (∫ t, (t-(n:ℝ))^4 ∂gammaMeasure n) = 3*(n:ℝ)^2+26*n+24 := by
  rw [integral_gammaMeasure_real,gamma_centered_fourth]

theorem integral_gammaMeasure_weight {n : ℕ} (hn : 2 ≤ n) :
    (∫ t, (gammaWeight n t)^2 ∂gammaMeasure n) = 1/((n:ℝ)-1) := by
  rw [integral_gammaMeasure_real,gamma_square_weight hn]

theorem integrable_gammaMeasure_second (n : ℕ) :
    Integrable (fun t => (t-(n:ℝ))^2) (gammaMeasure n) :=
  .of_integral_ne_zero (by rw [integral_gammaMeasure_second]; positivity)

theorem integrable_gammaMeasure_fourth (n : ℕ) :
    Integrable (fun t => (t-(n:ℝ))^4) (gammaMeasure n) :=
  .of_integral_ne_zero (by rw [integral_gammaMeasure_fourth]; positivity)

theorem gammaWeight_memLp {n : ℕ} (hn : 2 ≤ n) :
    MemLp (gammaWeight n) 2 (gammaMeasure n) := by
  have hmeas : Measurable (gammaWeight n) := by unfold gammaWeight; fun_prop
  apply (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact .of_integral_ne_zero (by rw [integral_gammaMeasure_weight hn]; positivity)

theorem cauchySchwarz {μ : Measure ℝ} {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ t, |f t| * |g t| ∂μ) ≤ Real.sqrt (∫ t, (f t)^2 ∂μ) *
      Real.sqrt (∫ t, (g t)^2 ∂μ) := by
  have htwo : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg htwo
    (show 0 ≤ᵐ[μ] fun t => |f t| from Eventually.of_forall fun _ => abs_nonneg _)
    (show 0 ≤ᵐ[μ] fun t => |g t| from Eventually.of_forall fun _ => abs_nonneg _)
    (by simpa using hf.norm) (by simpa using hg.norm)
  simp only [← Real.sqrt_eq_rpow, Real.rpow_ofNat, sq_abs] at h
  exact h


end OMA.FejerGammaMeasure

/-! The linearized Bessel error tends to zero in the gamma (L^2) norm. -/
namespace OMA.FejerGammaError

open Filter Topology MeasureTheory Set
open OMA.FejerBesselAngular OMA.FejerBesselLinearization OMA.FejerGammaMeasure
open OMA.FejerGammaMoments

private theorem error_continuous (c u : ℝ) : Continuous (linearizedError c u) := by
  unfold linearizedError linearPhase phaseAt frequency
  have hb := besselAngular_continuous
  fun_prop

theorem error_memLp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    MemLp (linearizedError c n) 2 (gammaMeasure n) := by
  let B := quarterRoot (n:ℝ)+amplitudeConst c
  apply (memLp_const (p := 2) (μ := gammaMeasure n) B).mono'
    (error_continuous c n).aestronglyMeasurable
  refine Eventually.of_forall (fun t => ?_)
  unfold linearizedError
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (quarterRoot_nonneg _),
    abs_of_nonneg (amplitudeConst_pos hc).le]
  have hB := mul_le_mul_of_nonneg_left (besselAngular_abs_le_one (frequency c t))
    (quarterRoot_nonneg (n:ℝ))
  have hC := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (linearPhase c n t)) (amplitudeConst_pos hc).le
  simp only [mul_one] at hB hC
  exact add_le_add hB hC

private noncomputable def boundConstant (c : ℝ) :=
  9*(2*amplitudeConst c)^2+159*(amplitudeConst c*c+4*(1+amplitudeConst c))^2

private theorem integrated_square_bound {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t, (linearizedError c n t)^2 ∂gammaMeasure n) ≤ 12*η^2+boundConstant c/n := by
  filter_upwards [eventually_ge_atTop (1:ℕ), linearizedError_eventual_bound hc hη] with n hn h
  let N : ℝ := n
  let K := amplitudeConst c
  let A := K*c+4*(1+K)
  let B := 2*K/N
  let D := A/(N*Real.sqrt N)
  have hN : 1 ≤ N := by change (1:ℝ) ≤ (n:ℝ); exact_mod_cast hn
  have hNp : 0 < N := by linarith
  have hk : 0 ≤ K := (amplitudeConst_pos hc).le
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ᵐ t ∂gammaMeasure n,
      (linearizedError c n t)^2 ≤ 12*η^2+3*B^2*(t-N)^2+3*D^2*(t-N)^4 := by
    filter_upwards [gammaMeasure_ae_pos n] with t ht
    have hl : |linearizedError c n t| ≤ 2*η+B*|t-N|+D*(t-N)^2 := h t ht
    have hs := pow_le_pow_left₀ (abs_nonneg _) hl 2
    rw [sq_abs] at hs
    refine hs.trans ?_
    let a := 2*η
    let b := B*|t-N|
    let d := D*(t-N)^2
    have hbd : b^2 = B^2*(t-N)^2 := by unfold b; rw [mul_pow,sq_abs]
    have hdd : d^2 = D^2*(t-N)^4 := by unfold d; ring
    have hp : (a+b+d)^2 ≤ 3*(a^2+b^2+d^2) := by
      nlinarith [sq_nonneg (a-b),sq_nonneg (a-d),sq_nonneg (b-d)]
    refine hp.trans_eq ?_
    rw [hbd,hdd]
    unfold a
    ring
  have h0 : Integrable (fun _ : ℝ => 12*η^2) (gammaMeasure n) := integrable_const _
  have h2 := (integrable_gammaMeasure_second n).const_mul (3*B^2)
  have h4 := (integrable_gammaMeasure_fourth n).const_mul (3*D^2)
  have hL := integral_mono_ae (error_memLp hc n).integrable_sq ((h0.add h2).add h4) hb
  have he1 := integral_add h0 h2
  have he2 := integral_add (h0.add h2) h4
  simp only [Pi.add_apply] at hL he1 he2
  have hs2 : (∫ t, (3*B^2)*((t-(n:ℝ))^2) ∂gammaMeasure n) = (3*B^2)*(N+2) := by
    rw [integral_const_mul,integral_gammaMeasure_second]
  have hs4 : (∫ t, (3*D^2)*((t-(n:ℝ))^4) ∂gammaMeasure n) =
      (3*D^2)*(3*N^2+26*N+24) := by
    rw [integral_const_mul,integral_gammaMeasure_fourth]
  have hconst : (∫ _ : ℝ, 12*η^2 ∂gammaMeasure n) = 12*η^2 := by
    simpa only [mul_one,integral_gammaMeasure_one] using
      integral_const_mul (μ := gammaMeasure n) (12*η^2) (fun _ : ℝ => (1:ℝ))
  rw [he2,he1,hs2,hs4,hconst] at hL
  refine hL.trans ?_
  have hN2 : N ≤ N^2 := by nlinarith [mul_nonneg hNp.le (sub_nonneg.mpr hN)]
  have hN2' : 1 ≤ N^2 := hN.trans hN2
  have h2le : N+2 ≤ 3*N := by linarith
  have h4le : 3*N^2+26*N+24 ≤ 53*N^2 := by linarith
  calc
    _ ≤ 12*η^2+3*B^2*(3*N)+3*D^2*(53*N^2) := by
      exact add_le_add (add_le_add_right
        (mul_le_mul_of_nonneg_left h2le (show 0 ≤ 3*B^2 by positivity)) _)
        (mul_le_mul_of_nonneg_left h4le (show 0 ≤ 3*D^2 by positivity))
    _ = _ := by
      change _ = 12*η^2+(9*(2*K)^2+159*A^2)/N
      unfold B D
      rw [div_pow, div_pow, mul_pow N (Real.sqrt N) 2, Real.sq_sqrt hNp.le]
      field_simp [hNp.ne']
      ring

theorem integrated_square_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ∫ t, (linearizedError c n t)^2 ∂gammaMeasure n) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (integral_nonneg fun t => sq_nonneg _)
  · intro x hx
    let η := Real.sqrt (x/48)
    have hη : 0 < η := by unfold η; positivity
    have hsq : η^2 = x/48 := Real.sq_sqrt (by positivity)
    have hlim : Tendsto (fun n : ℕ => boundConstant c/(n:ℝ)) atTop (𝓝 0) := by
      have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_mul (boundConstant c)
      simpa [Function.comp_def,div_eq_mul_inv] using h
    filter_upwards [integrated_square_bound hc hη, (tendsto_order.mp hlim).2 (x/2) (by linarith)]
      with n hN hC
    refine hN.trans_lt ?_
    rw [hsq]
    linarith

private theorem integrated_norm_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.sqrt (∫ t, (linearizedError c n t)^2 ∂gammaMeasure n)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (integrated_square_tendsto hc)

theorem integrated_error_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => ∫ t, linearizedError c n t ∂gammaMeasure n) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (integrated_norm_tendsto hc)
  have h := cauchySchwarz (error_memLp hc n)
    (memLp_const (p := 2) (μ := gammaMeasure n) (1:ℝ))
  simp only [abs_one,mul_one,one_pow,integral_gammaMeasure_one,Real.sqrt_one] at h
  exact (norm_integral_le_integral_norm _).trans (by simpa only [Real.norm_eq_abs] using h)

theorem integrated_weighted_error_tendsto {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ) *
      (∫ t, gammaWeight n t * linearizedError c n t ∂gammaMeasure n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (integrated_norm_tendsto hc).const_mul (Real.sqrt 2)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hC := cauchySchwarz (gammaWeight_memLp hn) (error_memLp hc n)
  rw [integral_gammaMeasure_weight hn] at hC
  have hI := (norm_integral_le_integral_norm
    (μ := gammaMeasure n) (fun t => gammaWeight n t * linearizedError c n t)).trans
    (by simpa only [norm_mul,Real.norm_eq_abs] using hC)
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : 0 < (n:ℝ)-1 := by linarith
  have hr : Real.sqrt (n:ℝ)*Real.sqrt (1/((n:ℝ)-1)) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [mul_one_div,div_le_iff₀ hN']
    linarith
  rw [norm_mul,Real.norm_of_nonneg (Real.sqrt_nonneg (n:ℝ))]
  refine (mul_le_mul_of_nonneg_left hI (Real.sqrt_nonneg (n:ℝ))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)


end OMA.FejerGammaError

/-! Exact centered gamma expectations of the Bessel kernel and its linearized phase. -/
namespace OMA.FejerGammaTransfer

open Complex MeasureTheory Set Filter
open OMA.FejerBesselAngular OMA.FejerBesselIntegral OMA.FejerBesselLinearization
open OMA.FejerGammaIntegrals OMA.FejerGammaMoments OMA.FejerGammaMeasure
open OMA.FejerGammaPhase OMA.FejerGammaCentered OMA.FejerLaguerreGenerating

noncomputable def besselAt (x t : ℝ) := besselAngular (frequency (Real.sqrt x) t)

theorem besselAt_continuous (x : ℝ) : Continuous (besselAt x) := by
  unfold besselAt frequency
  have hb := besselAngular_continuous
  fun_prop

theorem besselAt_integrable (n : ℕ) (x : ℝ) : Integrable (besselAt x) (gammaMeasure n) := by
  apply (integrable_const (1:ℝ)).mono' (besselAt_continuous x).aestronglyMeasurable
  exact Eventually.of_forall (fun t => by
    simpa only [besselAt, Real.norm_eq_abs] using besselAngular_abs_le_one (frequency (Real.sqrt x) t))

private theorem density_besselAt_integrable (n : ℕ) (x : ℝ) :
    IntegrableOn (fun t => gammaDensity n t*besselAt x t) (Ioi 0) := by
  have hg : Continuous (gammaDensity n) := by unfold gammaDensity; fun_prop
  apply (gamma_integrable n).mono' (hg.mul (besselAt_continuous x)).aestronglyMeasurable
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
  have h : 0 ≤ gammaDensity n t := by have := (mem_Ioi.mp ht).le; unfold gammaDensity; positivity
  change ‖gammaDensity n t*besselAt x t‖ ≤ gammaDensity n t
  rw [norm_mul, Real.norm_eq_abs (gammaDensity n t), abs_of_nonneg h]
  simpa only [mul_one,Real.norm_eq_abs,besselAt] using
    mul_le_mul_of_nonneg_left (besselAngular_abs_le_one (frequency (Real.sqrt x) t)) h

theorem bessel_expectation (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, besselAt x t ∂gammaMeasure n) = laguerre (-x) n * Real.exp (-x) := by
  rw [integral_gammaMeasure_real, ← laguerre_bessel_integral]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [besselAt, frequency, besselKernel_eq_angular hx (mem_Ioi.mp ht).le, Real.sqrt_mul hx]
  ring

theorem weighted_bessel_expectation {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    (∫ t, gammaWeight n t*besselAt x t ∂gammaMeasure n) =
      (laguerre (-x) n-laguerre (-x) (n-1))*Real.exp (-x) := by
  rw [integral_gammaMeasure_real, sub_mul, ← bessel_expectation n hx, ← bessel_expectation (n-1) hx]
  rw [integral_gammaMeasure_real,integral_gammaMeasure_real]
  rw [← integral_sub (density_besselAt_integrable n x) (density_besselAt_integrable (n-1) x)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  rw [← sub_mul, gamma_difference_weight hn (mem_Ioi.mp ht), mul_assoc]

noncomputable def phaseFactor (c : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((phaseAt c n:ℂ)*Complex.I)

theorem phaseFactor_norm (c : ℝ) (n : ℕ) : ‖phaseFactor c n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_expectation (c : ℝ) (n : ℕ) {g : ℝ → ℝ}
    (hg : Integrable g (gammaMeasure n)) :
    (∫ t, g t*Real.cos (linearPhase c n t) ∂gammaMeasure n) =
      (phaseFactor c n*(∫ t, (g t:ℂ)*centeredExponential c n t ∂gammaMeasure n)).re := by
  let E (t : ℝ) : ℂ := Complex.exp ((linearPhase c n t:ℂ)*Complex.I)
  have hE : Continuous E := by unfold E linearPhase phaseAt frequency; fun_prop
  have hI : Integrable (fun t => (g t:ℂ)*E t) (gammaMeasure n) := by
    apply hg.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hg.1).mul hE.aestronglyMeasurable)
    exact Eventually.of_forall (fun t => by simp [E,Complex.norm_exp_ofReal_mul_I])
  have he (t : ℝ) : ((g t:ℂ)*E t).re = g t*Real.cos (linearPhase c n t) := by
    unfold E
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [← he]
  rw [show (∫ t, ((g t:ℂ)*E t).re ∂gammaMeasure n) =
      (∫ t, (g t:ℂ)*E t ∂gammaMeasure n).re from integral_re hI]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have hExp : E t = phaseFactor c n*centeredExponential c n t := by
    unfold E phaseFactor centeredExponential linearPhase
    rw [← exp_add]
    congr 1
    push_cast
    ring
  change (g t:ℂ)*E t = phaseFactor c n*((g t:ℂ)*centeredExponential c n t)
  rw [hExp,mul_left_comm]

theorem cosine_expectation (c : ℝ) {n : ℕ} (hn : 0 < n) :
    (∫ t, Real.cos (linearPhase c n t) ∂gammaMeasure n) =
      (phaseFactor c n*standardizedGammaPhase c n).re := by
  have hp := phase_expectation c n (integrable_const (μ := gammaMeasure n) (1:ℝ))
  simp only [one_mul,Complex.ofReal_one] at hp
  have he : (∫ t, centeredExponential c n t ∂gammaMeasure n) =
      standardizedGammaPhase c n := by
    rw [integral_gammaMeasure]
    have hi := centered_gamma_transform c n hn
    simpa only [Complex.real_smul] using hi
  rw [hp,he]

theorem weighted_cosine_expectation (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (n:ℝ)*(∫ t, gammaWeight n t*Real.cos (linearPhase c n t) ∂gammaMeasure n) =
      (phaseFactor c n*((c:ℂ)*Complex.I*standardizedGammaPhase c n)).re := by
  have hp := phase_expectation c n ((gammaWeight_memLp hn).integrable (by norm_num))
  rw [hp]
  let G := ∫ t, (gammaWeight n t:ℂ)*centeredExponential c n t ∂gammaMeasure n
  change Real.sqrt (n:ℝ)*(phaseFactor c n*G).re =
    (phaseFactor c n*((c:ℂ)*Complex.I*standardizedGammaPhase c n)).re
  have he : G = ∫ t in Ioi (0:ℝ), ((gammaDensity n t-gammaDensity (n-1) t:ℝ):ℂ) *
        centeredExponential c n t := by
    unfold G
    rw [integral_gammaMeasure]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [gamma_difference_weight (by omega : 1 ≤ n) (mem_Ioi.mp ht),
      Complex.real_smul, Complex.ofReal_mul, mul_assoc]
  have hG : (Real.sqrt (n:ℝ):ℂ)*G = (c:ℂ)*Complex.I*standardizedGammaPhase c n := by
    rw [he]
    exact centered_gamma_difference_transform c n (by omega)
  rw [← hG, mul_left_comm]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]


end OMA.FejerGammaTransfer

/-! Fejér asymptotics for ordinary Laguerre polynomials and their differences. -/
namespace OMA.FejerAtX

open Complex Filter Topology MeasureTheory
open OMA.FejerBesselAngular OMA.FejerBesselLinearization OMA.FejerGammaError OMA.FejerGammaTransfer
open OMA.FejerGammaIntegrals OMA.FejerGammaMoments OMA.FejerGammaMeasure
open OMA.FejerGammaPhase OMA.FejerLaguerreGenerating

noncomputable def fejerConstant (x : ℝ) : ℝ :=
  (Real.exp x)*amplitudeConst (Real.sqrt x)*Real.exp (-(Real.sqrt x)^2/2)

theorem fejerConstant_pos {x : ℝ} (hx : 0 < x) : 0 < fejerConstant x :=
  mul_pos (mul_pos (Real.exp_pos x) (amplitudeConst_pos (Real.sqrt_pos.2 hx))) (Real.exp_pos _)

private theorem phase_re_convergence {c : ℝ} {f : ℕ → ℂ} {L : ℂ}
    (hf : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun n => (phaseFactor c n*f n).re-(phaseFactor c n*L).re) atTop (𝓝 0) := by
  have h : Tendsto (fun n => phaseFactor c n * (f n-L)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz := tendsto_zero_iff_norm_tendsto_zero.mp (by
      simpa only [sub_self] using hf.sub_const L :
      Tendsto (fun n => f n-L) atTop (𝓝 0))
    exact hz.congr fun n => by rw [norm_mul,phaseFactor_norm,one_mul]
  have h' := Complex.continuous_re.continuousAt.tendsto.comp h
  simpa only [Function.comp_def,Complex.zero_re,mul_sub,Complex.sub_re] using h'

private theorem phase_re_real (c y : ℝ) (n : ℕ) :
    (phaseFactor c n*(y:ℂ)).re = y*Real.cos (phaseAt c n) := by
  rw [phaseFactor,mul_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.exp_ofReal_mul_I_re]

private theorem phase_re_imag (c y : ℝ) (n : ℕ) :
    (phaseFactor c n*((c:ℂ)*Complex.I*(y:ℂ))).re = -c*y*Real.sin (phaseAt c n) := by
  rw [phaseFactor,Complex.mul_re,Complex.mul_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  simp only [mul_zero,zero_mul,sub_zero,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,mul_one,add_zero,zero_add,zero_sub,
    Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_re]
  ring

private theorem cosine_continuous (c : ℝ) (n : ℕ) :
    Continuous (fun t => Real.cos (linearPhase c n t)) := by unfold linearPhase; fun_prop

private theorem cosine_memLp (c : ℝ) (n : ℕ) :
    MemLp (fun t => Real.cos (linearPhase c n t)) 2 (gammaMeasure n) :=
  (memLp_const (μ := gammaMeasure n) (p := 2) (1:ℝ)).mono'
    (cosine_continuous c n).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one _)

private theorem bessel_memLp (x : ℝ) (n : ℕ) : MemLp (besselAt x) 2 (gammaMeasure n) :=
  (memLp_const (μ := gammaMeasure n) (p := 2) (1:ℝ)).mono'
    (besselAt_continuous x).aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs,besselAt] using besselAngular_abs_le_one _)

theorem fejer_laguerre {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)*laguerre (-x) n -
      fejerConstant x*Real.cos (phaseAt (Real.sqrt x) n)) atTop (𝓝 0) := by
  let c := Real.sqrt x
  let k := amplitudeConst c
  let g := Real.exp (-c^2/2)
  have hc : 0 < c := Real.sqrt_pos.2 hx
  have hg : Complex.exp (-(c:ℂ)^2/2) = (g:ℂ) := by
    unfold g
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have he := integrated_error_tendsto hc
  have hp := (phase_re_convergence (c := c) (standardizedGammaPhase_tendsto c)).const_mul k
  rw [mul_zero] at hp
  simp only [hg] at hp
  have h := ((he.add hp).const_mul (Real.exp x))
  rw [add_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hi : (∫ t, linearizedError c n t ∂gammaMeasure n) =
      quarterRoot n * (laguerre (-x) n * Real.exp (-x)) -
        k*(phaseFactor c n*standardizedGammaPhase c n).re := by
    have h' := integral_sub ((besselAt_integrable n x).const_mul (quarterRoot n))
      (((cosine_memLp c n).integrable (by norm_num)).const_mul k)
    change (∫ t, linearizedError c n t ∂gammaMeasure n) =
        (∫ t, quarterRoot n*besselAt x t ∂gammaMeasure n) -
        ∫ t, k*Real.cos (linearPhase c n t) ∂gammaMeasure n at h'
    rw [integral_const_mul,integral_const_mul,bessel_expectation n hx.le,cosine_expectation c hn] at h'
    exact h'
  change Real.exp x*((∫ t, linearizedError c n t ∂gammaMeasure n) +
      k*((phaseFactor c n*standardizedGammaPhase c n).re-(phaseFactor c n*(g:ℂ)).re)) = _
  rw [hi, phase_re_real, quarterRoot_eq_rpow (by positivity)]
  unfold fejerConstant g k c
  simp only [Real.exp_neg]
  field_simp [Real.exp_ne_zero x]
  ring

theorem fejer_laguerre_difference {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(laguerre (-x) n-laguerre (-x) (n-1)) +
      (Real.sqrt x*fejerConstant x)*Real.sin (phaseAt (Real.sqrt x) n)) atTop (𝓝 0) := by
  let c := Real.sqrt x
  let k := amplitudeConst c
  let g := Real.exp (-c^2/2)
  have hc : 0 < c := Real.sqrt_pos.2 hx
  have hg : Complex.exp (-(c:ℂ)^2/2) = (g:ℂ) := by
    unfold g
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  have he := integrated_weighted_error_tendsto hc
  have hphase := (standardizedGammaPhase_tendsto c).const_mul ((c:ℂ)*Complex.I)
  have hp := (phase_re_convergence (c := c) hphase).const_mul k
  rw [mul_zero] at hp
  simp only [hg] at hp
  have h := (he.add hp).const_mul (Real.exp x)
  rw [add_zero,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi : Real.sqrt (n:ℝ)*(∫ t, gammaWeight n t*linearizedError c n t ∂gammaMeasure n) =
      Real.sqrt (n:ℝ)*quarterRoot n*((laguerre (-x) n-laguerre (-x) (n-1))*Real.exp (-x)) -
        k*(phaseFactor c n*((c:ℂ)*Complex.I*standardizedGammaPhase c n)).re := by
    have hI := (gammaWeight_memLp hn).integrable_mul (bessel_memLp x n)
    have hC := (gammaWeight_memLp hn).integrable_mul (cosine_memLp c n)
    have h0 : (fun t => gammaWeight n t*linearizedError c n t) =
        fun t => quarterRoot n*(gammaWeight n t*besselAt x t) -
          k*(gammaWeight n t*Real.cos (linearPhase c n t)) := by
      funext t
      unfold linearizedError besselAt c k
      ring
    have hIC := integral_sub (hI.const_mul (quarterRoot (n:ℝ))) (hC.const_mul k)
    simp only [Pi.mul_apply] at hIC
    rw [h0,hIC,integral_const_mul,integral_const_mul, weighted_bessel_expectation (by omega) hx.le]
    rw [mul_sub, ← mul_assoc, mul_left_comm (Real.sqrt (n:ℝ)) k, weighted_cosine_expectation c hn]
  change Real.exp x*(Real.sqrt (n:ℝ)*(∫ t, gammaWeight n t*linearizedError c n t ∂gammaMeasure n) +
    k*((phaseFactor c n*((c:ℂ)*Complex.I*standardizedGammaPhase c n)).re -
       (phaseFactor c n*((c:ℂ)*Complex.I*(g:ℂ))).re)) = _
  have hroot : Real.sqrt (n:ℝ)*quarterRoot (n:ℝ) = (n:ℝ)^(3/4:ℝ) := by
    rw [quarterRoot_eq_rpow hn'.le, Real.sqrt_eq_rpow, ← Real.rpow_add hn']
    congr 1
    norm_num
  rw [hi, hroot, phase_re_imag]
  unfold fejerConstant g k c
  simp only [Real.exp_neg]
  field_simp [Real.exp_ne_zero x]
  ring


end OMA.FejerAtX

/-! The usual Fejér limits with parameters zero and one imply the exact
    remaining hypothesis for A354246. -/
namespace OMA.FejerClassicalHypotheses

open Filter Topology
open OMA.FejerLaguerreGenerating OMA.A354246ConvolutionTransfer

noncomputable def phase0 (n : ℕ) : ℝ :=
  Real.sqrt (8*(n:ℝ)) + Real.pi/4 - Real.pi/2

private theorem ratio_tendsto (a b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => ((n:ℝ)+a)/((n:ℝ)+b)) atTop (𝓝 1) := by
  have hden : Tendsto (fun n : ℕ => (n:ℝ)+b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have he := ((tendsto_const_nhds (x := a-b)).div_atTop hden).const_add 1
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hne : (n:ℝ)+b ≠ 0 := by linarith
  field_simp
  ring

theorem ratio_rpow_tendsto (a b β : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ => (((n:ℝ)+a)/((n:ℝ)+b))^β) atTop (𝓝 1) := by
  simpa [Function.comp_def] using
    (Real.continuousAt_rpow_const 1 β (Or.inl one_ne_zero)).tendsto.comp (ratio_tendsto a b hb)

theorem adjust_oscillation {u f g r : ℕ → ℝ} {B : ℝ}
    (hlim : Tendsto (fun n => u n - f n) atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 1)) (hbound : ∀ n, |f n| ≤ B)
    (hphase : Tendsto (fun n => f n - g n) atTop (𝓝 0)) :
    Tendsto (fun n => r n*u n - g n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => r n*(u n-f n)) atTop (𝓝 0) := by simpa using hr.mul hlim
  have h0 : Tendsto (fun n => r n-1) atTop (𝓝 0) := by
    simpa using hr.sub (tendsto_const_nhds (x := (1:ℝ)))
  have hm : Tendsto (fun n => |r n-1| * B) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((continuous_abs.tendsto (0:ℝ)).comp h0).mul (tendsto_const_nhds (x := B))
  have h2 : Tendsto (fun n => (r n-1)*f n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) hm
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound n) (abs_nonneg _)
  have h := (h1.add h2).add hphase
  simp only [add_zero] at h
  exact h.congr (fun n => by ring)

theorem cos_change (c : ℝ) :
    Tendsto (fun n => c*Real.cos (phase0 n) -
      c*Real.cos (Real.sqrt (8*((n:ℝ)+2)) + Real.pi/4 - Real.pi/2)) atTop (𝓝 0) := by
  refine (phase_cos_shift c 2).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h : (((n-2:ℕ):ℝ)+2) = (n:ℝ) := by rw [Nat.cast_sub hn]; norm_num
  change c*Real.cos (Real.sqrt (8*(((n-2:ℕ):ℝ)+2)) + Real.pi/4 - Real.pi/2) - _ = _
  rw [h]
  rfl

end OMA.FejerClassicalHypotheses

/-! The fixed-argument estimates yield the original A354246 asymptotic hypothesis. -/
namespace OMA.FejerFull

open Filter Topology
open OMA.A354246ConvolutionTransfer OMA.FejerLaguerreGenerating
open OMA.FejerBesselLinearization OMA.FejerAtX OMA.FejerClassicalHypotheses

private theorem phase_identity (u : ℝ) :
    phaseAt (Real.sqrt 2) u = Real.sqrt (8*u) + Real.pi/4 - Real.pi/2 := by
  have h : Real.sqrt 8 = 2*Real.sqrt 2 := by
    rw [show (8:ℝ) = 2^2*2 by norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [phaseAt, frequency, Real.sqrt_mul (by norm_num : 0 ≤ (8:ℝ)), h]
  ring

private theorem sin_change_two (d : ℝ) :
    Tendsto (fun n : ℕ => d*Real.sin (phase0 n) -
      d*Real.sin (Real.sqrt (8*((n:ℝ)+2)) + Real.pi/4 - Real.pi/2)) atTop (𝓝 0) := by
  refine (phase_sin_shift d 2).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have h : (((n-2:ℕ):ℝ)+2)=(n:ℝ) := by rw [Nat.cast_sub hn]; norm_num
  change d*Real.sin (Real.sqrt (8*(((n-2:ℕ):ℝ)+2)) + Real.pi/4 - Real.pi/2) - _ = _
  rw [h]
  rfl

private theorem weight_adjust (β : ℝ) (n : ℕ) (hn : 0 < n) :
    (((n:ℝ)+2)/((n:ℝ)+0))^β * (n:ℝ)^β = ((n:ℝ)+2)^β := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [add_zero, ← Real.mul_rpow (by positivity) hn'.le, div_mul_cancel₀ _ hn'.ne']

theorem exact_laguerre_H2 : OMA.A354246ConvolutionTransfer.H2 := by
  let c := fejerConstant 2
  let d := Real.sqrt 2*c
  have hc : 0 < c := fejerConstant_pos (by norm_num)
  have hd : 0 < d := mul_pos (by positivity) hc
  refine ⟨c,d,hc,hd,?_,?_⟩
  · have h0 := fejer_laguerre (x := 2) (by norm_num)
    simp_rw [phase_identity] at h0
    change Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)*laguerre (-2) n -
      c*Real.cos (phase0 n)) atTop (𝓝 0) at h0
    have hb (n : ℕ) : |c*Real.cos (phase0 n)| ≤ c := by
      rw [abs_mul,abs_of_pos hc]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) hc.le
    have h := adjust_oscillation h0 (ratio_rpow_tendsto 2 0 (1/4) (by norm_num)) hb (cos_change c)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [← mul_assoc, weight_adjust (1/4) n hn]
    rfl
  · have h0 := fejer_laguerre_difference (x := 2) (by norm_num)
    simp_rw [phase_identity] at h0
    have h₀ : Tendsto (fun n : ℕ => (n:ℝ)^(3/4:ℝ)*(laguerre (-2) n-laguerre (-2) (n-1)) -
      (-d)*Real.sin (phase0 n)) atTop (𝓝 0) := by
      convert h0 using 1
      funext n
      unfold d c phase0
      ring
    have hb (n : ℕ) : |(-d)*Real.sin (phase0 n)| ≤ d := by
      rw [abs_mul,abs_neg,abs_of_pos hd]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hd.le
    have h := adjust_oscillation h₀ (ratio_rpow_tendsto 2 0 (3/4) (by norm_num))
      hb (sin_change_two (-d))
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rcases n with _ | n
    · omega
    · change ((((n+1:ℕ):ℝ)+2)/(((n+1:ℕ):ℝ)+0))^(3/4:ℝ) *
        (((n+1:ℕ):ℝ)^(3/4:ℝ)*(laguerre (-2) (n+1)-laguerre (-2) n)) -
        (-d)*Real.sin (Real.sqrt (8*(((n+1:ℕ):ℝ)+2)) + Real.pi/4 - Real.pi/2) =
        (((n+1:ℕ):ℝ)+2)^(3/4:ℝ)*(laguerre (-2) (n+1)-laguerre (-2) n) +
        d*Real.sin (Real.sqrt (8*(((n+1:ℕ):ℝ)+2)) + Real.pi/4 - Real.pi/2)
      rw [← mul_assoc, weight_adjust (3/4) (n+1) (by omega)]
      ring

theorem exact_asymptotic : OMA.R_oeis_a354246_R1.H2 :=
  OMA.A354246ConvolutionTransfer.main OMA.FejerFactorConvolution.exact_H1 exact_laguerre_H2


end OMA.FejerFull

theorem OMA.solution : OMA.R_oeis_a354246_R1.H2 :=
  OMA.FejerFull.exact_asymptotic
