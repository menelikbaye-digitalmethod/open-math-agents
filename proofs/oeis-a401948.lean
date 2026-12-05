import OMAStatements.S_oeis_a401948

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-! The line-size count is a cumulative coefficient of a sum of finite Euler products.
Fourier inversion and Gaussian integration at the saddle give the asymptotic.

adapted from `lineSizeCount_sharp_asymptotic` in LineSizeCoefficientAsymptotic.lean -/

noncomputable section
/-! A globally smooth version of the regular part of the finite Euler
product logarithm. The value at zero is supplied by a divided derivative. -/
namespace LineSize.EulerKernel
open Real Filter
open scoped Topology

def meanExp (x : ℝ) : ℝ := -dslope (fun y : ℝ => exp (-y)) 0 x

theorem meanExp_of_ne {x : ℝ} (hx : x ≠ 0) :
    meanExp x=(1-exp (-x))/x := by
  simp only [meanExp,dslope_of_ne _ hx,slope,sub_zero,neg_zero,exp_zero,smul_eq_mul,
    vsub_eq_sub]
  rw [div_eq_mul_inv]
  ring

@[simp] theorem meanExp_zero : meanExp 0=1 := by
  have hd : HasDerivAt (fun x : ℝ => exp (-x)) (-1) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_exp (-(0 : ℝ))).comp 0 (hasDerivAt_id 0).neg
  simp [meanExp,dslope_same,hd.deriv]

theorem meanExp_pos (x : ℝ) : 0 < meanExp x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [meanExp_of_ne hx.ne]
    apply div_pos_of_neg_of_neg
    · have he : 1 < exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    · exact hx
  · subst x
    simp
  · rw [meanExp_of_ne hx.ne']
    apply div_pos
    · have he : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    · exact hx

theorem meanExp_analyticAt (x : ℝ) : AnalyticAt ℝ meanExp x := by
  by_cases hx : x=0
  · subst x
    obtain ⟨p,hp⟩ := (show AnalyticAt ℝ (fun y : ℝ => exp (-y)) 0 by fun_prop)
    have hds : AnalyticAt ℝ (dslope (fun y : ℝ => exp (-y)) 0) 0 :=
      ⟨p.fslope,hp.has_fpower_series_dslope_fslope⟩
    exact hds.neg
  · have hquot : AnalyticAt ℝ (fun y : ℝ => (1-exp (-y))/y) x := by
      exact (analyticAt_const.sub (analyticAt_id.neg.rexp)).div analyticAt_id hx
    apply hquot.congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (meanExp_of_ne hy).symm

theorem meanExp_contDiff (n : ℕ) : ContDiff ℝ n meanExp :=
  contDiff_iff_contDiffAt.mpr (fun x => (meanExp_analyticAt x).contDiffAt)

def smoothLog (x : ℝ) : ℝ := -log (meanExp x)

@[simp] theorem smoothLog_zero : smoothLog 0=0 := by simp [smoothLog]

theorem smoothLog_contDiff (n : ℕ) : ContDiff ℝ n smoothLog :=
  ((meanExp_contDiff n).log (fun x => (meanExp_pos x).ne')).neg

theorem smoothLog_eq {x : ℝ} (hx : 0 < x) :
    smoothLog x=log x-log (1-exp (-x)) := by
  have he : exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnum : 1-exp (-x) ≠ 0 := (sub_pos.mpr he).ne'
  rw [smoothLog,meanExp_of_ne hx.ne',Real.log_div hnum hx.ne']
  ring

theorem smoothLog_continuous : Continuous smoothLog := (smoothLog_contDiff 0).continuous

end LineSize.EulerKernel
end

noncomputable section
/-! Elementary exponential orthogonality on the interval `[-π, π]`.
The proof uses the antiderivative of the complex exponential. -/
namespace LineSize.CoefficientIntegral

open Complex Real
open scoped Interval

def circlePoint (q theta : ℝ) : ℂ :=
  (q : ℂ)*Complex.exp (Complex.I*(theta : ℂ))

def fourierKernel (n : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (-Complex.I*(n : ℂ)*(theta : ℂ))

def frequency (m n : ℕ) (theta : ℝ) : ℂ :=
  Complex.exp (Complex.I*((m : ℂ)-(n : ℂ))*(theta : ℂ))

theorem continuous_circlePoint (q : ℝ) : Continuous (circlePoint q) := by
  unfold circlePoint
  fun_prop

theorem continuous_fourierKernel (n : ℕ) : Continuous (fourierKernel n) := by
  unfold fourierKernel
  fun_prop

theorem continuous_frequency (m n : ℕ) : Continuous (frequency m n) := by
  unfold frequency
  fun_prop

@[simp] theorem norm_circlePoint {q : ℝ} (hq : 0 ≤ q) (theta : ℝ) :
    ‖circlePoint q theta‖=q := by
  rw [circlePoint,norm_mul,Complex.norm_of_nonneg hq,
    Complex.norm_exp_I_mul_ofReal,mul_one]

@[simp] theorem norm_fourierKernel (n : ℕ) (theta : ℝ) :
    ‖fourierKernel n theta‖=1 := by
  unfold fourierKernel
  have harg : -Complex.I*(n : ℂ)*(theta : ℂ)=
      Complex.I*((-(n : ℝ)*theta : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg,Complex.norm_exp_I_mul_ofReal]

theorem circlePoint_pow_mul_kernel (q theta : ℝ) (m n : ℕ) :
    circlePoint q theta^m*fourierKernel n theta=(q : ℂ)^m*frequency m n theta := by
  unfold circlePoint fourierKernel frequency
  rw [mul_pow,mul_assoc,← Complex.exp_nat_mul (Complex.I*(theta : ℂ)) m,
    ← Complex.exp_add]
  congr 2
  ring

theorem frequency_exp_endpoints (m n : ℕ) :
    Complex.exp (Complex.I*((m : ℂ)-(n : ℂ))*(Real.pi : ℂ))=
      Complex.exp (Complex.I*((m : ℂ)-(n : ℂ))*((-Real.pi : ℝ) : ℂ)) := by
  have hplus : Complex.I*((m : ℂ)-(n : ℂ))*(Real.pi : ℂ)=
      (m : ℂ)*((Real.pi : ℂ)*Complex.I)-(n : ℂ)*((Real.pi : ℂ)*Complex.I) := by ring
  have hminus : Complex.I*((m : ℂ)-(n : ℂ))*((-Real.pi : ℝ) : ℂ)=
      (m : ℂ)*(-((Real.pi : ℂ)*Complex.I))-
        (n : ℂ)*(-((Real.pi : ℂ)*Complex.I)) := by
    push_cast
    ring
  rw [hplus,hminus]
  simp only [Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
    Complex.exp_neg_pi_mul_I]

theorem integral_frequency_of_ne (m n : ℕ) (hmn : m ≠ n) :
    (∫ theta in -Real.pi..Real.pi, frequency m n theta)=0 := by
  have hmnC : (m : ℂ) ≠ (n : ℂ) := by exact_mod_cast hmn
  have hc : Complex.I*((m : ℂ)-(n : ℂ)) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hmnC)
  unfold frequency
  rw [integral_exp_mul_complex hc,frequency_exp_endpoints,
    sub_self,zero_div]

@[simp] theorem integral_frequency_self (n : ℕ) :
    (∫ theta in -Real.pi..Real.pi, frequency n n theta)=2*(Real.pi : ℂ) := by
  simp only [frequency,sub_self,mul_zero,zero_mul,Complex.exp_zero,
    intervalIntegral.integral_const,sub_neg_eq_add,Complex.real_smul,mul_one,
    Complex.ofReal_add]
  ring

theorem integral_frequency (m n : ℕ) :
    (∫ theta in -Real.pi..Real.pi, frequency m n theta)=
      if m=n then 2*(Real.pi : ℂ) else 0 := by
  by_cases hmn : m=n
  · subst m
    rw [integral_frequency_self,if_pos rfl]
  · rw [integral_frequency_of_ne m n hmn,if_neg hmn]

end LineSize.CoefficientIntegral
end

section
/-! The point-cost lower bound for finite line incidences. The only incidence
input is that two different carriers meet in at most one marked point. -/
namespace LineSize
open Finset

def carrierUnion {α : Type*} [DecidableEq α] (L : ℕ → Finset α) (n : ℕ) : Finset α :=
  (range n).biUnion L

def pointCost (d : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, (d i - i)

theorem new_carrier_overlap_le {α : Type*} [DecidableEq α]
    (L : ℕ → Finset α) (n : ℕ)
    (h : ∀ i < n, (L n ∩ L i).card ≤ 1) :
    (L n ∩ carrierUnion L n).card ≤ n := by
  unfold carrierUnion
  rw [inter_biUnion]
  calc
    ((range n).biUnion fun i => L n ∩ L i).card
        ≤ ∑ i ∈ range n, (L n ∩ L i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range n, 1 := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = n := by simp

theorem pointCost_le_union {α : Type*} [DecidableEq α]
    (L : ℕ → Finset α) (n : ℕ)
    (h : ∀ i j, i < j → j < n → (L j ∩ L i).card ≤ 1) :
    pointCost (fun i => (L i).card) n ≤ (carrierUnion L n).card := by
  induction n with
  | zero => simp [pointCost, carrierUnion]
  | succ n ih =>
    have hprev := ih (fun i j hij hj => h i j hij (by omega))
    have hover := new_carrier_overlap_le L n (fun i hi => h i n hi (by omega))
    have hcard := card_union_add_card_inter (L n) (carrierUnion L n)
    have hinter : (L n ∩ carrierUnion L n).card ≤ (L n).card :=
      card_le_card inter_subset_left
    have hunion : carrierUnion L (n+1) = L n ∪ carrierUnion L n := by
      simp [carrierUnion, range_add_one, biUnion_insert]
    have hcost : pointCost (fun i => (L i).card) (n+1) =
        pointCost (fun i => (L i).card) n + ((L n).card-n) := by
      simp [pointCost, sum_range_succ]
    rw [hunion,hcost]
    omega

theorem pointCost_le_card {α : Type*} [DecidableEq α]
    (P : Finset α) (L : ℕ → Finset α) (n : ℕ)
    (hsub : ∀ i < n, L i ⊆ P)
    (hinter : ∀ i j, i < j → j < n → (L j ∩ L i).card ≤ 1) :
    pointCost (fun i => (L i).card) n ≤ P.card := by
  apply (pointCost_le_union L n hinter).trans
  apply card_le_card
  intro x hx
  obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
  exact hsub i (mem_range.mp hi) hxi

end LineSize
end

noncomputable section
/-! Logarithmic Stirling remainder with its literal factorial identity.
The limiting constant is the one proved in Mathlib from Wallis' product. -/
namespace LineSize.EulerKernel

open Real Filter
open scoped Topology

def stirlingError (r : ℕ) : ℝ :=
  log (Stirling.stirlingSeq r) - log Real.pi / 2

theorem tendsto_stirlingError : Tendsto stirlingError atTop (𝓝 0) := by
  have hlog := (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  have h := hlog.sub_const (log Real.pi / 2)
  change Tendsto (fun r => log (Stirling.stirlingSeq r) - log Real.pi / 2) atTop (𝓝 0)
  simpa only [Function.comp_apply, Real.log_sqrt Real.pi_pos.le, sub_self] using h

theorem stirlingError_nonneg {r : ℕ} (hr : 0 < r) : 0 ≤ stirlingError r := by
  have hs := Stirling.sqrt_pi_le_stirlingSeq hr.ne'
  have hlog := Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) hs
  rw [Real.log_sqrt Real.pi_pos.le] at hlog
  exact sub_nonneg.mpr hlog

theorem stirlingError_step (n : ℕ) :
    stirlingError (n + 1) - 1 / (12 * ((n : ℝ) + 1)) ≤
      stirlingError (n + 2) - 1 / (12 * ((n : ℝ) + 2)) := by
  have h := Stirling.log_stirlingSeq_sdiff_le (n + 1)
  have htel : 1 / (12 * ((n : ℝ) + 1) * (((n : ℝ) + 1) + 1)) =
      1 / (12 * ((n : ℝ) + 1)) - 1 / (12 * ((n : ℝ) + 2)) := by
    field_simp
    ring
  push_cast at h
  rw [htel] at h
  unfold stirlingError
  linarith

theorem stirlingError_le {r : ℕ} (hr : 0 < r) :
    stirlingError r ≤ 1 / (12 * (r : ℝ)) := by
  have hm : Monotone (fun n : ℕ =>
      stirlingError (n + 1) - 1 / (12 * ((n : ℝ) + 1))) :=
    monotone_nat_of_le_succ (fun n => by
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℝ) + 1 = 2 by norm_num] using stirlingError_step n)
  have he : Tendsto (fun n : ℕ => stirlingError (n + 1)) atTop (𝓝 0) :=
    tendsto_stirlingError.comp (tendsto_add_atTop_nat 1)
  have hi : Tendsto (fun n : ℕ => 1 / (12 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [div_div, mul_comm, zero_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 12
  have h := hm.ge_of_tendsto (by simpa using he.sub hi) (r - 1)
  rw [Nat.sub_one_add_one_eq_of_pos hr] at h
  simpa only [Nat.cast_sub hr, Nat.cast_one, sub_add_cancel, sub_nonpos] using h

theorem log_factorial_stirling_exact {r : ℕ} (hr : 0 < r) :
    log (r.factorial : ℝ) =
      (r : ℝ) * log (r : ℝ) - (r : ℝ) + log (r : ℝ) / 2 +
        log (2 * Real.pi) / 2 + stirlingError r := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h := Stirling.log_stirlingSeq_formula r
  rw [Real.log_div hr0 (Real.exp_pos 1).ne', Real.log_exp,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr0] at h
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne']
  unfold stirlingError
  linarith

theorem sum_log_steps {r : ℕ} {t : ℝ} (ht : 0 < t) :
    (∑ j ∈ Finset.range r, log (((j : ℝ) + 1) * t)) =
      log (r.factorial : ℝ) + (r : ℝ) * log t := by
  have hmul (j : ℕ) : log (((j : ℝ) + 1) * t) = log ((j : ℝ) + 1) + log t :=
    Real.log_mul (by positivity) ht.ne'
  simp_rw [hmul]
  have hfac : ∑ j ∈ Finset.range r, Real.log ((j : ℝ) + 1) =
      Real.log (r.factorial : ℝ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        Real.log_mul (by positivity) (by exact_mod_cast (Nat.factorial_ne_zero r)), add_comm]
  rw [Finset.sum_add_distrib, hfac]
  simp

end LineSize.EulerKernel
end

noncomputable section
/-! A uniform finite trigonometric estimate for the Fourier part of the
line-size asymptotic. The sum uses the first `N` positive frequencies. -/

namespace LineSize.Fourier

open Real Finset
open scoped BigOperators

def energy (N : ℕ) (theta : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.sin (((j:ℝ)+1)*theta/2)^2

def cosineSum (N : ℕ) (theta : ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, Real.cos (((j:ℝ)+1)*theta)

def energyConstant : ℝ := 1/1572864

theorem energyConstant_pos : 0<energyConstant := by norm_num [energyConstant]

theorem energy_nonneg (N : ℕ) (theta : ℝ) : 0≤ energy N theta := by
  unfold energy
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem energy_mono {m N : ℕ} (hm : m≤ N) (theta : ℝ) :
    energy m theta≤ energy N theta := by
  unfold energy
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
  intro j hj hjm
  exact sq_nonneg _

theorem half_le_sin {x : ℝ} (hx : 0≤ x) (hpi : x≤ Real.pi/2) : x/2≤ Real.sin x := by
  have hc : (1/2:ℝ)≤2/Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).2
    have hp := Real.pi_lt_four
    linarith
  calc
    x/2=(1/2)*x := by ring
    _≤(2/Real.pi)*x := mul_le_mul_of_nonneg_right hc hx
    _≤ Real.sin x := Real.mul_le_sin hx hpi

theorem sum_sq_lower (m : ℕ) :
    (m:ℝ)^3≤3*(∑ j ∈ Finset.range m, ((j:ℝ)+1)^2) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_one]
      have hm : (0:ℝ)≤ m := Nat.cast_nonneg m
      nlinarith

theorem energy_small {N : ℕ} (hN : 32≤ N) {theta : ℝ} (htheta : 0≤ theta)
    (hsmall : (N:ℝ)*theta≤16) :
    energyConstant*((N:ℝ)^3*theta^2)≤ energy N theta := by
  let m : ℕ := N/16
  have hmN : m≤ N := Nat.div_le_self N 16
  have hm16 : (m:ℝ)*16≤(N:ℝ) := by
    exact_mod_cast (Nat.div_mul_le_self N 16)
  have hNm : (N:ℝ)≤32*(m:ℝ) := by
    have hn : N≤32*m := by dsimp [m]; omega
    exact_mod_cast hn
  have hmtheta : (m:ℝ)*theta≤1 := by
    have hp := mul_le_mul_of_nonneg_right hm16 htheta
    nlinarith
  have hterm : ∀ j ∈ Finset.range m,
      ((j:ℝ)+1)^2*theta^2/16≤ Real.sin (((j:ℝ)+1)*theta/2)^2 := by
    intro j hj
    have hjm : (j:ℝ)+1≤(m:ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
    have hx0 : 0≤((j:ℝ)+1)*theta/2 := by positivity
    have hxhalf : ((j:ℝ)+1)*theta/2≤1/2 := by
      have hp := mul_le_mul_of_nonneg_right hjm htheta
      linarith
    have hxpi : ((j:ℝ)+1)*theta/2≤ Real.pi/2 := by
      have hp := Real.pi_gt_three
      linarith
    have hs := pow_le_pow_left₀ (by positivity : 0≤(((j:ℝ)+1)*theta/2)/2)
      (half_le_sin hx0 hxpi) 2
    convert hs using 1 <;> first | rfl | ring
  have hsum := Finset.sum_le_sum hterm
  have hprefix : (∑ j ∈ Finset.range m, ((j:ℝ)+1)^2)*theta^2≤16*energy m theta := by
    have hs : (∑ j ∈ Finset.range m, ((j:ℝ)+1)^2)*theta^2/16≤ energy m theta := by
      simpa only [div_eq_mul_inv,← Finset.sum_mul,energy] using hsum
    linarith
  have hsumSq := mul_le_mul_of_nonneg_right (sum_sq_lower m) (sq_nonneg theta)
  have hmono := energy_mono hmN theta
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg N) hNm 3
  have hpowTheta := mul_le_mul_of_nonneg_right hpow (sq_nonneg theta)
  norm_num [mul_pow] at hpowTheta
  unfold energyConstant
  nlinarith

theorem sine_step (j : ℕ) (theta : ℝ) :
    Real.sin (((j:ℝ)+1+1/2)*theta)-Real.sin (((j:ℝ)+1/2)*theta)=
      2*Real.sin (theta/2)*Real.cos (((j:ℝ)+1)*theta) := by
  have ha : ((j:ℝ)+1+1/2)*theta=((j:ℝ)+1)*theta+theta/2 := by ring
  have hb : ((j:ℝ)+1/2)*theta=((j:ℝ)+1)*theta-theta/2 := by ring
  rw [ha,hb,Real.sin_add,Real.sin_sub]
  ring

theorem cosine_telescope (N : ℕ) (theta : ℝ) :
    2*Real.sin (theta/2)*cosineSum N theta=
      Real.sin (((N:ℝ)+1/2)*theta)-Real.sin (theta/2) := by
  induction N with
  | zero =>
      simp only [cosineSum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,mul_zero,zero_add]
      have harg : (1/2:ℝ)*theta=theta/2 := by ring
      rw [harg]
      ring
  | succ N ih =>
      unfold cosineSum at *
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add,Nat.cast_one]
      have hs := sine_step N theta
      nlinarith

theorem energy_cosine (N : ℕ) (theta : ℝ) :
    2*energy N theta=(N:ℝ)-cosineSum N theta := by
  have hterm : ∀ j : ℕ,
      2*Real.sin (((j:ℝ)+1)*theta/2)^2=1-Real.cos (((j:ℝ)+1)*theta) := by
    intro j
    rw [Real.sin_sq_eq_half_sub]
    have harg : 2*(((j:ℝ)+1)*theta/2)=((j:ℝ)+1)*theta := by ring
    rw [harg]
    ring
  unfold energy cosineSum
  rw [Finset.mul_sum]
  simp_rw [hterm]
  simp [Finset.sum_sub_distrib]

theorem energy_large {N : ℕ} (_hN : 32≤ N) {theta : ℝ} (_htheta : 0≤ theta)
    (hpi : theta≤ Real.pi) (hlarge : 16≤(N:ℝ)*theta) :
    (N:ℝ)/4≤ energy N theta := by
  have hN0 : (0:ℝ)≤ N := Nat.cast_nonneg N
  have htheta0 : 0<theta := by
    by_contra h
    have hp := mul_nonpos_of_nonneg_of_nonpos hN0 (le_of_not_gt h)
    linarith
  have hsin : theta/4≤ Real.sin (theta/2) := by
    have hh := half_le_sin (by linarith : 0≤ theta/2)
      (by linarith : theta/2≤ Real.pi/2)
    convert hh using 1
    ring
  have hspos : 0<Real.sin (theta/2) := by linarith
  have hNs : 4≤(N:ℝ)*Real.sin (theta/2) := by
    have hp := mul_le_mul_of_nonneg_left hsin hN0
    nlinarith
  have htelescope := cosine_telescope N theta
  have hsinUpper := Real.sin_le_one (((N:ℝ)+1/2)*theta)
  have hC : cosineSum N theta≤(N:ℝ)/2 := by
    apply le_of_mul_le_mul_left (a:=Real.sin (theta/2)) ?_ hspos
    nlinarith
  have henergy := energy_cosine N theta
  linarith

theorem energy_bound_nonneg {N : ℕ} (hN : 32≤ N) {theta : ℝ}
    (htheta : 0≤ theta) (hpi : theta≤ Real.pi) :
    energyConstant*min (N:ℝ) ((N:ℝ)^3*theta^2)≤ energy N theta := by
  by_cases hs : (N:ℝ)*theta≤16
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) energyConstant_pos.le).trans
      (energy_small hN htheta hs)
  · have he := energy_large hN htheta hpi (le_of_lt (lt_of_not_ge hs))
    calc
      energyConstant*min (N:ℝ) ((N:ℝ)^3*theta^2)≤ energyConstant*(N:ℝ) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) energyConstant_pos.le
      _≤(1/4:ℝ)*(N:ℝ) := mul_le_mul_of_nonneg_right
        (by norm_num [energyConstant]) (Nat.cast_nonneg N)
      _=(N:ℝ)/4 := by ring
      _≤ energy N theta := he

@[simp] theorem energy_neg (N : ℕ) (theta : ℝ) : energy N (-theta)=energy N theta := by
  unfold energy
  simp only [mul_neg,neg_div,Real.sin_neg,neg_sq]

@[simp] theorem energy_abs (N : ℕ) (theta : ℝ) : energy N |theta|=energy N theta := by
  rcases le_total 0 theta with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht,energy_neg]

/-- A single constant controls both the quadratic window and all larger
frequencies up to pi. The value is deliberately independent of `N`. -/
theorem energy_bound {N : ℕ} (hN : 32≤ N) {theta : ℝ} (htheta : |theta|≤ Real.pi) :
    energyConstant*min (N:ℝ) ((N:ℝ)^3*theta^2)≤ energy N theta := by
  simpa only [energy_abs,sq_abs] using energy_bound_nonneg hN (abs_nonneg theta) htheta

theorem exists_energy_constant : ∃ c : ℝ, 0<c ∧
    ∀ (N : ℕ) (theta : ℝ), 32≤ N → |theta|≤ Real.pi →
      c*min (N:ℝ) ((N:ℝ)^3*theta^2)≤
        ∑ j ∈ Finset.range N, Real.sin (((j:ℝ)+1)*theta/2)^2 := by
  exact ⟨energyConstant,energyConstant_pos,fun _ _ hN ht => energy_bound hN ht⟩

/-! The corresponding real majorant for geometric characteristic factors.
The majorant bounds the modulus of the product of the characteristic factors. -/

def geometricMajorant (q x : ℝ) : ℝ :=
  (1+4*q/(1-q)^2*Real.sin (x/2)^2)^(-(1/2):ℝ)

def damping (K : ℝ) : ℝ := K/(1+K)/2

def productConstant (a : ℝ) : ℝ := damping (4*Real.exp (-a))*energyConstant

theorem damping_pos {K : ℝ} (hK : 0<K) : 0<damping K := by
  unfold damping
  positivity

theorem productConstant_pos (a : ℝ) : 0<productConstant a := by
  exact mul_pos (damping_pos (by positivity)) energyConstant_pos

theorem geometricMajorant_pos {q x : ℝ} (hq : 0≤ q) : 0<geometricMajorant q x := by
  unfold geometricMajorant
  apply Real.rpow_pos_of_pos
  positivity

theorem geometricMajorant_le_one {q x : ℝ} (hq : 0≤ q) : geometricMajorant q x≤1 := by
  have hnonneg : 0≤4*q/(1-q)^2*Real.sin (x/2)^2 := by positivity
  have hb : 1≤1+4*q/(1-q)^2*Real.sin (x/2)^2 := by linarith
  unfold geometricMajorant
  rw [Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one hb)]
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonneg_of_nonpos (Real.log_nonneg hb) (by norm_num)

theorem log_majorant_lower {K B s : ℝ} (hK : 0≤ K) (hKB : K≤ B)
    (hs : 0≤ s) (hsone : s≤1) : K/(1+K)*s≤ Real.log (1+B*s) := by
  have hy : 0≤ K*s := mul_nonneg hK hs
  have hyp : 0<1+K*s := by linarith
  have hKp : 0<1+K := by linarith
  have hden : 1+K*s≤1+K := by
    have hh := mul_le_mul_of_nonneg_left hsone hK
    linarith
  have hfrac : K*s/(1+K)≤ K*s/(1+K*s) := by
    apply (div_le_div_iff₀ hKp hyp).2
    exact mul_le_mul_of_nonneg_left hden hy
  have hlog : K*s/(1+K*s)≤ Real.log (1+K*s) := by
    convert Real.one_sub_inv_le_log_of_pos hyp using 1
    field_simp [ne_of_gt hyp]
    ring
  have hlogMono : Real.log (1+K*s)≤ Real.log (1+B*s) := by
    apply Real.log_le_log hyp
    have hh := mul_le_mul_of_nonneg_right hKB hs
    linarith
  calc
    K/(1+K)*s=K*s/(1+K) := by ring
    _≤ K*s/(1+K*s) := hfrac
    _≤ Real.log (1+K*s) := hlog
    _≤ Real.log (1+B*s) := hlogMono

theorem geometricMajorant_le_exp {q K x : ℝ} (hq : 0≤ q) (hK : 0<K)
    (hKq : K≤4*q/(1-q)^2) :
    geometricMajorant q x≤ Real.exp (-damping K*Real.sin (x/2)^2) := by
  have hs := log_majorant_lower hK.le hKq
    (sq_nonneg (Real.sin (x/2))) (Real.sin_sq_le_one (x/2))
  have hb : 0<1+4*q/(1-q)^2*Real.sin (x/2)^2 := by positivity
  unfold geometricMajorant
  rw [Real.rpow_def_of_pos hb]
  apply Real.exp_le_exp.mpr
  unfold damping
  nlinarith

theorem rate_strength_lower {a q : ℝ} (hq : Real.exp (-a)≤ q) (hqone : q<1) :
    4*Real.exp (-a)≤4*q/(1-q)^2 := by
  have hqpos : 0<q := (Real.exp_pos _).trans_le hq
  have hden : 0<(1-q)^2 := sq_pos_of_pos (by linarith)
  have hdenone : (1-q)^2≤1 := by
    have hh := pow_le_pow_left₀ (by linarith : 0≤1-q) (by linarith : 1-q≤1) 2
    simpa only [one_pow] using hh
  have hfrac : 4*q≤4*q/(1-q)^2 := by
    apply (le_div_iff₀ hden).2
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hdenone (by positivity : 0≤4*q)
  exact (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ)≤4)).trans hfrac

/-- The real product bound is uniform in the scale and in the number of
factors. Only the fixed upper bound `a` enters its positive constant. -/
theorem geometric_product_bound {N : ℕ} (hN : 32≤ N) {a t theta : ℝ}
    (ht : 0<t) (hNa : (N:ℝ)*t≤ a) (htheta : |theta|≤ Real.pi) :
    (∏ j ∈ Finset.range N,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta))≤
      Real.exp (-productConstant a*min (N:ℝ) ((N:ℝ)^3*theta^2)) := by
  have hK : 0<4*Real.exp (-a) := by positivity
  have hrate : ∀ j ∈ Finset.range N,
      Real.exp (-a)≤ Real.exp (-t*((j:ℝ)+1)) := by
    intro j hj
    have hjN : (j:ℝ)+1≤(N:ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj))
    have hp := mul_le_mul_of_nonneg_left hjN ht.le
    apply Real.exp_le_exp.mpr
    nlinarith
  have hrateOne : ∀ j : ℕ, Real.exp (-t*((j:ℝ)+1))<1 := by
    intro j
    apply Real.exp_lt_one_iff.mpr
    have hp : 0<t*((j:ℝ)+1) := mul_pos ht (by positivity)
    nlinarith
  have hfactor : ∀ j ∈ Finset.range N,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta)≤
        Real.exp (-damping (4*Real.exp (-a))*Real.sin (((j:ℝ)+1)*theta/2)^2) := by
    intro j hj
    exact geometricMajorant_le_exp (Real.exp_pos _).le hK
      (rate_strength_lower (hrate j hj) (hrateOne j))
  have hprod := Finset.prod_le_prod
    (fun j (_ : j ∈ Finset.range N) =>
      (geometricMajorant_pos (q:=Real.exp (-t*((j:ℝ)+1)))
        (x:=((j:ℝ)+1)*theta) (Real.exp_pos _).le).le) hfactor
  rw [← Real.exp_sum,← Finset.mul_sum] at hprod
  change (∏ j ∈ Finset.range N,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta))≤
    Real.exp (-damping (4*Real.exp (-a))*energy N theta) at hprod
  apply hprod.trans
  apply Real.exp_le_exp.mpr
  have hscale := mul_le_mul_of_nonneg_left (energy_bound hN htheta) (damping_pos hK).le
  unfold productConstant
  nlinarith

theorem geometric_product_bound_of_le_div {N : ℕ} (hN : 32≤ N) {a t theta : ℝ}
    (ht : 0<t) (hNa : (N:ℝ)≤ a/t) (htheta : |theta|≤ Real.pi) :
    (∏ j ∈ Finset.range N,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta))≤
      Real.exp (-productConstant a*min (N:ℝ) ((N:ℝ)^3*theta^2)) :=
  geometric_product_bound hN ht ((le_div_iff₀ ht).mp hNa) htheta

end LineSize.Fourier
end

noncomputable section
/-!
# Domination on the rescaled Fourier interval

The damping `exp (-c * min (t⁻¹) y²)` has an integrable bound independent
of `t` on the support `t³ y² ≤ pi²`.  The constant below uses the elementary
cubic estimate `x³ ≤ 27 * exp x`; no Taylor remainder or fractional power
estimate is needed.  The bound holds for every positive `t`.
-/


open Set MeasureTheory
open scoped Topology

namespace LineSize.Fourier

def dominationConstant (c : ℝ) : ℝ := 1 + 1/c + 27 * Real.pi^2/c^3

def polynomialEnvelope (c y : ℝ) : ℝ := dominationConstant c / (1+y^2)

theorem dominationConstant_pos {c : ℝ} (hc : 0 < c) : 0 < dominationConstant c := by
  unfold dominationConstant
  positivity

theorem polynomialEnvelope_nonneg {c : ℝ} (hc : 0 < c) (y : ℝ) :
    0 ≤ polynomialEnvelope c y := by
  unfold polynomialEnvelope
  exact div_nonneg (dominationConstant_pos hc).le (by positivity)

theorem linear_exp_bound {c : ℝ} (hc : 0 < c) (s : ℝ) :
    s * Real.exp (-c*s) ≤ 1/c := by
  have hs : c*s ≤ Real.exp (c*s) := by linarith [Real.add_one_le_exp (c*s)]
  have hm := mul_le_mul_of_nonneg_right hs (Real.exp_pos (-c*s)).le
  have he : Real.exp (c*s) * Real.exp (-c*s) = 1 := by
    rw [← Real.exp_add, show c*s+(-c*s) = 0 by ring, Real.exp_zero]
  rw [he] at hm
  apply (le_div_iff₀ hc).2
  nlinarith

theorem cubic_exp_bound {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    s^3 * Real.exp (-c*s) ≤ 27/c^3 := by
  have hz : 0 ≤ c*s/3 := by positivity
  have hzexp : c*s/3 ≤ Real.exp (c*s/3) := by
    linarith [Real.add_one_le_exp (c*s/3)]
  have hpow := pow_le_pow_left₀ hz hzexp 3
  have hexp : Real.exp (c*s/3)^3 = Real.exp (c*s) := by
    calc
      Real.exp (c*s/3)^3 = Real.exp (c*s/3+c*s/3+c*s/3) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ = Real.exp (c*s) := by congr 1; ring
  rw [hexp] at hpow
  have hm := mul_le_mul_of_nonneg_right hpow (Real.exp_pos (-c*s)).le
  have he : Real.exp (c*s) * Real.exp (-c*s) = 1 := by
    rw [← Real.exp_add, show c*s+(-c*s) = 0 by ring, Real.exp_zero]
  rw [he] at hm
  apply (le_div_iff₀ (pow_pos hc 3)).2
  nlinarith

theorem integrable_polynomialEnvelope (c : ℝ) : Integrable (polynomialEnvelope c) := by
  unfold polynomialEnvelope
  simpa only [div_eq_mul_inv] using
    integrable_inv_one_add_sq.const_mul (dominationConstant c)

theorem damped_min_le_polynomialEnvelope {c t y : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hsupport : t^3*y^2 ≤ Real.pi^2) :
    Real.exp (-c * min t⁻¹ (y^2)) ≤ polynomialEnvelope c y := by
  have htinv : 0 < t⁻¹ := inv_pos.mpr ht
  have hden : 0 < 1+y^2 := by positivity
  unfold polynomialEnvelope
  apply (le_div_iff₀ hden).2
  by_cases hmin : t⁻¹ ≤ y^2
  · rw [min_eq_left hmin]
    have hexp : Real.exp (-c*t⁻¹) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) htinv.le
    have hy : y^2 ≤ Real.pi^2*(t⁻¹)^3 := by
      have hy' : y^2 ≤ Real.pi^2/t^3 := (le_div_iff₀ (pow_pos ht 3)).2 (by
        nlinarith [hsupport])
      simpa only [div_eq_mul_inv, inv_pow] using hy'
    have hprod := mul_le_mul_of_nonneg_right hy (Real.exp_pos (-c*t⁻¹)).le
    have hcubic := cubic_exp_bound hc htinv.le
    have hscaled := mul_le_mul_of_nonneg_left hcubic (sq_nonneg Real.pi)
    have hinv : 0 ≤ 1/c := by positivity
    have hterm : y^2 * Real.exp (-c*t⁻¹) ≤ 27 * Real.pi^2/c^3 := by
      calc
        y^2 * Real.exp (-c*t⁻¹) ≤ Real.pi^2*(t⁻¹)^3 * Real.exp (-c*t⁻¹) := hprod
        _ = Real.pi^2*((t⁻¹)^3 * Real.exp (-c*t⁻¹)) := by ring
        _ ≤ Real.pi^2*(27/c^3) := hscaled
        _ = 27 * Real.pi^2/c^3 := by ring
    calc
      Real.exp (-c*t⁻¹) * (1+y^2) =
          Real.exp (-c*t⁻¹) + y^2 * Real.exp (-c*t⁻¹) := by ring
      _ ≤ 1 + 27 * Real.pi^2/c^3 := add_le_add hexp hterm
      _ ≤ dominationConstant c := by unfold dominationConstant; linarith
  · rw [min_eq_right (le_of_not_ge hmin)]
    have hexp : Real.exp (-c*y^2) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg y)
    have hlinear := linear_exp_bound hc (y^2)
    have htail : 0 ≤ 27 * Real.pi^2/c^3 := by positivity
    unfold dominationConstant
    nlinarith

theorem rescaled_fourier_support {t y : ℝ} (ht : 0 ≤ t)
    (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) : t^3*y^2 ≤ Real.pi^2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg (t * Real.sqrt t * y)) hsupport 2
  have hid : (t * Real.sqrt t * y)^2 = t^3*y^2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht]
    ring
  simpa only [sq_abs, hid] using hs

theorem rescaled_fourier_bound {c t y : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) :
    Real.exp (-c * min t⁻¹ (y^2)) ≤ polynomialEnvelope c y :=
  damped_min_le_polynomialEnvelope hc ht (rescaled_fourier_support ht.le hsupport)

def supportedDamping (c t y : ℝ) : ℝ :=
  if |t * Real.sqrt t * y| ≤ Real.pi then Real.exp (-c * min t⁻¹ (y^2)) else 0

theorem measurable_supportedDamping (c t : ℝ) : Measurable (supportedDamping c t) := by
  have hs : MeasurableSet {y : ℝ | |t * Real.sqrt t * y| ≤ Real.pi} :=
    measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite hs (by fun_prop) measurable_const

theorem supportedDamping_nonneg (c t y : ℝ) : 0 ≤ supportedDamping c t y := by
  unfold supportedDamping
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem supportedDamping_le_polynomialEnvelope {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (y : ℝ) : supportedDamping c t y ≤ polynomialEnvelope c y := by
  unfold supportedDamping
  split_ifs with hs
  · exact rescaled_fourier_bound hc ht hs
  · exact polynomialEnvelope_nonneg hc y

theorem integrable_supportedDamping {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    Integrable (supportedDamping c t) := by
  apply (integrable_polynomialEnvelope c).mono' (measurable_supportedDamping c t).aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs, abs_of_nonneg (supportedDamping_nonneg c t y)]
  exact supportedDamping_le_polynomialEnvelope hc ht y

end LineSize.Fourier
end

noncomputable section
/-!
# A complex Gaussian with an imaginary mixed term

The coordinates are `(y,x)`, with Fourier frequency first.  Both diagonal
quadratic coefficients are positive; the real coupling is unrestricted.
-/


open Set MeasureTheory
open scoped Topology

namespace LineSize.GaussianIntegral

theorem cpow_half_ofReal {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ)^(1/2 : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

def kernel (a b c : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-a*p.2^2-b*p.1^2 : ℝ) : ℂ) +
    Complex.I * ((c*p.1*p.2 : ℝ) : ℂ))

theorem measurable_kernel (a b c : ℝ) : Measurable (kernel a b c) := by
  unfold kernel
  fun_prop

theorem norm_kernel (a b c : ℝ) (p : ℝ × ℝ) :
    ‖kernel a b c p‖ = Real.exp (-b*p.1^2) * Real.exp (-a*p.2^2) := by
  rw [kernel, Complex.norm_exp]
  have him : (Complex.I * ((c*p.1*p.2 : ℝ) : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [Complex.add_re, Complex.ofReal_re, him, add_zero, ← Real.exp_add]
  congr 1
  ring

theorem integrable_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Integrable (kernel a b c) (volume.prod volume) := by
  have hi := (integrable_exp_neg_mul_sq hb).mul_prod (integrable_exp_neg_mul_sq ha)
  apply hi.mono' (measurable_kernel a b c).aestronglyMeasurable
  exact ae_of_all _ (fun p => (norm_kernel a b c p).le)

theorem kernel_factor (a b c y x : ℝ) :
    kernel a b c (y,x) = ((Real.exp (-b*y^2) : ℝ) : ℂ) *
      (Complex.exp (Complex.I * ((c*y : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(a : ℂ)*(x : ℂ)^2)) := by
  rw [kernel, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow]
  ring

theorem inner_integral {a : ℝ} (ha : 0 < a) (b c y : ℝ) :
    (∫ x : ℝ, kernel a b c (y,x)) =
      (Real.sqrt (Real.pi/a) : ℂ) *
        Complex.exp (((-(b+c^2/(4*a))*y^2 : ℝ) : ℂ)) := by
  simp_rw [kernel_factor]
  rw [integral_const_mul,
    fourierIntegral_gaussian (by simpa only [Complex.ofReal_re] using ha) ((c*y : ℝ) : ℂ)]
  have hroot : ((Real.pi : ℂ)/(a : ℂ))^(1/2 : ℂ) = (Real.sqrt (Real.pi/a) : ℂ) := by
    rw [← Complex.ofReal_div]
    exact cpow_half_ofReal (div_nonneg Real.pi_pos.le ha.le)
  rw [hroot, Complex.ofReal_exp]
  calc
    Complex.exp (((-b*y^2 : ℝ) : ℂ)) *
        ((Real.sqrt (Real.pi/a) : ℂ) *
          Complex.exp (-((c*y : ℝ) : ℂ)^2/(4*(a : ℂ)))) =
      (Real.sqrt (Real.pi/a) : ℂ) *
        (Complex.exp (((-b*y^2 : ℝ) : ℂ)) *
          Complex.exp (-((c*y : ℝ) : ℂ)^2/(4*(a : ℂ)))) := by ring
    _ = (Real.sqrt (Real.pi/a) : ℂ) *
        Complex.exp (((-(b+c^2/(4*a))*y^2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      apply congrArg (fun z : ℂ => (Real.sqrt (Real.pi/a) : ℂ) * Complex.exp z)
      simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring

theorem iterated_integral_product {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∫ y : ℝ, ∫ x : ℝ, kernel a b c (y,x)) =
      (Real.sqrt (Real.pi/a) : ℂ) *
        (Real.sqrt (Real.pi/(b+c^2/(4*a))) : ℂ) := by
  simp_rw [inner_integral ha]
  rw [integral_const_mul]
  simp_rw [← Complex.ofReal_exp]
  rw [integral_complex_ofReal, integral_gaussian]

theorem effective_quadratic_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    0 < b+c^2/(4*a) := by positivity

theorem determinant_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    0 < 4*a*b+c^2 := by positivity

theorem sqrt_normalization {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    Real.sqrt (Real.pi/a) * Real.sqrt (Real.pi/(b+c^2/(4*a))) =
      2*Real.pi/Real.sqrt (4*a*b+c^2) := by
  let d := b+c^2/(4*a)
  let D := 4*a*b+c^2
  have hd : 0 < d := effective_quadratic_pos ha hb c
  have hD : 0 < D := determinant_pos ha hb c
  have h4a : 4*a ≠ 0 := ne_of_gt (by positivity : 0 < 4*a)
  have hident : D = 4*a*d := by
    calc
      D = 4*a*b+c^2*((4*a)/(4*a)) := by
        dsimp [D]
        rw [div_self h4a, mul_one]
      _ = 4*a*d := by dsimp [d]; ring
  have hsa : (Real.sqrt (Real.pi/a))^2 = Real.pi/a :=
    Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)
  have hsd : (Real.sqrt (Real.pi/d))^2 = Real.pi/d :=
    Real.sq_sqrt (div_nonneg Real.pi_pos.le hd.le)
  have hsD : (Real.sqrt D)^2 = D := Real.sq_sqrt hD.le
  have hsq : (Real.sqrt (Real.pi/a) * Real.sqrt (Real.pi/d) * Real.sqrt D)^2 =
      (2*Real.pi)^2 := by
    rw [mul_pow, mul_pow, hsa, hsd, hsD, hident]
    calc
      (Real.pi/a) * (Real.pi/d) * (4*a*d) =
          4*Real.pi^2*((a/a)*(d/d)) := by ring
      _ = 4*Real.pi^2 := by simp only [div_self ha.ne', div_self hd.ne', mul_one]
      _ = (2*Real.pi)^2 := by ring
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 hD))).2
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq

theorem iterated_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (∫ y : ℝ, ∫ x : ℝ, kernel a b c (y,x)) =
      ((2*Real.pi/Real.sqrt (4*a*b+c^2) : ℝ) : ℂ) := by
  rw [iterated_integral_product ha, ← Complex.ofReal_mul, sqrt_normalization ha hb]

theorem integral_kernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    (∫ p : ℝ × ℝ, kernel a b c p ∂(volume.prod volume)) =
      ((2*Real.pi/Real.sqrt (4*a*b+c^2) : ℝ) : ℂ) := by
  rw [integral_prod _ (integrable_kernel ha hb c)]
  exact iterated_integral ha hb c

end LineSize.GaussianIntegral
end

noncomputable section
/-! Coefficients of a finite product of weighted geometric series count
nonnegative gap vectors. All coefficient computations use finite sets. -/
namespace LineSize.Generating

open Finset PowerSeries

def geometric (w : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => if w ∣ n then 1 else 0)

@[simp] theorem coeff_geometric (w n : ℕ) :
    coeff n (geometric w)=if w ∣ n then 1 else 0 := by
  simp only [geometric,PowerSeries.coeff_mk]

theorem geometric_eq_expand (w : ℕ) (hw : w ≠ 0) :
    geometric w=PowerSeries.expand w hw (PowerSeries.mk 1 : PowerSeries ℚ) := by
  ext n
  rw [coeff_geometric,PowerSeries.coeff_expand]
  rfl

theorem geometric_mul_one_sub (w : ℕ) (hw : 0 < w) :
    geometric w*(1-(PowerSeries.X : PowerSeries ℚ)^w)=1 := by
  have h := congrArg (PowerSeries.expand w (Nat.ne_of_gt hw))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simpa only [map_mul,map_sub,map_one,PowerSeries.expand_X,
    ← geometric_eq_expand w (Nat.ne_of_gt hw)] using h

def geometricPartial (w N : ℕ) : PowerSeries ℚ :=
  ∑ k ∈ range (N+1), (PowerSeries.X : PowerSeries ℚ)^(w*k)

def AgreeTo (N : ℕ) (f g : PowerSeries ℚ) : Prop :=
  ∀ n, n ≤ N → coeff n f=coeff n g

theorem agreeTo_refl (N : ℕ) (f : PowerSeries ℚ) : AgreeTo N f f := by
  intro _ _
  rfl

theorem agreeTo_mul (N : ℕ) (f g f' g' : PowerSeries ℚ)
    (hf : AgreeTo N f f') (hg : AgreeTo N g g') : AgreeTo N (f*g) (f'*g') := by
  intro n hn
  rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have hsum := mem_antidiagonal.mp hij
  rw [hf i (by omega),hg j (by omega)]

theorem agreeTo_prod {ι : Type*} [DecidableEq ι] (N : ℕ) (s : Finset ι)
    (f g : ι → PowerSeries ℚ) (h : ∀ i ∈ s, AgreeTo N (f i) (g i)) :
    AgreeTo N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _h n _hn
    simp only [prod_empty]
  | @insert i s hi ih =>
    intro h
    rw [prod_insert hi,prod_insert hi]
    exact agreeTo_mul N _ _ _ _ (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem geometricPartial_agree (w N : ℕ) (hw : 0 < w) :
    AgreeTo N (geometricPartial w N) (geometric w) := by
  intro n hn
  rw [coeff_geometric]
  simp only [geometricPartial,map_sum,PowerSeries.coeff_X_pow]
  by_cases hdiv : w ∣ n
  · obtain ⟨k,hk⟩ := hdiv
    have hkn : k ≤ n := by
      rw [hk]
      have hm : 1*k ≤ w*k := Nat.mul_le_mul_right k (by omega)
      simpa only [one_mul] using hm
    have hmem : k ∈ range (N+1) := mem_range.mpr (by omega)
    rw [if_pos (show w ∣ n from ⟨k,hk⟩)]
    calc
      (∑ j ∈ range (N+1), if n=w*j then (1 : ℚ) else 0) =
          (if n=w*k then 1 else 0) := by
        apply sum_eq_single k
        · intro j _hj hne
          apply if_neg
          intro heq
          exact hne (Nat.eq_of_mul_eq_mul_left hw (hk.symm.trans heq)).symm
        · exact fun hnot => (hnot hmem).elim
      _ = 1 := if_pos hk
  · rw [if_neg hdiv]
    apply sum_eq_zero
    intro k _hk
    exact if_neg (fun heq => hdiv ⟨k,heq⟩)

def gapWeight (r : ℕ) (z : Fin r → ℕ) : ℕ :=
  ∑ j : Fin r, (j.val+1)*z j

def gapBox (r N : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset (fun _ : Fin r => range (N+1))

@[simp] theorem mem_gapBox (r N : ℕ) (z : Fin r → ℕ) :
    z ∈ gapBox r N ↔ ∀ j, z j ≤ N := by
  simp only [gapBox,Fintype.mem_piFinset,mem_range,Nat.lt_succ_iff]

theorem coordinate_le_gapWeight (r : ℕ) (z : Fin r → ℕ) (j : Fin r) :
    z j ≤ gapWeight r z := by
  calc
    z j ≤ (j.val+1)*z j := by
      simpa only [one_mul] using Nat.mul_le_mul_right (z j) (show 1 ≤ j.val+1 by omega)
    _ ≤ gapWeight r z := by
      change (j.val+1)*z j ≤ ∑ i : Fin r, (i.val+1)*z i
      exact single_le_sum (f := fun i : Fin r => (i.val+1)*z i)
        (fun _ _ => Nat.zero_le _) (mem_univ j)

def gapVectors (r n : ℕ) : Finset (Fin r → ℕ) :=
  (gapBox r n).filter (fun z => gapWeight r z=n)

@[simp] theorem mem_gapVectors (r n : ℕ) (z : Fin r → ℕ) :
    z ∈ gapVectors r n ↔ gapWeight r z=n := by
  rw [gapVectors,mem_filter,mem_gapBox]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    intro j
    exact (coordinate_le_gapWeight r z j).trans h.le

def gapCount (r n : ℕ) : ℕ := (gapVectors r n).card

def gapSeries (r : ℕ) : PowerSeries ℚ :=
  ∏ j : Fin r, geometric (j.val+1)

theorem partial_product (r N : ℕ) :
    (∏ j : Fin r, geometricPartial (j.val+1) N)=
      ∑ z ∈ gapBox r N, (PowerSeries.X : PowerSeries ℚ)^(gapWeight r z) := by
  unfold geometricPartial gapBox
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro z _hz
  rw [prod_pow_eq_pow_sum]
  rfl

theorem partial_product_agree (r N : ℕ) :
    AgreeTo N (∏ j : Fin r, geometricPartial (j.val+1) N) (gapSeries r) := by
  apply agreeTo_prod
  intro j _hj
  exact geometricPartial_agree (j.val+1) N (by omega)

theorem coeff_partial_product (r n : ℕ) :
    coeff n (∏ j : Fin r, geometricPartial (j.val+1) n)=(gapCount r n : ℚ) := by
  rw [partial_product,map_sum]
  simp only [PowerSeries.coeff_X_pow]
  simpa only [gapCount,gapVectors,eq_comm] using
    (sum_boole (R := ℚ) (fun z => n=gapWeight r z) (gapBox r n))

/-- A finite product of geometric series counts unrestricted gap vectors
of each exact weighted size. -/
theorem coeff_gapSeries (r n : ℕ) : coeff n (gapSeries r)=(gapCount r n : ℚ) := by
  rw [← partial_product_agree r n n le_rfl]
  exact coeff_partial_product r n

theorem gapSeries_mul_denominator (r : ℕ) :
    gapSeries r*(∏ j : Fin r, (1-(PowerSeries.X : PowerSeries ℚ)^(j.val+1)))=1 := by
  rw [gapSeries,← prod_mul_distrib]
  apply prod_eq_one
  intro j _hj
  exact geometric_mul_one_sub (j.val+1) (by omega)

end LineSize.Generating
end

noncomputable section
/-! A noncollinear finite set in the real plane has an ordinary line. -/


open scoped Classical

namespace LineSize.SylvesterGallai

/-- A point in the 2D real affine plane. -/
abbrev Point := ℝ × ℝ

/-- 2D cross product (determinant) of two vectors. -/
def cross (u v : Point) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- 2D dot product of two vectors. -/
def dot (u v : Point) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Squared Euclidean norm of a 2D vector. -/
def sqNorm (u : Point) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Signed area of triangle formed by three points p, q, r. -/
def signedArea (p q r : Point) : ℝ :=
  cross (q.1 - p.1, q.2 - p.2) (r.1 - p.1, r.2 - p.2)

/-- Three points in the plane are collinear if the triangle they form has zero signed area. -/
def Collinear (p q r : Point) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) = 0

/-- A finite set of points `S` is collinear if all triples in `S` are collinear. -/
def SetCollinear (S : Finset Point) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, Collinear p q r

/-- A line determined by two distinct points `p ≠ q`. -/
def lineThrough (p q : Point) : Set Point :=
  { r | Collinear p q r }

/-- An ordinary line with respect to a finite point set `S` is a line passing through
exactly two points of `S`. -/
def IsOrdinaryLine (S : Finset Point) (p q : Point) : Prop :=
  p ∈ S ∧ q ∈ S ∧ p ≠ q ∧ (∀ r ∈ S, Collinear p q r → r = p ∨ r = q)

lemma collinear_iff_signedArea (p q r : Point) :
    Collinear p q r ↔ signedArea p q r = 0 :=
  Iff.rfl

lemma signedArea_perm (p q r : Point) : signedArea p r q = - signedArea p q r := by
  dsimp [signedArea, cross]
  ring

lemma signedArea_cyclic (p q r : Point) : signedArea q r p = signedArea p q r := by
  dsimp [signedArea, cross]
  ring

lemma collinear_perm (p q r : Point) : Collinear p r q ↔ Collinear p q r := by
  rw [collinear_iff_signedArea, collinear_iff_signedArea, signedArea_perm, neg_eq_zero]

lemma collinear_perm_left (p q r : Point) : Collinear q p r ↔ Collinear p q r := by
  rw [collinear_iff_signedArea, collinear_iff_signedArea]
  have : signedArea q p r = - signedArea p q r := by
    dsimp [signedArea, cross]
    ring
  rw [this, neg_eq_zero]

lemma collinear_cyclic (p q r : Point) : Collinear q r p ↔ Collinear p q r := by
  rw [collinear_iff_signedArea, collinear_iff_signedArea, signedArea_cyclic]

lemma signedArea_self_left (p q : Point) : signedArea p p q = 0 := by
  dsimp [signedArea, cross]
  ring

lemma signedArea_self_right (p q : Point) : signedArea p q p = 0 := by
  dsimp [signedArea, cross]
  ring

lemma collinear_self_left (p q : Point) : Collinear p p q := by
  rw [collinear_iff_signedArea]
  exact signedArea_self_left p q

lemma collinear_self_right (p q : Point) : Collinear p q p := by
  rw [collinear_iff_signedArea]
  exact signedArea_self_right p q

lemma sqNorm_pos_of_ne {u : Point} (h : u ≠ (0, 0)) : 0 < sqNorm u := by
  dsimp [sqNorm]
  have h1 : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
    contrapose! h
    ext
    · exact h.1
    · exact h.2
  rcases h1 with h1 | h2
  · have : 0 < u.1 ^ 2 := sq_pos_of_ne_zero h1
    have : 0 ≤ u.2 ^ 2 := sq_nonneg _
    linarith
  · have : 0 < u.2 ^ 2 := sq_pos_of_ne_zero h2
    have : 0 ≤ u.1 ^ 2 := sq_nonneg _
    linarith

lemma sqNorm_pos_of_points_ne {p q : Point} (h : p ≠ q) :
    0 < sqNorm (q.1 - p.1, q.2 - p.2) := by
  apply sqNorm_pos_of_ne
  intro h0
  apply h
  ext
  · linarith [congr_arg Prod.fst h0]
  · linarith [congr_arg Prod.snd h0]

lemma sqNorm_ne_zero_of_points_ne {p q : Point} (h : p ≠ q) :
    sqNorm (q.1 - p.1, q.2 - p.2) ≠ 0 :=
  (sqNorm_pos_of_points_ne h).ne'

/-- Squared Euclidean distance from point `p` to the line through `a` and `b`. -/
def distSq (p a b : Point) : ℝ :=
  (signedArea a b p) ^ 2 / sqNorm (b.1 - a.1, b.2 - a.2)

lemma distSq_pos {p a b : Point} (hab : a ≠ b) (hp : ¬ Collinear a b p) :
    0 < distSq p a b := by
  dsimp [distSq]
  have h_area_ne : signedArea a b p ≠ 0 := by
    intro h0
    apply hp
    rw [collinear_iff_signedArea]
    exact h0
  have h_num_pos : 0 < (signedArea a b p) ^ 2 := sq_pos_of_ne_zero h_area_ne
  have h_den_pos : 0 < sqNorm (b.1 - a.1, b.2 - a.2) := sqNorm_pos_of_points_ne hab
  exact div_pos h_num_pos h_den_pos

/-- Candidate triples `(p, a, b)` with `p, a, b ∈ S`, `a ≠ b`, and `p` not on line `(a, b)`. -/
def candidateTriples (S : Finset Point) : Finset (Point × (Point × Point)) :=
  (S ×ˢ (S ×ˢ S)).filter (fun ⟨p, a, b⟩ => a ≠ b ∧ ¬ Collinear a b p)

lemma candidateTriples_nonempty {S : Finset Point} (h_non_collinear : ¬ SetCollinear S) :
    (candidateTriples S).Nonempty := by
  dsimp [SetCollinear] at h_non_collinear
  have : ∃ a ∈ S, ∃ b ∈ S, ∃ p ∈ S, ¬ Collinear a b p := by
    by_contra hc
    apply h_non_collinear
    intro a ha b hb p hp
    by_contra hnp
    exact hc ⟨a, ha, b, hb, p, hp, hnp⟩
  rcases this with ⟨a, ha, b, hb, p, hp, hnp⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hnp (collinear_self_left a p)
  refine ⟨⟨p, a, b⟩, ?_⟩
  rw [candidateTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  refine ⟨⟨hp, ha, hb⟩, hab, hnp⟩

lemma collinear_param_of_collinear (a0 b0 r : Point) (hne : a0 ≠ b0) (hcol : Collinear a0 b0 r) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    let t := dot (r.1 - a0.1, r.2 - a0.2) v / sqNorm v
    r = (a0.1 + t * v.1, a0.2 + t * v.2) := by
  intro v t
  have hv_ne : sqNorm v ≠ 0 := sqNorm_ne_zero_of_points_ne hne
  dsimp [Collinear, signedArea, cross] at hcol
  ext
  · dsimp [t, dot, sqNorm, v]
    have hv_ne' : (b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2 ≠ 0 := hv_ne
    have hX : ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) =
        (r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2) :=
      div_mul_cancel₀ _ hv_ne'
    have : (r.1 - a0.1) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) =
        (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * (b0.1 - a0.1)) *
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) := by
      calc
        (r.1 - a0.1) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2)
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.1 - a0.1) -
            (b0.2 - a0.2) * ((b0.1 - a0.1) * (r.2 - a0.2) - (b0.2 - a0.2) * (r.1 - a0.1)) := by ring
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.1 - a0.1) -
            (b0.2 - a0.2) * 0 := by rw [hcol]
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.1 - a0.1) := by ring
        _ = (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2)) *
            (b0.1 - a0.1) := by rw [hX]
        _ = (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * (b0.1 - a0.1)) *
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) := by ring
    have h_eq := mul_right_cancel₀ hv_ne' this
    linarith
  · dsimp [t, dot, sqNorm, v]
    have hv_ne' : (b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2 ≠ 0 := hv_ne
    have hX : ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) =
        (r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2) :=
      div_mul_cancel₀ _ hv_ne'
    have : (r.2 - a0.2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) =
        (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * (b0.2 - a0.2)) *
        ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) := by
      calc
        (r.2 - a0.2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2)
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.2 - a0.2) +
            (b0.1 - a0.1) * ((b0.1 - a0.1) * (r.2 - a0.2) - (b0.2 - a0.2) * (r.1 - a0.1)) := by ring
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.2 - a0.2) +
            (b0.1 - a0.1) * 0 := by rw [hcol]
        _ = ((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) * (b0.2 - a0.2) := by ring
        _ = (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2)) *
            (b0.2 - a0.2) := by rw [hX]
        _ = (((r.1 - a0.1) * (b0.1 - a0.1) + (r.2 - a0.2) * (b0.2 - a0.2)) /
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) * (b0.2 - a0.2)) *
            ((b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2) := by ring
    have h_eq := mul_right_cancel₀ hv_ne' this
    linarith

lemma collinear_of_param (a0 b0 : Point) (t : ℝ) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    Collinear a0 b0 (a0.1 + t * v.1, a0.2 + t * v.2) := by
  intro v
  rw [collinear_iff_signedArea]
  dsimp [signedArea, cross, v]
  ring

lemma collinear_iff_param (a0 b0 r : Point) (hne : a0 ≠ b0) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    Collinear a0 b0 r ↔ ∃ t : ℝ, r = (a0.1 + t * v.1, a0.2 + t * v.2) := by
  intro v
  constructor
  · intro hcol
    refine ⟨dot (r.1 - a0.1, r.2 - a0.2) v / sqNorm v, ?_⟩
    exact collinear_param_of_collinear a0 b0 r hne hcol
  · rintro ⟨t, rfl⟩
    exact collinear_of_param a0 b0 t

lemma param_inj (a0 b0 : Point) (hne : a0 ≠ b0) (t1 t2 : ℝ) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    (a0.1 + t1 * v.1, a0.2 + t1 * v.2) = (a0.1 + t2 * v.1, a0.2 + t2 * v.2) → t1 = t2 := by
  intro v heq
  have hv_ne : sqNorm v ≠ 0 := sqNorm_ne_zero_of_points_ne hne
  have h1 : (t1 - t2) * v.1 = 0 := by
    have hfst := congr_arg Prod.fst heq
    dsimp at hfst
    linarith
  have h2 : (t1 - t2) * v.2 = 0 := by
    have hsnd := congr_arg Prod.snd heq
    dsimp at hsnd
    linarith
  have : (t1 - t2) ^ 2 * sqNorm v = 0 := by
    dsimp [sqNorm]
    calc
      (t1 - t2) ^ 2 * (v.1 ^ 2 + v.2 ^ 2)
      _ = ((t1 - t2) * v.1) ^ 2 + ((t1 - t2) * v.2) ^ 2 := by ring
      _ = 0 ^ 2 + 0 ^ 2 := by rw [h1, h2]
      _ = 0 := by ring
  cases mul_eq_zero.mp this with
  | inl h =>
    have : t1 - t2 = 0 := sq_eq_zero_iff.mp h
    linarith
  | inr h =>
    exact False.elim (hv_ne h)

lemma signedArea_param (a0 b0 p : Point) (t1 t2 : ℝ) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    let a : Point := (a0.1 + t1 * v.1, a0.2 + t1 * v.2)
    let b : Point := (a0.1 + t2 * v.1, a0.2 + t2 * v.2)
    signedArea p a b = (t2 - t1) * signedArea a0 b0 p := by
  intro v a b
  dsimp [signedArea, cross, a, b, v]
  ring

lemma pythagorean_decomp (a0 b0 p : Point) (hne : a0 ≠ b0) (t : ℝ) :
    let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
    let t_q := dot (p.1 - a0.1, p.2 - a0.2) v / sqNorm v
    let a : Point := (a0.1 + t * v.1, a0.2 + t * v.2)
    sqNorm (a.1 - p.1, a.2 - p.2) = (t - t_q) ^ 2 * sqNorm v + (signedArea a0 b0 p) ^ 2 / sqNorm v := by
  intro v t_q a
  have hv_ne : sqNorm v ≠ 0 := sqNorm_ne_zero_of_points_ne hne
  dsimp [sqNorm, dot, t_q, a, v, signedArea, cross]
  have hv_ne' : (b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2 ≠ 0 := hv_ne
  field_simp
  ring

lemma exists_closer_pair_sorted (t1 t2 t3 tq : ℝ) (h12 : t1 < t2) (h23 : t2 < t3) :
    ∃ (ti tj : ℝ), (ti = t1 ∨ ti = t2 ∨ ti = t3) ∧
                   (tj = t1 ∨ tj = t2 ∨ tj = t3) ∧
                   ti ≠ tj ∧
                   (tj - ti) ^ 2 ≤ (ti - tq) ^ 2 := by
  by_cases hq : tq ≤ t2
  · refine ⟨t3, t2, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), h23.ne', ?_⟩
    nlinarith
  · refine ⟨t1, t2, Or.inl rfl, Or.inr (Or.inl rfl), h12.ne, ?_⟩
    nlinarith

lemma exists_closer_pair_1d (t1 t2 t3 tq : ℝ) (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    ∃ (ti tj : ℝ), (ti = t1 ∨ ti = t2 ∨ ti = t3) ∧
                   (tj = t1 ∨ tj = t2 ∨ tj = t3) ∧
                   ti ≠ tj ∧
                   (tj - ti) ^ 2 ≤ (ti - tq) ^ 2 := by
  rcases lt_or_gt_of_ne h12 with h12_lt | h12_gt
  · rcases lt_or_gt_of_ne h23 with h23_lt | h23_gt
    · exact exists_closer_pair_sorted t1 t2 t3 tq h12_lt h23_lt
    · rcases lt_or_gt_of_ne h13 with h13_lt | h13_gt
      · rcases exists_closer_pair_sorted t1 t3 t2 tq h13_lt h23_gt with ⟨ti, tj, hti, htj, hne, hle⟩
        refine ⟨ti, tj, ?_, ?_, hne, hle⟩
        · rcases hti with rfl | rfl | rfl <;> simp
        · rcases htj with rfl | rfl | rfl <;> simp
      · rcases exists_closer_pair_sorted t3 t1 t2 tq h13_gt h12_lt with ⟨ti, tj, hti, htj, hne, hle⟩
        refine ⟨ti, tj, ?_, ?_, hne, hle⟩
        · rcases hti with rfl | rfl | rfl <;> simp
        · rcases htj with rfl | rfl | rfl <;> simp
  · rcases lt_or_gt_of_ne h13 with h13_lt | h13_gt
    · rcases exists_closer_pair_sorted t2 t1 t3 tq h12_gt h13_lt with ⟨ti, tj, hti, htj, hne, hle⟩
      refine ⟨ti, tj, ?_, ?_, hne, hle⟩
      · rcases hti with rfl | rfl | rfl <;> simp
      · rcases htj with rfl | rfl | rfl <;> simp
    · rcases lt_or_gt_of_ne h23 with h23_lt | h23_gt
      · rcases exists_closer_pair_sorted t2 t3 t1 tq h23_lt h13_gt with ⟨ti, tj, hti, htj, hne, hle⟩
        refine ⟨ti, tj, ?_, ?_, hne, hle⟩
        · rcases hti with rfl | rfl | rfl <;> simp
        · rcases htj with rfl | rfl | rfl <;> simp
      · rcases exists_closer_pair_sorted t3 t2 t1 tq h23_gt h12_gt with ⟨ti, tj, hti, htj, hne, hle⟩
        refine ⟨ti, tj, ?_, ?_, hne, hle⟩
        · rcases hti with rfl | rfl | rfl <;> simp
        · rcases htj with rfl | rfl | rfl <;> simp

/-- Every finite noncollinear set of points in the real Euclidean plane contains an ordinary line. -/
theorem sylvester_gallai (S : Finset Point) (h_non_collinear : ¬ SetCollinear S) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ IsOrdinaryLine S p q := by
  have h_ne : (candidateTriples S).Nonempty := candidateTriples_nonempty h_non_collinear
  rcases Finset.exists_min_image (candidateTriples S) (fun ⟨p, a, b⟩ => distSq p a b) h_ne with
    ⟨⟨p0, a0, b0⟩, h_mem_min, h_le_min⟩
  rw [candidateTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product] at h_mem_min
  rcases h_mem_min with ⟨⟨hp0, ha0, hb0⟩, ha0b0_ne, h_p0_not_collinear⟩
  refine ⟨a0, ha0, b0, hb0, ha0b0_ne, ?_⟩
  refine ⟨ha0, hb0, ha0b0_ne, ?_⟩
  intro c hc h_collinear_c
  by_contra hc_not_a0b0
  have hc_ne_a0 : c ≠ a0 := by
    intro hc_a0
    apply hc_not_a0b0
    exact Or.inl hc_a0
  have hc_ne_b0 : c ≠ b0 := by
    intro hc_b0
    apply hc_not_a0b0
    exact Or.inr hc_b0
  let v : Point := (b0.1 - a0.1, b0.2 - a0.2)
  have hv_ne : sqNorm v ≠ 0 := sqNorm_ne_zero_of_points_ne ha0b0_ne
  let t_c := dot (c.1 - a0.1, c.2 - a0.2) v / sqNorm v
  have hc_param : c = (a0.1 + t_c * v.1, a0.2 + t_c * v.2) :=
    collinear_param_of_collinear a0 b0 c ha0b0_ne h_collinear_c
  have ha0_param : a0 = (a0.1 + 0 * v.1, a0.2 + 0 * v.2) := by
    dsimp [v]; ext <;> ring
  have hb0_param : b0 = (a0.1 + 1 * v.1, a0.2 + 1 * v.2) := by
    dsimp [v]; ext <;> ring
  have ht_0_1 : (0 : ℝ) ≠ 1 := by norm_num
  have ht_0_c : (0 : ℝ) ≠ t_c := by
    intro h_eq
    apply hc_ne_a0
    rw [hc_param, ← h_eq, ← ha0_param]
  have ht_1_c : (1 : ℝ) ≠ t_c := by
    intro h_eq
    apply hc_ne_b0
    rw [hc_param, ← h_eq, ← hb0_param]
  let t_q := dot (p0.1 - a0.1, p0.2 - a0.2) v / sqNorm v
  rcases exists_closer_pair_1d 0 1 t_c t_q ht_0_1 ht_0_c ht_1_c with ⟨ti, tj, hti, htj, hti_tj_ne, h_sq_le⟩
  let a : Point := (a0.1 + ti * v.1, a0.2 + ti * v.2)
  let b : Point := (a0.1 + tj * v.1, a0.2 + tj * v.2)
  have ha_mem_S : a ∈ S := by
    dsimp [a]
    rcases hti with rfl | rfl | rfl
    · rw [← ha0_param]; exact ha0
    · rw [← hb0_param]; exact hb0
    · rw [← hc_param]; exact hc
  have hb_mem_S : b ∈ S := by
    dsimp [b]
    rcases htj with rfl | rfl | rfl
    · rw [← ha0_param]; exact ha0
    · rw [← hb0_param]; exact hb0
    · rw [← hc_param]; exact hc
  have hab_ne : a ≠ b := by
    intro h_ab_eq
    have : ti = tj := param_inj a0 b0 ha0b0_ne ti tj h_ab_eq
    exact hti_tj_ne this
  have hp0_a_ne : p0 ≠ a := by
    rintro rfl
    apply h_p0_not_collinear
    dsimp [a]
    rcases hti with rfl | rfl | rfl
    · have : (a0.1 + 0 * v.1, a0.2 + 0 * v.2) = a0 := ha0_param.symm
      rw [this]
      exact collinear_self_right a0 b0
    · have : (a0.1 + 1 * v.1, a0.2 + 1 * v.2) = b0 := hb0_param.symm
      rw [this]
      rw [collinear_iff_signedArea]
      dsimp [signedArea, cross]
      ring
    · have : (a0.1 + t_c * v.1, a0.2 + t_c * v.2) = c := hc_param.symm
      rw [this]
      exact h_collinear_c
  have h_not_collinear_p0_a_b : ¬ Collinear p0 a b := by
    intro h_col
    have h_area : signedArea p0 a b = 0 := h_col
    have h_param_area : signedArea p0 a b = (tj - ti) * signedArea a0 b0 p0 := by
      dsimp [signedArea, cross, a, b, v]
      ring
    rw [h_param_area] at h_area
    cases mul_eq_zero.mp h_area with
    | inl h_t =>
      have : ti = tj := by linarith
      exact hti_tj_ne this
    | inr h_p0 =>
      apply h_p0_not_collinear
      rw [collinear_iff_signedArea]
      exact h_p0
  have h_pair_mem : (⟨b, p0, a⟩ : Point × (Point × Point)) ∈ candidateTriples S := by
    rw [candidateTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_product]
    refine ⟨⟨hb_mem_S, hp0, ha_mem_S⟩, hp0_a_ne, h_not_collinear_p0_a_b⟩
  have h_min_le := h_le_min ⟨b, p0, a⟩ h_pair_mem
  have h_area_a0b0p0_ne : signedArea a0 b0 p0 ≠ 0 := by
    intro h0
    apply h_p0_not_collinear
    rw [collinear_iff_signedArea]
    exact h0
  have h_sq_area_pos : 0 < (signedArea a0 b0 p0) ^ 2 := sq_pos_of_ne_zero h_area_a0b0p0_ne
  have h_sqNorm_v_pos : 0 < sqNorm v := sqNorm_pos_of_points_ne ha0b0_ne
  have h_strict_less : distSq b p0 a < distSq p0 a0 b0 := by
    dsimp [distSq]
    have h_area_b_p0_a : signedArea p0 a b = (tj - ti) * signedArea a0 b0 p0 := by
      dsimp [signedArea, cross, a, b, v]
      ring
    rw [h_area_b_p0_a]
    have h_num : ((tj - ti) * signedArea a0 b0 p0) ^ 2 = (tj - ti) ^ 2 * (signedArea a0 b0 p0) ^ 2 := by ring
    rw [h_num]
    have h_pyth : sqNorm (a.1 - p0.1, a.2 - p0.2) = (ti - t_q) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v := by
      dsimp [sqNorm, dot, t_q, a, v, signedArea, cross]
      have hv_ne' : (b0.1 - a0.1) ^ 2 + (b0.2 - a0.2) ^ 2 ≠ 0 := hv_ne
      field_simp
      ring
    rw [h_pyth]
    have h_sq_diff_pos : 0 < (tj - ti) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hti_tj_ne))
    have h_den_left : (tj - ti) ^ 2 * sqNorm v ≤ (ti - t_q) ^ 2 * sqNorm v := by
      nlinarith
    have h_offset_pos : 0 < (signedArea a0 b0 p0) ^ 2 / sqNorm v := div_pos h_sq_area_pos h_sqNorm_v_pos
    have h_den_pos : 0 < (ti - t_q) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v := by
      have : 0 ≤ (ti - t_q) ^ 2 * sqNorm v := by positivity
      linarith
    have h_frac_le : (tj - ti) ^ 2 * (signedArea a0 b0 p0) ^ 2 / ((ti - t_q) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) ≤
        (tj - ti) ^ 2 * (signedArea a0 b0 p0) ^ 2 / ((tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · have : 0 ≤ (tj - ti) ^ 2 * sqNorm v := by positivity
        linarith
      · linarith
    have h_frac_lt : (tj - ti) ^ 2 * (signedArea a0 b0 p0) ^ 2 / ((tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) <
        (signedArea a0 b0 p0) ^ 2 / sqNorm v := by
      have h_alg : (signedArea a0 b0 p0) ^ 2 / sqNorm v -
          (tj - ti) ^ 2 * (signedArea a0 b0 p0) ^ 2 / ((tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) =
          ((signedArea a0 b0 p0) ^ 2 / sqNorm v) * ((signedArea a0 b0 p0) ^ 2 / sqNorm v) /
          ((tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) := by
        have h_d1 : sqNorm v ≠ 0 := hv_ne
        have h_d2 : (tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v ≠ 0 := by
          have : 0 < (tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v := by
            have : 0 ≤ (tj - ti) ^ 2 * sqNorm v := by positivity
            linarith
          linarith
        field_simp
        ring
      have h_diff_pos : 0 < ((signedArea a0 b0 p0) ^ 2 / sqNorm v) * ((signedArea a0 b0 p0) ^ 2 / sqNorm v) /
          ((tj - ti) ^ 2 * sqNorm v + (signedArea a0 b0 p0) ^ 2 / sqNorm v) := by
        apply div_pos
        · exact mul_pos h_offset_pos h_offset_pos
        · have : 0 ≤ (tj - ti) ^ 2 * sqNorm v := by positivity
          linarith
      linarith
    exact lt_of_le_of_lt h_frac_le h_frac_lt
  linarith


end LineSize.SylvesterGallai
end

noncomputable section
/-!
# Integration on a shifted lattice

The half-open cells start at `c` and have positive width `h`.  The step
function is zero to the left of `c`, including when the natural floor would
otherwise select index zero.  The integral identity is an equality of actual
Bochner integrals, with absolute summability supplying integrability.
-/


open Set MeasureTheory
open scoped ENNReal NNReal Topology

namespace LineSize.Lattice

def cell (h c : ℝ) (r : ℕ) : Set ℝ :=
  Ico (c + h * (r : ℝ)) (c + h * ((r : ℝ) + 1))

def leftEndpoint (h c x : ℝ) : ℝ := c + h * (⌊(x-c)/h⌋₊ : ℝ)

def step {E : Type*} [Zero E] (h c : ℝ) (A : ℕ → E) (x : ℝ) : E :=
  if x < c then 0 else A ⌊(x-c)/h⌋₊

theorem measurableSet_cell (h c : ℝ) (r : ℕ) : MeasurableSet (cell h c r) :=
  measurableSet_Ico

theorem mem_cell_iff {h c x : ℝ} {r : ℕ} (hh : 0 < h) :
    x ∈ cell h c r ↔ c ≤ x ∧ ⌊(x-c)/h⌋₊ = r := by
  constructor
  · intro hx
    have hxc : c ≤ x := by
      have hr : 0 ≤ h * (r : ℝ) := mul_nonneg hh.le (Nat.cast_nonneg r)
      exact le_trans (by linarith) hx.1
    refine ⟨hxc, (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hxc) hh.le)).2 ?_⟩
    constructor
    · apply (le_div_iff₀ hh).2
      linarith [hx.1]
    · apply (div_lt_iff₀ hh).2
      linarith [hx.2]
  · rintro ⟨hxc, hr⟩
    have hb := (Nat.floor_eq_iff (div_nonneg (sub_nonneg.mpr hxc) hh.le)).1 hr
    constructor
    · have hb0 := (le_div_iff₀ hh).1 hb.1
      nlinarith
    · have hb1 := (div_lt_iff₀ hh).1 hb.2
      nlinarith

theorem cell_cover {h c : ℝ} (hh : 0 < h) : (⋃ r : ℕ, cell h c r) = Ici c := by
  ext x
  simp only [mem_iUnion, mem_cell_iff hh, mem_Ici]
  exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨⌊(x-c)/h⌋₊, hx, rfl⟩⟩

theorem cells_disjoint {h c : ℝ} (hh : 0 < h) {r s : ℕ} (hrs : r ≠ s) :
    Disjoint (cell h c r) (cell h c s) := by
  apply disjoint_left.2
  intro x hx hy
  exact hrs (((mem_cell_iff hh).1 hx).2.symm.trans ((mem_cell_iff hh).1 hy).2)

theorem step_eq_on_cell {E : Type*} [Zero E] {h c x : ℝ} (hh : 0 < h)
    (A : ℕ → E) {r : ℕ} (hx : x ∈ cell h c r) : step h c A x = A r := by
  obtain ⟨hxc, hr⟩ := (mem_cell_iff hh).1 hx
  simp only [step, not_lt.mpr hxc, ite_false, hr]

theorem step_eq_zero_of_lt {E : Type*} [Zero E] {h c x : ℝ}
    (A : ℕ → E) (hx : x < c) : step h c A x = 0 := by
  simp only [step, hx, ite_true]

theorem leftEndpoint_bounds {h c x : ℝ} (hh : 0 < h) (hx : c ≤ x) :
    leftEndpoint h c x ≤ x ∧ x < leftEndpoint h c x + h := by
  have hmem := (mem_cell_iff hh).2 (And.intro hx rfl)
  change c + h * (⌊(x-c)/h⌋₊ : ℝ) ≤ x ∧
    x < c + h * (⌊(x-c)/h⌋₊ : ℝ) + h
  exact ⟨hmem.1, by nlinarith [hmem.2]⟩

theorem step_eq_tsum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [T2Space E] {h c : ℝ} (hh : 0 < h) (A : ℕ → E) :
    step h c A = fun x => ∑' r : ℕ, (cell h c r).indicator (fun _ => A r) x := by
  funext x
  by_cases hx : x < c
  · have hz : (fun r : ℕ => (cell h c r).indicator (fun _ => A r) x) =
        fun _ : ℕ => (0 : E) := by
      funext r
      apply indicator_of_notMem
      intro hr
      exact (not_le.mpr hx) ((mem_cell_iff hh).1 hr).1
    rw [hz, tsum_zero, step_eq_zero_of_lt A hx]
  · let n := ⌊(x-c)/h⌋₊
    have hn : x ∈ cell h c n := (mem_cell_iff hh).2 ⟨le_of_not_gt hx, rfl⟩
    rw [tsum_eq_single n]
    · rw [indicator_of_mem hn, step_eq_on_cell hh A hn]
    · intro r hr
      apply indicator_of_notMem
      intro hrx
      exact hr ((mem_cell_iff hh).1 hrx).2.symm

theorem volume_cell (h c : ℝ) (r : ℕ) : volume (cell h c r) = ENNReal.ofReal h := by
  rw [cell, Real.volume_Ico]
  congr 1
  ring

theorem measureReal_cell {h c : ℝ} (hh : 0 < h) (r : ℕ) :
    volume.real (cell h c r) = h := by
  change (volume (cell h c r)).toReal = h
  rw [volume_cell, ENNReal.toReal_ofReal hh.le]

theorem measurable_step (h c : ℝ) (A : ℕ → ℂ) : Measurable (step h c A) := by
  have hm : Measurable (fun x : ℝ => A ⌊(x-c)/h⌋₊) :=
    (measurable_of_countable A).comp ((measurable_id.sub_const c).div_const h).nat_floor
  exact Measurable.ite measurableSet_Iio measurable_const hm

theorem lintegral_enorm_step {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ) :
    (∫⁻ x : ℝ, ‖step h c A x‖ₑ) = ∑' r : ℕ, ENNReal.ofReal (h * ‖A r‖) := by
  have hn : (fun x => ‖step h c A x‖ₑ) = step h c (fun r => ‖A r‖ₑ) := by
    funext x
    by_cases hx : x < c
    · simp [step, hx]
    · simp [step, hx]
  rw [hn, step_eq_tsum hh]
  rw [lintegral_tsum (fun r =>
    (measurable_const.indicator (measurableSet_cell h c r)).aemeasurable)]
  apply tsum_congr
  intro r
  rw [lintegral_indicator_const (measurableSet_cell h c r), volume_cell,
    ENNReal.ofReal_mul hh.le, ofReal_norm]
  exact mul_comm _ _

theorem integrable_step {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ)
    (hA : Summable (fun r => ‖A r‖)) : Integrable (step h c A) := by
  refine ⟨(measurable_step h c A).aestronglyMeasurable, ?_⟩
  change (∫⁻ x : ℝ, ‖step h c A x‖ₑ) < ∞
  rw [lintegral_enorm_step hh]
  exact (hA.mul_left h).tsum_ofReal_lt_top

theorem summable_norm_of_integrable_step {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ)
    (hA : Integrable (step h c A)) : Summable (fun r => ‖A r‖) := by
  have hf : (∑' r : ℕ, ENNReal.ofReal (h * ‖A r‖)) ≠ ∞ := by
    rw [← lintegral_enorm_step hh]
    exact hA.hasFiniteIntegral.ne
  have hs : Summable (fun r => h * ‖A r‖) := by
    have hto (r : ℕ) := ENNReal.toReal_ofReal (mul_nonneg hh.le (norm_nonneg (A r)))
    simpa only [hto] using ENNReal.summable_toReal hf
  exact (summable_mul_left_iff hh.ne').1 hs

theorem integrable_step_iff {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ) :
    Integrable (step h c A) ↔ Summable (fun r => ‖A r‖) :=
  ⟨summable_norm_of_integrable_step hh A, integrable_step hh A⟩

theorem integrable_cell_indicator (h c : ℝ) (A : ℕ → ℂ) (r : ℕ) :
    Integrable ((cell h c r).indicator (fun _ => A r)) := by
  apply (integrable_indicator_iff (measurableSet_cell h c r)).2
  refine integrableOn_const ?_ (enorm_ne_top (x := A r))
  rw [volume_cell]
  exact ENNReal.ofReal_ne_top

theorem integral_cell_indicator {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ) (r : ℕ) :
    (∫ x : ℝ, (cell h c r).indicator (fun _ => A r) x) = h • A r := by
  rw [integral_indicator_const _ (measurableSet_cell h c r), measureReal_cell hh]

theorem integral_norm_cell_indicator {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ) (r : ℕ) :
    (∫ x : ℝ, ‖(cell h c r).indicator (fun _ => A r) x‖) = h * ‖A r‖ := by
  simp_rw [norm_indicator_eq_indicator_norm]
  rw [integral_indicator_const _ (measurableSet_cell h c r), measureReal_cell hh,
    smul_eq_mul]

theorem integral_step {h c : ℝ} (hh : 0 < h) (A : ℕ → ℂ)
    (hA : Summable (fun r => ‖A r‖)) :
    (∫ x : ℝ, step h c A x) = (h : ℂ) * ∑' r : ℕ, A r := by
  rw [step_eq_tsum hh]
  have hs : Summable (fun r : ℕ =>
      ∫ x : ℝ, ‖(cell h c r).indicator (fun _ => A r) x‖) := by
    simp_rw [integral_norm_cell_indicator hh]
    exact hA.mul_left h
  rw [← integral_tsum_of_summable_integral_norm (integrable_cell_indicator h c A) hs]
  simp_rw [integral_cell_indicator hh, Complex.real_smul]
  rw [tsum_mul_left]

end LineSize.Lattice
end

section
/-! Finite Euler-product estimates for cumulative integer partitions.
The Basel constant is expressed as the sum of the inverse squares. -/
namespace RectangleEuler

open Finset

noncomputable def basel : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

lemma basel_summable : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))

noncomputable def logEuler (B : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ range B, -Real.log (1 - Real.exp (-((a : ℝ) + 1) * t))

lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  simpa using (Real.exp_lt_exp.mpr hu)

lemma exp_sum (B : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u)) =
      (1 - Real.exp (-(B : ℝ) * u)) / (Real.exp u - 1) := by
  have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
  have hd : Real.exp u - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hu)
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih]
    have hx : -((B : ℝ) + 1) * u = -(B : ℝ) * u - u := by ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hx, Real.exp_sub]
    field_simp
    ring

lemma exp_sum_le (B : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u)) ≤ 1 / u := by
  rw [exp_sum B hu]
  calc
    (1 - Real.exp (-(B : ℝ) * u)) / (Real.exp u - 1)
        ≤ 1 / (Real.exp u - 1) := by
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(B : ℝ) * u)])
        (le_of_lt (exp_sub_one_pos hu))
    _ ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

lemma inv_exp_sub_one_lower {u : ℝ} (hu : 0 < u) :
    1 / u - 1 ≤ 1 / (Real.exp u - 1) := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have hd : 0 < Real.exp u - 1 := exp_sub_one_pos hu
  have hx := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at hx
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    apply (le_div_iff₀ he).1
    rw [one_div]
    linarith
  apply (le_div_iff₀ hd).2
  have heq : (1 / u - 1) * (Real.exp u - 1) =
      ((1 - u) * Real.exp u + u - 1) / u := by field_simp; ring
  rw [heq]
  apply (div_le_iff₀ hu).2
  linarith

lemma exp_sum_lower (B : ℕ) {u : ℝ} (hu : 0 < u) :
    1 / u - 1 - Real.exp (-(B : ℝ) * u) / u ≤
      ∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u) := by
  rw [exp_sum B hu]
  have hlo := inv_exp_sub_one_lower hu
  have hhi : 1 / (Real.exp u - 1) ≤ 1 / u :=
    one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])
  have hm := mul_le_mul_of_nonneg_left hhi (le_of_lt (Real.exp_pos (-(B : ℝ) * u)))
  simp only [mul_one_div] at hm
  rw [sub_div, one_div] at *
  linarith

lemma logEuler_hasSum (B : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => ∑ a ∈ range B,
      Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) (logEuler B t) := by
  apply hasSum_sum
  intro a ha
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_lt_one_iff.mpr
  nlinarith [show (0 : ℝ) ≤ a by positivity]

lemma logEuler_summand_eq (B m : ℕ) (t : ℝ) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) =
      (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * (t * ((m : ℝ) + 1)))) /
        ((m : ℝ) + 1) := by
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma logEuler_summand_le (B m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) ≤
      (1 / t) * (1 / ((m : ℝ) + 1) ^ 2) := by
  rw [logEuler_summand_eq]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  calc
    _ ≤ (1 / (t * ((m : ℝ) + 1))) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (exp_sum_le B (mul_pos ht hm)) hm.le
    _ = _ := by field_simp

/-- The finite Euler product has the sharp leading upper estimate. -/
theorem logEuler_le (B : ℕ) {t : ℝ} (ht : 0 < t) : logEuler B t ≤ basel / t := by
  have hsum := basel_summable.hasSum.mul_left (1 / t)
  have h := hasSum_le (logEuler_summand_le B · ht) (logEuler_hasSum B ht) hsum
  simpa only [basel, one_div, mul_comm, div_eq_mul_inv, one_mul, mul_one] using h

end RectangleEuler
end

noncomputable section
/-! The endpoint correction for the regular part of the finite Euler sum.
The error is uniform when the moving right endpoint stays in a fixed bounded
interval. The singular logarithm is handled separately by Stirling's formula. -/
namespace LineSize.EulerKernel

open Real Set Filter MeasureTheory Finset
open scoped Topology Interval

def regularSum (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range r, smoothLog (((j : ℝ) + 1) * t)

def regularIntegral (u : ℝ) : ℝ := ∫ x in 0..u, smoothLog x

theorem regularSum_split {r : ℕ} (hr : 0 < r) (t : ℝ) :
    regularSum r t =
      (∑ j ∈ range (r - 1), smoothLog (((j : ℝ) + 1) * t)) +
        smoothLog ((r : ℝ) * t) := by
  unfold regularSum
  conv_lhs => rw [← Nat.sub_one_add_one_eq_of_pos hr]
  rw [sum_range_succ]
  congr 1
  congr 1
  simp only [Nat.cast_sub hr, Nat.cast_one, sub_add_cancel]

theorem trapezoidal_regularSum {r : ℕ} (hr : 0 < r) (t : ℝ) :
    trapezoidal_integral smoothLog r 0 ((r : ℝ) * t) =
      t * (regularSum r t - smoothLog ((r : ℝ) * t) / 2) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have harg (j : ℕ) :
      ((j : ℝ) + 1) * ((r : ℝ) * t) / (r : ℝ) = ((j : ℝ) + 1) * t := by
    field_simp [hr0]
  have hstep : ((r : ℝ) * t) / (r : ℝ) = t := by
    field_simp [hr0]
  simp only [trapezoidal_integral, sub_zero, zero_add, smoothLog_zero, hstep, harg]
  rw [regularSum_split hr]
  ring

theorem smoothLog_second_derivative_bound (b : ℝ) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc 0 b, |iteratedDeriv 2 smoothLog x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedDeriv' 2 (smoothLog_contDiff 2)).continuousOn
  have hzero := hC 0 (show (0 : ℝ) ∈ Icc 0 b from ⟨le_rfl, hb⟩)
  refine ⟨C, (norm_nonneg _).trans hzero, ?_⟩
  intro x hx
  simpa only [Real.norm_eq_abs] using hC x hx

theorem regularSum_error_bound {r : ℕ} {t C : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Icc 0 ((r : ℝ) * t),
      |iteratedDeriv 2 smoothLog x| ≤ C) :
    |regularSum r t -
      (regularIntegral ((r : ℝ) * t) / t + smoothLog ((r : ℝ) * t) / 2)| ≤
      (r : ℝ) * t ^ 2 * C / 12 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hu : 0 < (r : ℝ) * t := mul_pos hrpos ht
  have hbound' : ∀ x,
      |iteratedDerivWithin 2 smoothLog (uIcc 0 ((r : ℝ) * t)) x| ≤ C := by
    rw [uIcc_of_le hu.le]
    intro x
    by_cases hx : x ∈ Icc 0 ((r : ℝ) * t)
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu)
        (smoothLog_contDiff 2).contDiffAt hx]
      exact hbound x hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
        (by rwa [closure_Icc]), abs_zero]
      exact hC
  have herr := trapezoidal_error_le_of_c2
    (f := smoothLog) (a := 0) (b := (r : ℝ) * t)
    (smoothLog_contDiff 2).contDiffOn hbound' hr
  rw [trapezoidal_error, trapezoidal_regularSum hr] at herr
  simp only [sub_zero, abs_of_pos hu] at herr
  have halgebra :
      t * (regularSum r t - smoothLog ((r : ℝ) * t) / 2) -
        regularIntegral ((r : ℝ) * t) =
      t * (regularSum r t -
        (regularIntegral ((r : ℝ) * t) / t + smoothLog ((r : ℝ) * t) / 2)) := by
    field_simp
    ring
  change |t * (regularSum r t - smoothLog ((r : ℝ) * t) / 2) -
      regularIntegral ((r : ℝ) * t)| ≤ ((r : ℝ) * t) ^ 3 * C / (12 * (r : ℝ) ^ 2) at herr
  rw [halgebra, abs_mul, abs_of_pos ht] at herr
  have hright : ((r : ℝ) * t) ^ 3 * C / (12 * (r : ℝ) ^ 2) =
      t * ((r : ℝ) * t ^ 2 * C / 12) := by
    field_simp
  rw [hright] at herr
  exact (mul_le_mul_iff_right₀ ht).mp herr

theorem regularSum_error_uniform {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < r → 0 < t → (r : ℝ) * t ≤ b →
      |regularSum r t -
        (regularIntegral ((r : ℝ) * t) / t + smoothLog ((r : ℝ) * t) / 2)| ≤ C * t := by
  obtain ⟨B, hB, hbound⟩ := smoothLog_second_derivative_bound b hb.le
  refine ⟨b * B / 12 + 1, by positivity, ?_⟩
  intro r t hr ht hu
  have h := regularSum_error_bound hr ht hB (fun x hx => hbound x ⟨hx.1, hx.2.trans hu⟩)
  calc
    _ ≤ (r : ℝ) * t ^ 2 * B / 12 := h
    _ = ((r : ℝ) * t) * B / 12 * t := by ring
    _ ≤ (b * B / 12) * t := by gcongr
    _ ≤ (b * B / 12 + 1) * t := by gcongr; linarith

end LineSize.EulerKernel
end

section
/-! The positive core of a strictly decreasing line-size sequence. Indices
start at zero, so the contribution of size `d i` is `d i - i`. -/
namespace LineSize
open Finset

def Decreasing (d : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i j, i < j → j < k → d j < d i

def IsCoreLength (d : ℕ → ℕ) (k r : ℕ) : Prop :=
  r ≤ k ∧ (∀ i < r, i < d i) ∧ (∀ i, r ≤ i → i < k → d i ≤ i)

theorem decreasing_drop (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k)
    (i a : ℕ) (hia : i+a < k) : d (i+a)+a ≤ d i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hprev := ih (by omega)
    have hstep := hd (i+a) (i+(a+1)) (by omega) hia
    omega

theorem exists_core_length (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k) :
    ∃ r, IsCoreLength d k r := by
  let hex : ∃ i, k ≤ i ∨ d i ≤ i := ⟨k,Or.inl le_rfl⟩
  let r := Nat.find hex
  have hr : r ≤ k := Nat.find_min' hex (Or.inl le_rfl)
  have hpositive : ∀ i < r, i < d i := by
    intro i hi
    have hnot := Nat.find_min hex hi
    omega
  refine ⟨r,hr,hpositive,?_⟩
  intro i hri hik
  have hbad : k ≤ r ∨ d r ≤ r := Nat.find_spec hex
  have hrk : r < k := by omega
  have hsmall : d r ≤ r := by omega
  by_cases hri' : r=i
  · simpa [hri'] using hsmall
  · have hdrop := hd r i (by omega) hik
    omega

theorem core_length_unique (d : ℕ → ℕ) (k r s : ℕ)
    (hr : IsCoreLength d k r) (hs : IsCoreLength d k s) : r=s := by
  rcases hr with ⟨hrk,hrpos,hrtail⟩
  rcases hs with ⟨hsk,hspos,hstail⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hrs | hsr
  · have := hspos r hrs
    have := hrtail r le_rfl (by omega)
    omega
  · have := hrpos s hsr
    have := hstail s le_rfl (by omega)
    omega

theorem tail_size_le_core_length (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r)
    (i : ℕ) (hri : r ≤ i) (hik : i < k) : d i ≤ r := by
  have hrr := hr.2.2 r le_rfl (by omega)
  by_cases heq : r=i
  · simpa [heq] using hrr
  · have hdrop := hd r i (by omega) hik
    omega

theorem core_size_lower (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r)
    (i : ℕ) (hi : i < r) : 2*r-1-i ≤ d i := by
  have hrk := hr.1
  have hlast := hr.2.1 (r-1) (by omega)
  have hindex : i+(r-1-i)=r-1 := by omega
  have hdrop := decreasing_drop d k hd i (r-1-i) (by omega)
  rw [hindex] at hdrop
  omega

theorem pointCost_eq_core (d : ℕ → ℕ) (k r : ℕ)
    (hr : IsCoreLength d k r) : pointCost d k=pointCost d r := by
  unfold pointCost
  symm
  apply sum_subset (range_mono hr.1)
  intro i hik hir
  apply Nat.sub_eq_zero_of_le
  exact hr.2.2 i (by simpa only [mem_range,not_lt] using hir) (mem_range.mp hik)

theorem pointCost_core_formula (d : ℕ → ℕ) (k r : ℕ)
    (hr : IsCoreLength d k r) :
    pointCost d k=(∑ i ∈ range r, d i)-r*(r-1)/2 := by
  rw [pointCost_eq_core d k r hr]
  unfold pointCost
  rw [sum_tsub_distrib (range r) (fun i hi => (hr.2.1 i (mem_range.mp hi)).le)]
  rw [sum_range_id]

end LineSize
end

section
/-! Actual real-plane lines satisfy the abstract incidence cost bound. -/
namespace LineSize
open Finset
abbrev Point := ℝ × ℝ

noncomputable def linePoints (P : Finset Point) (a b : Point) : Finset Point := by
  classical
  exact P.filter (fun x => x ∈ line[ℝ, a, b])

@[simp] theorem mem_linePoints (P : Finset Point) (a b x : Point) :
    x ∈ linePoints P a b ↔ x ∈ P ∧ x ∈ line[ℝ, a, b] := by
  classical
  simp [linePoints]

theorem linePoints_subset (P : Finset Point) (a b : Point) :
    linePoints P a b ⊆ P := by
  intro x hx
  exact (mem_linePoints P a b x).mp hx |>.1

theorem linePoints_inter_le_one (P : Finset Point) (a b c d : Point)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) :
    (linePoints P a b ∩ linePoints P c d).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxab,hxcd⟩ := mem_inter.mp hx
  obtain ⟨hyab,hycd⟩ := mem_inter.mp hy
  have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((mem_linePoints P a b x).mp hxab).2
    ((mem_linePoints P a b y).mp hyab).2 hxy
  have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((mem_linePoints P c d x).mp hxcd).2
    ((mem_linePoints P c d y).mp hycd).2 hxy
  exact hne (h₁.symm.trans h₂)

theorem line_size_cost_le (P : Finset Point) (a b : ℕ → Point) (n : ℕ)
    (hdistinct : ∀ i j, i < j → j < n →
      (linePoints P (a i) (b i)).card ≠ (linePoints P (a j) (b j)).card) :
    pointCost (fun i => (linePoints P (a i) (b i)).card) n ≤ P.card := by
  classical
  apply pointCost_le_card P (fun i => linePoints P (a i) (b i)) n
  · exact fun i _ => linePoints_subset P (a i) (b i)
  · intro i j hij hj
    apply linePoints_inter_le_one
    intro heq
    apply hdistinct i j hij hj
    unfold linePoints
    rw [heq]

def HasLineSize (P : Finset Point) (d : ℕ) : Prop :=
  ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ (linePoints P a b).card=d

theorem realizable_cost_le (P : Finset Point) (d : ℕ → ℕ) (n : ℕ)
    (hsize : ∀ i < n, HasLineSize P (d i))
    (hdistinct : ∀ i j, i < j → j < n → d i ≠ d j) :
    pointCost d n ≤ P.card := by
  classical
  have hw : ∀ i, ∃ a b : Point, i < n → (linePoints P a b).card=d i := by
    intro i
    by_cases hi : i < n
    · obtain ⟨a,_,b,_,_,hab⟩ := hsize i hi
      exact ⟨a,b,fun _ => hab⟩
    · exact ⟨(0,0),(0,0),fun h => (hi h).elim⟩
  choose a b hab using hw
  have hc := line_size_cost_le P a b n (by
    intro i j hij hj
    rw [hab i (by omega),hab j hj]
    exact hdistinct i j hij hj)
  convert hc using 1
  unfold pointCost
  apply sum_congr rfl
  intro i hi
  change d i-i=(linePoints P (a i) (b i)).card-i
  rw [hab i (mem_range.mp hi)]

end LineSize
end

noncomputable section
/-! The literal complex characteristic factor of a geometric variable.
The real majorant is an equality, and its denominator is nonzero for every
frequency. A separate perturbation form is used near frequency zero. -/
namespace LineSize.Geometric

open Complex Real Finset

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))
def denominator (q x : ℝ) : ℂ := 1 - (q : ℂ) * phase x
def scalarFactor (q x : ℝ) : ℂ := ((1 - q : ℝ) : ℂ) / denominator q x
def factor (q : ℝ) (j : ℕ) (theta : ℝ) : ℂ := scalarFactor q ((j : ℝ) * theta)
def perturbation (q x : ℝ) : ℂ := ((q / (1 - q) : ℝ) : ℂ) * (phase x - 1)

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]
@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal x

@[simp] theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  simp [phase, Complex.exp_re, Complex.mul_re, Complex.mul_im]

@[simp] theorem phase_im (x : ℝ) : (phase x).im = Real.sin x := by
  simp [phase, Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem phase_sub_one_norm (x : ℝ) : ‖phase x - 1‖ ≤ |x| := by
  simpa only [phase, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x))

theorem denominator_norm_lower {q : ℝ} (hq : 0 ≤ q) (x : ℝ) :
    1 - q ≤ ‖denominator q x‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((q : ℂ) * phase x)
  simpa only [denominator, norm_one, norm_mul, Complex.norm_of_nonneg hq,
    phase_norm, mul_one] using h

theorem denominator_ne_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    denominator q x ≠ 0 := by
  have h := (sub_pos.mpr hq1).trans_le (denominator_norm_lower hq x)
  exact norm_pos_iff.mp h

theorem scalarFactor_ne_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    scalarFactor q x ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (sub_pos.mpr hq1).ne'
  · exact denominator_ne_zero hq hq1 x

theorem scalarFactor_norm_le_one {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    ‖scalarFactor q x‖ ≤ 1 := by
  rw [scalarFactor, norm_div, Complex.norm_of_nonneg (sub_pos.mpr hq1).le]
  exact (div_le_one (norm_pos_iff.mpr (denominator_ne_zero hq hq1 x))).mpr
    (denominator_norm_lower hq x)

theorem denominator_normSq (q x : ℝ) :
    Complex.normSq (denominator q x) = (1 - q) ^ 2 + 4 * q * Real.sin (x / 2) ^ 2 := by
  have ht := congrArg (fun y : ℝ => q ^ 2 * y) (Real.sin_sq_add_cos_sq x)
  have hc : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul_eq_one_sub (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h
    linarith
  simp only [denominator, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, phase_re, phase_im,
    zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im, add_zero]
  calc
    _ = 1 - 2 * q * Real.cos x + q ^ 2 := by nlinarith [ht]
    _ = (1 - q) ^ 2 + 4 * q * Real.sin (x / 2) ^ 2 := by
      rw [show Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 by linarith [hc]]
      ring

def modulusBase (q x : ℝ) : ℝ := 1 + 4 * q / (1 - q) ^ 2 * Real.sin (x / 2) ^ 2

theorem modulusBase_pos {q : ℝ} (hq : 0 ≤ q) (x : ℝ) : 0 < modulusBase q x := by
  unfold modulusBase
  positivity

theorem scalarFactor_norm_sq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    ‖scalarFactor q x‖ ^ 2 = (modulusBase q x)⁻¹ := by
  have hq0 : 1 - q ≠ 0 := (sub_pos.mpr hq1).ne'
  have hd : Complex.normSq (denominator q x) ≠ 0 := by
    rw [← Complex.sq_norm]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (denominator_ne_zero hq hq1 x))
  have hb : modulusBase q x ≠ 0 := (modulusBase_pos hq x).ne'
  rw [scalarFactor, norm_div, div_pow,
    Complex.norm_of_nonneg (sub_pos.mpr hq1).le, Complex.sq_norm, denominator_normSq]
  rw [denominator_normSq] at hd
  unfold modulusBase at hb ⊢
  field_simp

theorem scalarFactor_norm_inv_sqrt {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    ‖scalarFactor q x‖ = (Real.sqrt (modulusBase q x))⁻¹ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [scalarFactor_norm_sq hq hq1, inv_pow, Real.sq_sqrt (modulusBase_pos hq x).le]

theorem scalarFactor_norm_majorant {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    ‖scalarFactor q x‖ = LineSize.Fourier.geometricMajorant q x := by
  rw [scalarFactor_norm_inv_sqrt hq hq1]
  unfold LineSize.Fourier.geometricMajorant
  change (Real.sqrt (modulusBase q x))⁻¹ = (modulusBase q x) ^ (-(1 / 2 : ℝ))
  rw [Real.rpow_neg (modulusBase_pos hq x).le, Real.sqrt_eq_rpow]

theorem factor_norm_majorant {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (j : ℕ) (theta : ℝ) :
    ‖factor q j theta‖ = LineSize.Fourier.geometricMajorant q ((j : ℝ) * theta) :=
  scalarFactor_norm_majorant hq hq1 _

theorem denominator_continuous (q : ℝ) : Continuous (denominator q) := by
  unfold denominator phase
  fun_prop

theorem scalarFactor_continuous {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    Continuous (scalarFactor q) :=
  continuous_const.div (denominator_continuous q) (denominator_ne_zero hq hq1)

theorem perturbation_norm {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (x : ℝ) :
    ‖perturbation q x‖ ≤ q / (1 - q) * |x| := by
  rw [perturbation, norm_mul, Complex.norm_of_nonneg (div_nonneg hq (sub_pos.mpr hq1).le)]
  exact mul_le_mul_of_nonneg_left (phase_sub_one_norm x) (by positivity)

theorem scalarFactor_eq_inv_one_sub {q : ℝ} (hq1 : q < 1) (x : ℝ) :
    scalarFactor q x = (1 - perturbation q x)⁻¹ := by
  have hq0 : ((1 - q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1).ne'
  have hden : denominator q x = ((1 - q : ℝ) : ℂ) * (1 - perturbation q x) := by
    unfold denominator perturbation
    push_cast
    have hq0' : (1 : ℂ) - (q : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1).ne'
    field_simp [hq0']
    ring
  rw [scalarFactor, hden]
  calc
    _ = ((1 - q : ℝ) : ℂ) *
        ((((1 - q : ℝ) : ℂ))⁻¹ * (1 - perturbation q x)⁻¹) := by
      rw [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = (1 - perturbation q x)⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]

end LineSize.Geometric
end

noncomputable section
/-!
# A fixed Fourier prefix at the saddle scale

For `N = floor(a/t)` and `0 < t ≤ a/64`, the prefix contains at least
32 factors.  Its damping after `theta = t sqrt(t) y` has a positive
coefficient depending only on `a`.  Every longer real product satisfies
the same integrable envelope.
-/


open scoped Topology

namespace LineSize.Fourier

def prefixLength (a t : ℝ) : ℕ := ⌊a/t⌋₊

def prefixScale (a : ℝ) : ℝ := min (a/2) ((a/2)^3)

def prefixDamping (a : ℝ) : ℝ := productConstant a * prefixScale a

theorem prefixScale_pos {a : ℝ} (ha : 0 < a) : 0 < prefixScale a := by
  unfold prefixScale
  apply lt_min
  · positivity
  · positivity

theorem prefixDamping_pos {a : ℝ} (ha : 0 < a) : 0 < prefixDamping a :=
  mul_pos (productConstant_pos a) (prefixScale_pos ha)

theorem prefixLength_lower {a t : ℝ} (ht : 0 < t) (hsmall : t ≤ a/64) :
    32 ≤ prefixLength a t := by
  have hr : (64 : ℝ) ≤ a/t := (le_div_iff₀ ht).2 (by linarith)
  have hf : a/t < (prefixLength a t : ℝ)+1 := Nat.lt_floor_add_one (a/t)
  have hN : (32 : ℝ) ≤ prefixLength a t := by linarith
  exact_mod_cast hN

theorem prefixLength_mul_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    (prefixLength a t : ℝ)*t ≤ a := by
  apply (le_div_iff₀ ht).1
  exact Nat.floor_le (div_nonneg ha ht.le)

theorem prefixLength_mul_ge_half {a t : ℝ} (ht : 0 < t) (hsmall : t ≤ a/64) :
    a/2 ≤ (prefixLength a t : ℝ)*t := by
  have hf : a/t < (prefixLength a t : ℝ)+1 := Nat.lt_floor_add_one (a/t)
  have hm := (div_lt_iff₀ ht).1 hf
  nlinarith

theorem prefixLength_le_piles {a t : ℝ} {r : ℕ} (ha : 0 ≤ a) (ht : 0 < t)
    (har : a ≤ (r : ℝ)*t) : prefixLength a t ≤ r := by
  have hf : (prefixLength a t : ℝ) ≤ a/t := Nat.floor_le (div_nonneg ha ht.le)
  have hr : a/t ≤ (r : ℝ) := (div_le_iff₀ ht).2 har
  exact_mod_cast hf.trans hr

theorem rescaled_angle_sq {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    (t * Real.sqrt t * y)^2 = t^3*y^2 := by
  calc
    (t * Real.sqrt t * y)^2 = t^2 * (Real.sqrt t)^2 * y^2 := by ring
    _ = t^2 * t * y^2 := by rw [Real.sq_sqrt ht]
    _ = t^3*y^2 := by ring

theorem prefix_scaled_min {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hsmall : t ≤ a/64) (y : ℝ) :
    prefixScale a * min t⁻¹ (y^2) ≤
      min (prefixLength a t : ℝ)
        ((prefixLength a t : ℝ)^3 * (t * Real.sqrt t * y)^2) := by
  let N := prefixLength a t
  have hm : a/2 ≤ (N : ℝ)*t := prefixLength_mul_ge_half ht hsmall
  have hfirst : prefixScale a * t⁻¹ ≤ (N : ℝ) := by
    calc
      prefixScale a * t⁻¹ ≤ (a/2)*t⁻¹ :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr ht.le)
      _ ≤ (N : ℝ) := by
        change (a/2)/t ≤ (N : ℝ)
        exact (div_le_iff₀ ht).2 hm
  have hpow : (a/2)^3 ≤ ((N : ℝ)*t)^3 :=
    pow_le_pow_left₀ (by positivity) hm 3
  have hsecond : prefixScale a * y^2 ≤ (N : ℝ)^3 * (t * Real.sqrt t * y)^2 := by
    calc
      prefixScale a * y^2 ≤ (a/2)^3*y^2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg y)
      _ ≤ ((N : ℝ)*t)^3*y^2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg y)
      _ = (N : ℝ)^3 * (t * Real.sqrt t * y)^2 := by
        rw [rescaled_angle_sq ht.le]
        ring
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (prefixScale_pos ha).le).trans hfirst
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (prefixScale_pos ha).le).trans hsecond

theorem geometric_product_antitone {m n : ℕ} (hmn : m ≤ n) (t theta : ℝ) :
    (∏ j ∈ Finset.range n,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta)) ≤
    (∏ j ∈ Finset.range m,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*theta)) := by
  apply Finset.prod_le_prod_of_subset_of_le_one (Finset.range_mono hmn)
  · intro j _hj
    exact (geometricMajorant_pos (Real.exp_pos _).le).le
  · intro j _hj _hm
    exact geometricMajorant_le_one (Real.exp_pos _).le

theorem prefix_geometric_scaled_bound {a t y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hsmall : t ≤ a/64) (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) :
    (∏ j ∈ Finset.range (prefixLength a t),
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*(t * Real.sqrt t * y))) ≤
      Real.exp (-prefixDamping a * min t⁻¹ (y^2)) := by
  have hb := geometric_product_bound (prefixLength_lower ht hsmall) ht
    (prefixLength_mul_le ha.le ht) hsupport
  apply hb.trans
  apply Real.exp_le_exp.mpr
  have hm := mul_le_mul_of_nonneg_left (prefix_scaled_min ha ht hsmall y)
    (productConstant_pos a).le
  unfold prefixDamping
  nlinarith

theorem prefix_geometric_scaled_envelope {a t y : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hsmall : t ≤ a/64) (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) :
    (∏ j ∈ Finset.range (prefixLength a t),
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*(t * Real.sqrt t * y))) ≤
      polynomialEnvelope (prefixDamping a) y :=
  (prefix_geometric_scaled_bound ha ht hsmall hsupport).trans
    (rescaled_fourier_bound (prefixDamping_pos ha) ht hsupport)

theorem geometric_product_scaled_envelope {a t y : ℝ} {r : ℕ}
    (ha : 0 < a) (ht : 0 < t) (hsmall : t ≤ a/64) (har : a ≤ (r : ℝ)*t)
    (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) :
    (∏ j ∈ Finset.range r,
      geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*(t * Real.sqrt t * y))) ≤
      polynomialEnvelope (prefixDamping a) y :=
  (geometric_product_antitone (prefixLength_le_piles ha.le ht har) t
    (t * Real.sqrt t * y)).trans (prefix_geometric_scaled_envelope ha ht hsmall hsupport)

theorem exists_scaled_product_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t y : ℝ), 0 < t → t ≤ a/64 → a ≤ (r : ℝ)*t →
      |t * Real.sqrt t * y| ≤ Real.pi →
      (∏ j ∈ Finset.range r,
        geometricMajorant (Real.exp (-t*((j:ℝ)+1))) (((j:ℝ)+1)*(t * Real.sqrt t * y))) ≤
        C/(1+y^2) := by
  refine ⟨dominationConstant (prefixDamping a),
    dominationConstant_pos (prefixDamping_pos ha), ?_⟩
  intro r t y ht hsmall har hsupport
  exact geometric_product_scaled_envelope ha ht hsmall har hsupport

end LineSize.Fourier
end

noncomputable section
/-! A finite family of base weights times unrestricted gap vectors has the
coefficient count given by its geometric-series generating function. -/
namespace LineSize.Generating

open Finset PowerSeries

variable {α : Type*} [Fintype α]

def codeWeight (r : ℕ) (base : α → ℕ) (c : α × (Fin r → ℕ)) : ℕ :=
  base c.1+gapWeight r c.2

def exactCodes (r : ℕ) (base : α → ℕ) (n : ℕ) : Finset (α × (Fin r → ℕ)) :=
  (univ ×ˢ gapBox r n).filter (fun c => codeWeight r base c=n)

@[simp] theorem mem_exactCodes (r : ℕ) (base : α → ℕ) (n : ℕ)
    (c : α × (Fin r → ℕ)) : c ∈ exactCodes r base n ↔ codeWeight r base c=n := by
  rw [exactCodes,mem_filter]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    simp only [mem_product,mem_univ,true_and,mem_gapBox]
    intro j
    have hbound := coordinate_le_gapWeight r c.2 j
    unfold codeWeight at h
    omega

def codeSeries (r : ℕ) (base : α → ℕ) : PowerSeries ℚ :=
  ∑ a : α, (PowerSeries.X : PowerSeries ℚ)^(base a)*gapSeries r

theorem coeff_shifted_gapSeries (r n a : ℕ) :
    coeff n ((PowerSeries.X : PowerSeries ℚ)^a*gapSeries r)=
      ∑ z ∈ gapBox r n, if n=a+gapWeight r z then (1 : ℚ) else 0 := by
  have hagree := agreeTo_mul n ((PowerSeries.X : PowerSeries ℚ)^a)
    (∏ j : Fin r, geometricPartial (j.val+1) n)
    ((PowerSeries.X : PowerSeries ℚ)^a) (gapSeries r)
    (agreeTo_refl n _) (partial_product_agree r n)
  rw [← hagree n le_rfl,partial_product,mul_sum,map_sum]
  apply sum_congr rfl
  intro z _hz
  rw [← pow_add,PowerSeries.coeff_X_pow]

/-- Every coefficient counts exactly the codes with that total weight.
Coordinate truncation at `n` imposes no extra condition at weight `n`. -/
theorem coeff_codeSeries (r n : ℕ) (base : α → ℕ) :
    coeff n (codeSeries r base)=((exactCodes r base n).card : ℚ) := by
  rw [codeSeries,map_sum]
  simp only [coeff_shifted_gapSeries]
  rw [exactCodes,natCast_card_filter,sum_product]
  apply sum_congr rfl
  intro a _ha
  apply sum_congr rfl
  intro z _hz
  simp only [codeWeight,eq_comm]

end LineSize.Generating
end

noncomputable section
/-! Evaluation of the relevant rational formal power series by absolutely
convergent coefficient sums in a complete normed field. -/
namespace LineSize.Generating

open Finset PowerSeries

variable {K : Type*} [NormedField K] [CharZero K]

def seriesTerm (f : PowerSeries ℚ) (q : K) (n : ℕ) : K :=
  Rat.castHom K (coeff n f)*q^n

structure HasSeriesValue (f : PowerSeries ℚ) (q value : K) : Prop where
  summable_norm : Summable (fun n => ‖seriesTerm f q n‖)
  hasSum : HasSum (seriesTerm f q) value

theorem seriesTerm_add (f g : PowerSeries ℚ) (q : K) (n : ℕ) :
    seriesTerm (f+g) q n=seriesTerm f q n+seriesTerm g q n := by
  simp only [seriesTerm,map_add,add_mul]

theorem seriesTerm_mul (f g : PowerSeries ℚ) (q : K) (n : ℕ) :
    seriesTerm (f*g) q n=
      ∑ p ∈ antidiagonal n, seriesTerm f q p.1*seriesTerm g q p.2 := by
  simp only [seriesTerm]
  rw [PowerSeries.coeff_mul,map_sum,sum_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hp
  have hsum := mem_antidiagonal.mp hp
  rw [map_mul,← hsum,pow_add]
  ring

theorem HasSeriesValue.add {f g : PowerSeries ℚ} {q a b : K}
    (hf : HasSeriesValue f q a) (hg : HasSeriesValue g q b) :
    HasSeriesValue (f+g) q (a+b) := by
  constructor
  · apply (hf.summable_norm.add hg.summable_norm).of_nonneg_of_le
    · intro n
      exact norm_nonneg _
    · intro n
      rw [seriesTerm_add]
      exact norm_add_le _ _
  · exact (hf.hasSum.add hg.hasSum).congr_fun (fun n => seriesTerm_add f g q n)

theorem HasSeriesValue.mul [CompleteSpace K] {f g : PowerSeries ℚ} {q a b : K}
    (hf : HasSeriesValue f q a) (hg : HasSeriesValue g q b) :
    HasSeriesValue (f*g) q (a*b) := by
  have habs := summable_norm_sum_mul_antidiagonal_of_summable_norm
    hf.summable_norm hg.summable_norm
  have hvalue := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    hf.summable_norm hg.summable_norm
  rw [hf.hasSum.tsum_eq,hg.hasSum.tsum_eq] at hvalue
  constructor
  · exact habs.congr (fun n => congrArg norm (seriesTerm_mul f g q n).symm)
  · have h := habs.of_norm.hasSum.congr_fun (fun n => seriesTerm_mul f g q n)
    rw [← hvalue] at h
    exact h

theorem seriesTerm_X_pow (q : K) (k n : ℕ) :
    seriesTerm ((PowerSeries.X : PowerSeries ℚ)^k) q n=
      if n=k then q^k else 0 := by
  by_cases hn : n=k
  · subst n
    simp [seriesTerm,PowerSeries.coeff_X_pow]
  · simp [seriesTerm,PowerSeries.coeff_X_pow,hn]

theorem hasSeriesValue_X_pow (q : K) (k : ℕ) :
    HasSeriesValue ((PowerSeries.X : PowerSeries ℚ)^k) q (q^k) := by
  have hoff : ∀ n ∉ ({k} : Finset ℕ),
      seriesTerm ((PowerSeries.X : PowerSeries ℚ)^k) q n=0 := by
    intro n hn
    rw [seriesTerm_X_pow,if_neg (by simpa only [mem_singleton] using hn)]
  constructor
  · apply summable_of_ne_finset_zero (s := ({k} : Finset ℕ))
    intro n hn
    rw [hoff n hn,norm_zero]
  · have h : HasSum (seriesTerm ((PowerSeries.X : PowerSeries ℚ)^k) q)
        (∑ n ∈ ({k} : Finset ℕ), seriesTerm ((PowerSeries.X : PowerSeries ℚ)^k) q n) :=
      hasSum_sum_of_ne_finset_zero hoff
    have hk : seriesTerm ((PowerSeries.X : PowerSeries ℚ)^k) q k=q^k := by
      rw [seriesTerm_X_pow,if_pos rfl]
    rw [sum_singleton,hk] at h
    exact h

theorem hasSeriesValue_one (q : K) :
    HasSeriesValue (1 : PowerSeries ℚ) q (1 : K) := by
  simpa only [pow_zero] using hasSeriesValue_X_pow q 0

theorem seriesTerm_nsmul (k : ℕ) (f : PowerSeries ℚ) (q : K) (n : ℕ) :
    seriesTerm (k • f) q n=(k : K)*seriesTerm f q n := by
  unfold seriesTerm
  rw [map_nsmul,map_nsmul]
  simp only [nsmul_eq_mul]
  ring

theorem HasSeriesValue.nsmul {f : PowerSeries ℚ} {q a : K}
    (hf : HasSeriesValue f q a) (k : ℕ) :
    HasSeriesValue (k • f) q ((k : K)*a) := by
  constructor
  · convert hf.summable_norm.mul_left ‖(k : K)‖ using 1 <;> try rfl
    funext n
    rw [seriesTerm_nsmul,norm_mul]
  · exact (hf.hasSum.mul_left (k : K)).congr_fun
      (fun n => seriesTerm_nsmul k f q n)

theorem seriesTerm_geometric_mul (w : ℕ) (q : K) (k : ℕ) :
    seriesTerm (geometric w) q (w*k)=(q^w)^k := by
  rw [seriesTerm,coeff_geometric,if_pos (dvd_mul_right w k),map_one,one_mul,pow_mul]

theorem seriesTerm_geometric_of_not_mem (w : ℕ) (q : K) (n : ℕ)
    (hn : n ∉ Set.range (fun k => w*k)) : seriesTerm (geometric w) q n=0 := by
  have hdiv : ¬w ∣ n := by
    rintro ⟨k,hk⟩
    exact hn ⟨k,hk.symm⟩
  rw [seriesTerm,coeff_geometric,if_neg hdiv,map_zero,zero_mul]

theorem hasSeriesValue_geometric [CompleteSpace K]
    (w : ℕ) (hw : 0 < w) (q : K) (hq : ‖q‖ < 1) :
    HasSeriesValue (geometric w) q (1-q^w)⁻¹ := by
  have hpow : ‖q^w‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hinj : Function.Injective (fun k : ℕ => w*k) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hw h
  have hoff : ∀ n ∉ Set.range (fun k : ℕ => w*k),
      ‖seriesTerm (geometric w) q n‖=0 := by
    intro n hn
    rw [seriesTerm_geometric_of_not_mem w q n hn,norm_zero]
  constructor
  · apply (hinj.summable_iff hoff).mp
    simpa only [Function.comp_def,seriesTerm_geometric_mul,norm_pow] using
      summable_geometric_of_lt_one (norm_nonneg (q^w)) hpow
  · apply (hinj.hasSum_iff (seriesTerm_geometric_of_not_mem w q)).mp
    simpa only [Function.comp_def,seriesTerm_geometric_mul] using
      hasSum_geometric_of_norm_lt_one hpow

theorem hasSeriesValue_prod [CompleteSpace K] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (v : ι → K) (q : K)
    (h : ∀ i ∈ s, HasSeriesValue (f i) q (v i)) :
    HasSeriesValue (∏ i ∈ s, f i) q (∏ i ∈ s, v i) := by
  revert h
  induction s using Finset.induction_on with
  | empty =>
    intro _h
    simpa only [prod_empty,pow_zero] using hasSeriesValue_X_pow q 0
  | @insert i s hi ih =>
    intro h
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem hasSeriesValue_gapSeries [CompleteSpace K] (r : ℕ) (q : K) (hq : ‖q‖ < 1) :
    HasSeriesValue (gapSeries r) q (∏ j : Fin r, (1-q^(j.val+1))⁻¹) := by
  apply hasSeriesValue_prod
  intro j _hj
  exact hasSeriesValue_geometric (j.val+1) (by omega) q hq

end LineSize.Generating
end

noncomputable section
/-!
# A Gaussian bound independent of the shifted lattice

If the lattice coefficients are bounded by `C (1+|y|) exp(-y²)` at their
left endpoints, the associated step functions have a common integrable
majorant for all origins and all cell widths in `(0,1]`.
-/


open Set MeasureTheory
open scoped Topology

namespace LineSize.Lattice

def gaussianEnvelope (C x : ℝ) : ℝ :=
  3 * C * Real.exp 1 * Real.exp (-x^2/4)

theorem abs_le_exp_quarter_sq (x : ℝ) : |x| ≤ Real.exp (x^2/4) := by
  calc
    |x| ≤ x^2/4 + 1 := by nlinarith [sq_nonneg (|x|-2), sq_abs x]
    _ ≤ Real.exp (x^2/4) := Real.add_one_le_exp _

theorem gaussian_shift_bound {x y : ℝ} (hxy : |x-y| ≤ 1) :
    (1+|y|) * Real.exp (-y^2) ≤
      3 * Real.exp 1 * Real.exp (-x^2/4) := by
  have hdiff : (x-y)^2 ≤ 1 := by
    have hs := pow_le_pow_left₀ (abs_nonneg (x-y)) hxy 2
    simpa only [sq_abs, one_pow] using hs
  have hsq : x^2/2-1 ≤ y^2 := by
    nlinarith [sq_nonneg (y-(x-y))]
  have hyabs : |y| ≤ |x|+1 := by
    calc
      |y| = |x-(x-y)| := by congr 1; ring
      _ ≤ |x|+|x-y| := abs_sub _ _
      _ ≤ |x|+1 := add_le_add (le_refl |x|) hxy
  have hexp : 1 ≤ Real.exp (x^2/4) := by
    have hs : 0 ≤ x^2/4 := by positivity
    linarith [Real.add_one_le_exp (x^2/4)]
  have hlinear : 1+|y| ≤ 3 * Real.exp (x^2/4) := by
    linarith [abs_le_exp_quarter_sq x]
  have hexpY : Real.exp (-y^2) ≤ Real.exp (1-x^2/2) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    (1+|y|) * Real.exp (-y^2) ≤
        (3 * Real.exp (x^2/4)) * Real.exp (1-x^2/2) :=
      mul_le_mul hlinear hexpY (Real.exp_pos _).le (by positivity)
    _ = 3 * Real.exp (x^2/4 + (1-x^2/2)) := by
      rw [Real.exp_add]
      ring
    _ = 3 * Real.exp 1 * Real.exp (-x^2/4) := by
      have he : x^2/4 + (1-x^2/2) = 1 + (-x^2/4) := by ring
      rw [he, Real.exp_add]
      ring

theorem gaussianEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    0 ≤ gaussianEnvelope C x := by
  unfold gaussianEnvelope
  positivity

theorem integrable_gaussianEnvelope (C : ℝ) : Integrable (gaussianEnvelope C) := by
  have hi := (integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)).const_mul
    (3 * C * Real.exp 1)
  convert hi using 1
  funext x
  unfold gaussianEnvelope
  congr 2
  ring

theorem step_norm_le_gaussianEnvelope {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2)) (x : ℝ) :
    ‖step h c A x‖ ≤ gaussianEnvelope C x := by
  by_cases hx : x < c
  · rw [step_eq_zero_of_lt A hx, norm_zero]
    exact gaussianEnvelope_nonneg hC x
  · let n := ⌊(x-c)/h⌋₊
    let y := leftEndpoint h c x
    have hb := leftEndpoint_bounds hh (le_of_not_gt hx)
    have hxy : |x-y| ≤ 1 := by
      rw [abs_of_nonneg (by dsimp [y]; linarith [hb.1])]
      dsimp [y]
      linarith [hb.2]
    calc
      ‖step h c A x‖ = ‖A n‖ := by simp only [step, hx, ite_false, n]
      _ ≤ C * (1+|y|) * Real.exp (-y^2) := hA n
      _ = C * ((1+|y|) * Real.exp (-y^2)) := by ring
      _ ≤ C * (3 * Real.exp 1 * Real.exp (-x^2/4)) :=
        mul_le_mul_of_nonneg_left (gaussian_shift_bound hxy) hC
      _ = gaussianEnvelope C x := by unfold gaussianEnvelope; ring

theorem integrable_step_of_gaussian_bound {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2)) :
    Integrable (step h c A) := by
  apply (integrable_gaussianEnvelope C).mono' (measurable_step h c A).aestronglyMeasurable
  exact ae_of_all _ (step_norm_le_gaussianEnvelope hh hh1 hC A hA)

theorem summable_norm_of_gaussian_bound {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2)) :
    Summable (fun r : ℕ => ‖A r‖) :=
  summable_norm_of_integrable_step hh A
    (integrable_step_of_gaussian_bound hh hh1 hC A hA)

theorem integral_step_of_gaussian_bound {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2)) :
    (∫ x : ℝ, step h c A x) = (h : ℂ) * ∑' r : ℕ, A r :=
  integral_step hh A (summable_norm_of_gaussian_bound hh hh1 hC A hA)

end LineSize.Lattice
end

section
namespace RectangleEuler

/-- Identification of the convergent analytic constant with its exact value. -/
theorem basel_eq_pi_sq_div_six : basel = Real.pi ^ 2 / 6 := by
  have hs : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (g := Real.pi ^ 2 / 6)).2
    simpa only [Nat.cast_add, Nat.cast_one] using h (by simpa using hasSum_zeta_two)
  exact hs.tsum_eq

end RectangleEuler
end

section
/-! Exact gap coordinates for the positive core. These are finite
bijections and weight identities; no analytic generating-function
assumption is used. -/
namespace LineSize.CoreGaps

open Finset

def IsPositiveCore (r : ℕ) (y : ℕ → ℕ) : Prop :=
  (∀ i < r, 0 < y i) ∧ (∀ i, i+1 < r → y (i+1)+2 ≤ y i)

theorem positive_core_of_sequence (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) :
    IsPositiveCore r (fun i => d i-i) := by
  constructor
  · intro i hi
    change 0 < d i-i
    have hpos := hr.2.1 i hi
    omega
  · intro i hi
    change d (i+1)-(i+1)+2 ≤ d i-i
    have hnext := hr.2.1 (i+1) hi
    have hprev := hr.2.1 i (by omega)
    have hdrop := hd i (i+1) (by omega) (by have := hr.1; omega)
    omega

def fromGaps (r : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < r then 2*(r-i)-1+∑ j ∈ Ico i r, z j else 0

def gaps (r : ℕ) (y : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i+1 < r then y i-y (i+1)-2 else if i < r then y i-1 else 0

@[simp] theorem fromGaps_of_lt (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    fromGaps r z i=2*(r-i)-1+∑ j ∈ Ico i r, z j := if_pos hi

@[simp] theorem fromGaps_of_ge (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : r ≤ i) :
    fromGaps r z i=0 := if_neg (by omega)

@[simp] theorem gaps_of_ge (r : ℕ) (y : ℕ → ℕ) (i : ℕ) (hi : r ≤ i) :
    gaps r y i=0 := by
  simp only [gaps,if_neg (show ¬i+1 < r by omega),if_neg (show ¬i < r by omega)]

@[simp] theorem fromGaps_last (r : ℕ) (z : ℕ → ℕ) :
    fromGaps (r+1) z r=1+z r := by
  simp [fromGaps,Nat.Ico_succ_singleton]

@[simp] theorem gaps_last (r : ℕ) (y : ℕ → ℕ) :
    gaps (r+1) y r=y r-1 := by
  simp [gaps]

theorem fromGaps_step (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i+1 < r) :
    fromGaps r z i=fromGaps r z (i+1)+2+z i := by
  rw [fromGaps_of_lt r z i (by omega),fromGaps_of_lt r z (i+1) hi,
    sum_eq_sum_Ico_succ_bot (show i < r by omega) z]
  omega

theorem fromGaps_positive (r : ℕ) (z : ℕ → ℕ) : IsPositiveCore r (fromGaps r z) := by
  constructor
  · intro i hi
    rw [fromGaps_of_lt r z i hi]
    omega
  · intro i hi
    rw [fromGaps_step r z i hi]
    omega

theorem gaps_fromGaps (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    gaps r (fromGaps r z) i=z i := by
  by_cases hn : i+1 < r
  · rw [gaps,if_pos hn,fromGaps_step r z i hn]
    omega
  · have hr : r=i+1 := by omega
    subst r
    rw [gaps_last,fromGaps_last]
    omega

theorem fromGaps_gaps (r : ℕ) (y : ℕ → ℕ) (hy : IsPositiveCore r y)
    (i : ℕ) (hi : i < r) : fromGaps r (gaps r y) i=y i := by
  have aux (n : ℕ) : ∀ i, i+n+1=r → fromGaps r (gaps r y) i=y i := by
    induction n with
    | zero =>
      intro i heq
      have hr : r=i+1 := by omega
      subst r
      rw [fromGaps_last,gaps_last]
      have hpos := hy.1 i (by omega)
      omega
    | succ n ih =>
      intro i heq
      have hn : i+1 < r := by omega
      rw [fromGaps_step r (gaps r y) i hn,ih (i+1) (by omega)]
      simp only [gaps,if_pos hn]
      have hstep := hy.2 i hn
      omega
  exact aux (r-i-1) i (by omega)

theorem fromGaps_extend (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    fromGaps (r+1) z i=fromGaps r z i+(2+z r) := by
  rw [fromGaps_of_lt (r+1) z i (by omega),fromGaps_of_lt r z i hi,
    sum_Ico_succ_top hi.le z]
  omega

/-- The staircase has weight `r²`; the `j`th gap has multiplicity `j+1`. -/
theorem sum_fromGaps (r : ℕ) (z : ℕ → ℕ) :
    (∑ i ∈ range r, fromGaps r z i)=r^2+∑ j ∈ range r, (j+1)*z j := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc
      (∑ i ∈ range (r+1), fromGaps (r+1) z i) =
          (∑ i ∈ range r, (fromGaps r z i+(2+z r)))+(1+z r) := by
        rw [sum_range_succ,fromGaps_last]
        congr 1
        apply sum_congr rfl
        intro i hi
        exact fromGaps_extend r z i (mem_range.mp hi)
      _ = (r+1)^2+∑ j ∈ range (r+1), (j+1)*z j := by
        rw [sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul,sum_range_succ]
        simp only [Nat.cast_id]
        ring

theorem sum_core (r : ℕ) (y : ℕ → ℕ) (hy : IsPositiveCore r y) :
    (∑ i ∈ range r, y i)=r^2+∑ j ∈ range r, (j+1)*gaps r y j := by
  rw [← sum_fromGaps]
  apply sum_congr rfl
  intro i hi
  exact (fromGaps_gaps r y hy i (mem_range.mp hi)).symm

theorem pointCost_eq_gapWeight (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) :
    pointCost d k=r^2+∑ j ∈ range r, (j+1)*gaps r (fun i => d i-i) j := by
  rw [pointCost_eq_core d k r hr]
  exact sum_core r (fun i => d i-i) (positive_core_of_sequence d k r hd hr)

theorem last_gap_positive_iff (r : ℕ) (y : ℕ → ℕ) (hr : 0 < r) :
    1 ≤ gaps r y (r-1) ↔ 2 ≤ y (r-1) := by
  simp only [gaps,if_neg (show ¬r-1+1 < r by omega),
    if_pos (show r-1 < r by omega)]
  omega

theorem last_gap_zero_iff (r : ℕ) (y : ℕ → ℕ) (hr : 0 < r)
    (hy : IsPositiveCore r y) : gaps r y (r-1)=0 ↔ y (r-1)=1 := by
  have hpos := hy.1 (r-1) (by omega)
  simp only [gaps,if_neg (show ¬r-1+1 < r by omega),
    if_pos (show r-1 < r by omega)]
  omega

/-- Extend a finite vector by zero, so inverse claims include no hidden
coordinates outside the core. -/
def extend (r : ℕ) (f : Fin r → ℕ) (i : ℕ) : ℕ :=
  if hi : i < r then f ⟨i,hi⟩ else 0

def restrict (r : ℕ) (f : ℕ → ℕ) : Fin r → ℕ := fun i => f i

@[simp] theorem extend_lt (r : ℕ) (f : Fin r → ℕ) (i : ℕ) (hi : i < r) :
    extend r f i=f ⟨i,hi⟩ := dif_pos hi

@[simp] theorem extend_ge (r : ℕ) (f : Fin r → ℕ) (i : ℕ) (hi : r ≤ i) :
    extend r f i=0 := dif_neg (by omega)

theorem extend_restrict (r : ℕ) (f : ℕ → ℕ) (hf : ∀ i, r ≤ i → f i=0) :
    extend r (restrict r f)=f := by
  funext i
  by_cases hi : i < r
  · simp [extend,restrict,hi]
  · rw [extend_ge r _ i (by omega),hf i (by omega)]

@[simp] theorem restrict_extend (r : ℕ) (f : Fin r → ℕ) :
    restrict r (extend r f)=f := by
  funext i
  exact extend_lt r f i i.isLt

def CoreVector (r : ℕ) := {y : Fin r → ℕ // IsPositiveCore r (extend r y)}

/-- Positive cores with gaps at least two are exactly nonnegative finite
gap vectors, including the unique empty vector when `r=0`. -/
def coreEquiv (r : ℕ) : CoreVector r ≃ (Fin r → ℕ) where
  toFun y := restrict r (gaps r (extend r y.1))
  invFun z := ⟨restrict r (fromGaps r (extend r z)),by
    rw [extend_restrict r _ (fun i hi => fromGaps_of_ge r _ i hi)]
    exact fromGaps_positive r _⟩
  left_inv y := by
    apply Subtype.ext
    change restrict r (fromGaps r (extend r (restrict r (gaps r (extend r y.1)))))=y.1
    rw [extend_restrict r _ (fun i hi => gaps_of_ge r _ i hi)]
    funext i
    change fromGaps r (gaps r (extend r y.1)) i=y.1 i
    rw [fromGaps_gaps r _ y.2 i i.isLt]
    exact extend_lt r y.1 i i.isLt
  right_inv z := by
    change restrict r (gaps r (extend r (restrict r (fromGaps r (extend r z)))))=z
    rw [extend_restrict r _ (fun i hi => fromGaps_of_ge r _ i hi)]
    funext i
    change gaps r (fromGaps r (extend r z)) i=z i
    rw [gaps_fromGaps r _ i i.isLt]
    exact extend_lt r z i i.isLt

theorem coreEquiv_weight (r : ℕ) (y : CoreVector r) :
    (∑ i : Fin r, y.1 i)=r^2+∑ j : Fin r, (j.val+1)*(coreEquiv r y) j := by
  calc
    (∑ i : Fin r, y.1 i) = ∑ i : Fin r, extend r y.1 i := by
      apply sum_congr rfl
      intro i _
      exact (extend_lt r y.1 i i.isLt).symm
    _ = ∑ i ∈ range r, extend r y.1 i := Fin.sum_univ_eq_sum_range _ _
    _ = r^2+∑ j ∈ range r, (j+1)*gaps r (extend r y.1) j :=
      sum_core r _ y.2
    _ = r^2+∑ j : Fin r, (j.val+1)*(coreEquiv r y) j := by
      rw [← Fin.sum_univ_eq_sum_range]
      rfl

def bumpLast (r b : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i+1=r then z i+b else z i

def lowerLast (r b : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i+1=r then z i-b else z i

@[simp] theorem lower_bump (r b : ℕ) (z : ℕ → ℕ) :
    lowerLast r b (bumpLast r b z)=z := by
  funext i
  by_cases hi : i+1=r <;> simp [lowerLast,bumpLast,hi]

theorem bump_lower (r b : ℕ) (z : ℕ → ℕ) (hz : b ≤ z (r-1)) :
    bumpLast r b (lowerLast r b z)=z := by
  funext i
  by_cases hi : i+1=r
  · have hir : i=r-1 := by omega
    simp only [bumpLast,lowerLast,if_pos hi]
    exact Nat.sub_add_cancel (by simpa only [hir] using hz)
  · simp [bumpLast,lowerLast,hi]

theorem weighted_bump (r b : ℕ) (z : ℕ → ℕ) :
    (∑ j ∈ range r, (j+1)*bumpLast r b z j)=
      (∑ j ∈ range r, (j+1)*z j)+r*b := by
  cases r with
  | zero => simp
  | succ r =>
    rw [sum_range_succ,sum_range_succ]
    have hprefix : (∑ j ∈ range r, (j+1)*bumpLast (r+1) b z j)=
        ∑ j ∈ range r, (j+1)*z j := by
      apply sum_congr rfl
      intro j hj
      have hne : ¬j+1=r+1 := by have := mem_range.mp hj; omega
      simp only [bumpLast,if_neg hne]
    rw [hprefix]
    rw [bumpLast,if_pos rfl]
    ring

theorem sum_fromGaps_bump (r b : ℕ) (z : ℕ → ℕ) :
    (∑ i ∈ range r, fromGaps r (bumpLast r b z) i)=
      r^2+r*b+∑ j ∈ range r, (j+1)*z j := by
  rw [sum_fromGaps,weighted_bump]
  omega

theorem sum_shifted_staircase (r : ℕ) (z : ℕ → ℕ) :
    (∑ i ∈ range r, fromGaps r (bumpLast r 1 z) i)=
      r^2+r+∑ j ∈ range r, (j+1)*z j := by
  simpa only [Nat.mul_one] using sum_fromGaps_bump r 1 z

theorem size_at_least_three_one (y : ℕ → ℕ) :
    (∀ i < 1, 3 ≤ y i+i) ↔ 2 ≤ gaps 1 y 0 := by
  rw [show gaps 1 y 0=y 0-1 by exact gaps_last 0 y]
  constructor
  · intro h
    have := h 0 (by omega)
    omega
  · intro h i hi
    have : i=0 := by omega
    subst i
    omega

theorem size_at_least_three_two (y : ℕ → ℕ) (hy : IsPositiveCore 2 y) :
    (∀ i < 2, 3 ≤ y i+i) ↔ 1 ≤ gaps 2 y 1 := by
  rw [show gaps 2 y 1=y 1-1 by exact gaps_last 1 y]
  constructor
  · intro h
    have := h 1 (by omega)
    omega
  · intro h i hi
    have hstep : y 1+2 ≤ y 0 := hy.2 0 (by omega)
    have : i=0 ∨ i=1 := by omega
    rcases this with rfl | rfl <;> omega

theorem exceptional_weight_one (z : ℕ → ℕ) :
    (∑ i ∈ range 1, fromGaps 1 (bumpLast 1 2 z) i)=
      3+∑ j ∈ range 1, (j+1)*z j := by
  simpa using sum_fromGaps_bump 1 2 z

theorem exceptional_weight_two (z : ℕ → ℕ) :
    (∑ i ∈ range 2, fromGaps 2 (bumpLast 2 1 z) i)=
      6+∑ j ∈ range 2, (j+1)*z j := by
  simpa using sum_fromGaps_bump 2 1 z

end LineSize.CoreGaps
end

section
/-! The selected intersection graph for a decreasing line-size sequence.
Core vertices form a clique. A tail vertex `j` is joined to the first `d j`
core vertices. The unused core capacities give the private point count. -/
namespace LineSize.SelectedGraph

open Finset

def edges (d : ℕ → ℕ) (k r : ℕ) : Finset (ℕ × ℕ) :=
  ((range k).product (range k)).filter fun e =>
    e.1 < e.2 ∧ (e.2 < r ∨ (r ≤ e.2 ∧ e.1 < d e.2))

@[simp] theorem mem_edges (d : ℕ → ℕ) (k r i j : ℕ) :
    (i,j) ∈ edges d k r ↔
      i < j ∧ j < k ∧ (j < r ∨ (r ≤ j ∧ i < d j)) := by
  simp only [edges,product_eq_sprod,mem_filter,mem_product,mem_range]
  omega

def outDegree (d : ℕ → ℕ) (k r i : ℕ) : ℕ :=
  ((edges d k r).filter fun e => e.1=i).card

def inDegree (d : ℕ → ℕ) (k r i : ℕ) : ℕ :=
  ((edges d k r).filter fun e => e.2=i).card

def degree (d : ℕ → ℕ) (k r i : ℕ) : ℕ :=
  outDegree d k r i+inDegree d k r i

def incidentEdges (d : ℕ → ℕ) (k r i : ℕ) : Finset (ℕ × ℕ) :=
  (edges d k r).filter fun e => e.1=i ∨ e.2=i

def inNeighbors (d : ℕ → ℕ) (k r i : ℕ) : Finset ℕ :=
  (range k).filter fun j => (j,i) ∈ edges d k r

def outNeighbors (d : ℕ → ℕ) (k r i : ℕ) : Finset ℕ :=
  (range k).filter fun j => (i,j) ∈ edges d k r

def tailNeighbors (d : ℕ → ℕ) (k r i : ℕ) : Finset ℕ :=
  (Ico r k).filter fun j => i < d j

@[simp] theorem mem_tailNeighbors (d : ℕ → ℕ) (k r i j : ℕ) :
    j ∈ tailNeighbors d k r i ↔ r ≤ j ∧ j < k ∧ i < d j := by
  simp only [tailNeighbors,mem_filter,mem_Ico,and_assoc]

theorem first_lt_core (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) (i j : ℕ)
    (he : (i,j) ∈ edges d k r) : i < r := by
  obtain ⟨hij,hjk,hselect⟩ := (mem_edges d k r i j).mp he
  rcases hselect with hjr | ⟨hrj,hid⟩
  · omega
  · have hbound := tail_size_le_core_length d k r hd hr j hrj hjk
    omega

theorem degree_eq_incident_card (d : ℕ → ℕ) (k r i : ℕ) :
    degree d k r i=(incidentEdges d k r i).card := by
  have hunion : incidentEdges d k r i=
      (edges d k r).filter (fun e => e.1=i) ∪
      (edges d k r).filter (fun e => e.2=i) := by
    ext e
    simp only [incidentEdges,mem_filter,mem_union,and_or_left]
  have hdisjoint : Disjoint
      ((edges d k r).filter fun e => e.1=i)
      ((edges d k r).filter fun e => e.2=i) := by
    apply disjoint_left.mpr
    intro e he hf
    obtain ⟨he,hfirst⟩ := mem_filter.mp he
    have hsecond := (mem_filter.mp hf).2
    have hlt := ((mem_edges d k r e.1 e.2).mp he).1
    omega
  unfold degree outDegree inDegree
  rw [hunion,card_union_of_disjoint hdisjoint]

theorem inDegree_eq_card_inNeighbors (d : ℕ → ℕ) (k r i : ℕ) :
    inDegree d k r i=(inNeighbors d k r i).card := by
  unfold inDegree
  apply card_bij (fun e _ => e.1)
  · rintro ⟨a,b⟩ he
    obtain ⟨he,hb⟩ := mem_filter.mp he
    dsimp at hb ⊢
    subst b
    have hm := (mem_edges d k r a i).mp he
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  · intro e he f hf hfirst
    apply Prod.ext hfirst
    exact ((mem_filter.mp he).2).trans ((mem_filter.mp hf).2).symm
  · intro j hj
    exact ⟨(j,i),mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩,rfl⟩

theorem outDegree_eq_card_outNeighbors (d : ℕ → ℕ) (k r i : ℕ) :
    outDegree d k r i=(outNeighbors d k r i).card := by
  unfold outDegree
  apply card_bij (fun e _ => e.2)
  · rintro ⟨a,b⟩ he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    dsimp at ha ⊢
    subst a
    have hm := (mem_edges d k r i b).mp he
    exact mem_filter.mpr ⟨mem_range.mpr hm.2.1,he⟩
  · intro e he f hf hsecond
    apply Prod.ext _ hsecond
    exact ((mem_filter.mp he).2).trans ((mem_filter.mp hf).2).symm
  · intro j hj
    exact ⟨(i,j),mem_filter.mpr ⟨(mem_filter.mp hj).2,rfl⟩,rfl⟩

theorem inNeighbors_core (d : ℕ → ℕ) (k r : ℕ) (hrk : r ≤ k)
    (i : ℕ) (hi : i < r) : inNeighbors d k r i=range i := by
  ext j
  simp only [inNeighbors,mem_filter,mem_range,mem_edges]
  omega

theorem inNeighbors_tail (d : ℕ → ℕ) (k r j : ℕ)
    (hrj : r ≤ j) (hjk : j < k) (hsize : d j ≤ j) :
    inNeighbors d k r j=range (d j) := by
  ext i
  simp only [inNeighbors,mem_filter,mem_range,mem_edges]
  omega

theorem outNeighbors_core (d : ℕ → ℕ) (k r : ℕ) (hrk : r ≤ k)
    (i : ℕ) (hi : i < r) :
    outNeighbors d k r i=Ico (i+1) r ∪ tailNeighbors d k r i := by
  ext j
  simp only [outNeighbors,mem_filter,mem_range,mem_edges,mem_union,
    mem_Ico,mem_tailNeighbors]
  omega

theorem outNeighbors_tail (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) (i : ℕ) (hi : r ≤ i) :
    outNeighbors d k r i=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hfirst := first_lt_core d k r hd hr i j (mem_filter.mp hj).2
  omega

theorem decreasing_injective (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k)
    (i j : ℕ) (hi : i < k) (hj : j < k) (heq : d i=d j) : i=j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt := hd i j hij hj
    omega
  · have hlt := hd j i hji hi
    omega

theorem tailNeighbors_card_le (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) (i : ℕ) :
    (tailNeighbors d k r i).card ≤ r-i := by
  have hcard : (tailNeighbors d k r i).card ≤ (Ioc i r).card := by
    apply card_le_card_of_injOn d
    · intro j hj
      obtain ⟨hrj,hjk,hid⟩ := (mem_tailNeighbors d k r i j).mp hj
      exact mem_Ioc.mpr ⟨hid,tail_size_le_core_length d k r hd hr j hrj hjk⟩
    · intro a ha b hb hab
      exact decreasing_injective d k hd a b
        ((mem_tailNeighbors d k r i a).mp ha).2.1
        ((mem_tailNeighbors d k r i b).mp hb).2.1 hab
  simpa only [Nat.card_Ioc] using hcard

theorem core_degree (d : ℕ → ℕ) (k r : ℕ) (hrk : r ≤ k)
    (i : ℕ) (hi : i < r) :
    degree d k r i=r-1+(tailNeighbors d k r i).card := by
  have hdisjoint : Disjoint (Ico (i+1) r) (tailNeighbors d k r i) := by
    apply disjoint_left.mpr
    intro j hj hjtail
    have hupper := (mem_Ico.mp hj).2
    have hlower := ((mem_tailNeighbors d k r i j).mp hjtail).1
    omega
  rw [degree,outDegree_eq_card_outNeighbors,inDegree_eq_card_inNeighbors,
    outNeighbors_core d k r hrk i hi,inNeighbors_core d k r hrk i hi,
    card_union_of_disjoint hdisjoint,Nat.card_Ico,card_range]
  omega

theorem core_degree_le (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) (i : ℕ) (hi : i < r) :
    degree d k r i ≤ d i := by
  have hdegree := core_degree d k r hr.1 i hi
  have htail := tailNeighbors_card_le d k r hd hr i
  have hsize := core_size_lower d k r hd hr i hi
  omega

theorem tail_degree (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) (j : ℕ)
    (hrj : r ≤ j) (hjk : j < k) : degree d k r j=d j := by
  have hsize := tail_size_le_core_length d k r hd hr j hrj hjk
  rw [degree,outDegree_eq_card_outNeighbors,inDegree_eq_card_inNeighbors,
    outNeighbors_tail d k r hd hr j hrj,
    inNeighbors_tail d k r j hrj hjk (by omega)]
  simp

theorem sum_core_outDegree (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) :
    ∑ i ∈ range r, outDegree d k r i=(edges d k r).card := by
  have hmap : Set.MapsTo (Prod.fst : ℕ × ℕ → ℕ)
      (↑(edges d k r) : Set (ℕ × ℕ)) (↑(range r) : Set ℕ) := by
    intro e he
    exact mem_range.mpr (first_lt_core d k r hd hr e.1 e.2 he)
  simpa only [outDegree] using (card_eq_sum_card_fiberwise hmap).symm

theorem sum_core_inDegree (d : ℕ → ℕ) (k r : ℕ) (hrk : r ≤ k) :
    ∑ i ∈ range r, inDegree d k r i=∑ i ∈ range r, i := by
  apply sum_congr rfl
  intro i hi
  rw [inDegree_eq_card_inNeighbors,inNeighbors_core d k r hrk i (mem_range.mp hi),card_range]

theorem sum_core_degree (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) :
    ∑ i ∈ range r, degree d k r i=(edges d k r).card+∑ i ∈ range r, i := by
  simp only [degree,sum_add_distrib]
  rw [sum_core_outDegree d k r hd hr,sum_core_inDegree d k r hr.1]

/-- Each selected edge contributes one shared point. The remaining core
capacities contribute private points, giving exactly the point cost. -/
theorem cost_identity (d : ℕ → ℕ) (k r : ℕ)
    (hd : Decreasing d k) (hr : IsCoreLength d k r) :
    (edges d k r).card+(∑ i ∈ range r, (d i-degree d k r i))=pointCost d k := by
  have hsum : (∑ i ∈ range r, d i)=
      (∑ i ∈ range r, (d i-degree d k r i))+
        ((edges d k r).card+∑ i ∈ range r, i) := by
    rw [← sum_core_degree d k r hd hr,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    exact (Nat.sub_add_cancel (core_degree_le d k r hd hr i (mem_range.mp hi))).symm
  rw [pointCost_eq_core d k r hr]
  unfold pointCost
  rw [sum_tsub_distrib (range r) (f := d) (g := fun i => i)
    (fun i hi => (hr.2.1 i (mem_range.mp hi)).le)]
  omega

end LineSize.SelectedGraph
end

section
/-! Canonical decreasing tuples of line sizes and their finite cost count.
The geometric realization of these tuples is handled separately. -/
namespace LineSize

open Finset

def tupleValues (S : Finset ℕ) : List ℕ := S.sort (· ≥ ·)

def tupleAt (S : Finset ℕ) (i : ℕ) : ℕ := (tupleValues S).getD i 0

def tupleCost (S : Finset ℕ) : ℕ := pointCost (tupleAt S) S.card

@[simp] theorem tupleValues_length (S : Finset ℕ) : (tupleValues S).length=S.card := by
  simp [tupleValues]

@[simp] theorem mem_tupleValues (S : Finset ℕ) (s : ℕ) : s ∈ tupleValues S ↔ s ∈ S := by
  simp [tupleValues]

@[simp] theorem tupleValues_toFinset (S : Finset ℕ) : (tupleValues S).toFinset=S := by
  simp [tupleValues]

theorem tupleAt_eq_getElem (S : Finset ℕ) (i : ℕ) (hi : i < S.card) :
    tupleAt S i=(tupleValues S)[i]'(by simpa only [tupleValues_length] using hi) := by
  exact (List.getElem_eq_getD 0).symm

theorem tupleAt_decreasing (S : Finset ℕ) : Decreasing (tupleAt S) S.card := by
  intro i j hij hj
  have hi : i < S.card := by omega
  have hi' : i < (tupleValues S).length := by simpa only [tupleValues_length] using hi
  have hj' : j < (tupleValues S).length := by simpa only [tupleValues_length] using hj
  rw [tupleAt_eq_getElem S i hi,tupleAt_eq_getElem S j hj]
  exact (S.sortedGT_sort.pairwise).rel_get_of_lt (a := ⟨i,hi'⟩) (b := ⟨j,hj'⟩) hij

theorem tupleAt_mem (S : Finset ℕ) (i : ℕ) (hi : i < S.card) : tupleAt S i ∈ S := by
  rw [tupleAt_eq_getElem S i hi]
  apply (mem_tupleValues S _).mp
  exact List.get_mem (tupleValues S) ⟨i,by simpa only [tupleValues_length] using hi⟩

theorem mem_iff_tupleAt (S : Finset ℕ) (s : ℕ) :
    s ∈ S ↔ ∃ i < S.card, tupleAt S i=s := by
  constructor
  · intro hs
    obtain ⟨i,hi,hvalue⟩ := List.mem_iff_getElem.mp ((mem_tupleValues S s).mpr hs)
    have hi' : i < S.card := by simpa only [tupleValues_length] using hi
    exact ⟨i,hi',(tupleAt_eq_getElem S i hi').trans hvalue⟩
  · rintro ⟨i,hi,rfl⟩
    exact tupleAt_mem S i hi

theorem tupleAt_eq_zero_of_ge (S : Finset ℕ) (i : ℕ) (hi : S.card ≤ i) :
    tupleAt S i=0 := by
  have hnone : (tupleValues S)[i]?=none :=
    List.getElem?_eq_none (by simpa only [tupleValues_length] using hi)
  simp only [tupleAt,List.getD_eq_getElem?_getD,hnone,Option.getD_none]

theorem tupleAt_injective (S : Finset ℕ) (i j : ℕ)
    (hi : i < S.card) (hj : j < S.card) (heq : tupleAt S i=tupleAt S j) : i=j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have := tupleAt_decreasing S i j hij hj
    omega
  · have := tupleAt_decreasing S j i hji hi
    omega

theorem tupleAt_image_range (S : Finset ℕ) : (range S.card).image (tupleAt S)=S := by
  ext s
  constructor
  · intro hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact tupleAt_mem S i (mem_range.mp hi)
  · intro hs
    obtain ⟨i,hi,hvalue⟩ := (mem_iff_tupleAt S s).mp hs
    exact mem_image.mpr ⟨i,mem_range.mpr hi,hvalue⟩

theorem tupleAt_ge_three (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s)
    (i : ℕ) (hi : i < S.card) : 3 ≤ tupleAt S i := hS _ (tupleAt_mem S i hi)

theorem tupleAt_zero_le_cost (S : Finset ℕ) (hS : 0 < S.card) :
    tupleAt S 0 ≤ tupleCost S := by
  have hsum : tupleAt S 0-0 ≤ ∑ i ∈ range S.card, (tupleAt S i-i) :=
    single_le_sum (fun i _ => Nat.zero_le (tupleAt S i-i)) (mem_range.mpr hS)
  simpa only [Nat.sub_zero,tupleCost,pointCost] using hsum

theorem tupleAt_le_cost (S : Finset ℕ) (i : ℕ) (hi : i < S.card) :
    tupleAt S i ≤ tupleCost S := by
  have hhead : tupleAt S i ≤ tupleAt S 0 := by
    by_cases hz : i=0
    · subst i
      exact le_rfl
    · exact (tupleAt_decreasing S 0 i (by omega) hi).le
  exact hhead.trans (tupleAt_zero_le_cost S (by omega))

theorem mem_le_tupleCost (S : Finset ℕ) (s : ℕ) (hs : s ∈ S) : s ≤ tupleCost S := by
  obtain ⟨i,hi,rfl⟩ := (mem_iff_tupleAt S s).mp hs
  exact tupleAt_le_cost S i hi

@[simp] theorem tupleCost_empty : tupleCost ∅=0 := by
  simp [tupleCost,pointCost]

@[simp] theorem tupleCost_singleton (s : ℕ) : tupleCost {s}=s := by
  simp [tupleCost,pointCost,tupleAt,tupleValues]

def feasibleSizes (n : ℕ) : Finset (Finset ℕ) :=
  (Icc 3 n).powerset.filter (fun S => tupleCost S ≤ n)

def tupleCount (n : ℕ) : ℕ := (feasibleSizes n).card

/-- The interval bound in the finite enumeration follows from the cost
bound; it imposes no additional mathematical condition. -/
@[simp] theorem mem_feasibleSizes (n : ℕ) (S : Finset ℕ) :
    S ∈ feasibleSizes n ↔ (∀ s ∈ S, 3 ≤ s) ∧ tupleCost S ≤ n := by
  simp only [feasibleSizes,mem_filter,mem_powerset]
  constructor
  · rintro ⟨hsub,hcost⟩
    exact ⟨fun s hs => (mem_Icc.mp (hsub hs)).1,hcost⟩
  · rintro ⟨hpos,hcost⟩
    refine ⟨?_,hcost⟩
    intro s hs
    exact mem_Icc.mpr ⟨hpos s hs,(mem_le_tupleCost S s hs).trans hcost⟩

@[simp] theorem empty_mem_feasibleSizes (n : ℕ) : ∅ ∈ feasibleSizes n := by
  simp

theorem feasibleSizes_mono : Monotone feasibleSizes := by
  intro n m hnm S hS
  obtain ⟨hpos,hcost⟩ := (mem_feasibleSizes n S).mp hS
  exact (mem_feasibleSizes m S).mpr ⟨hpos,hcost.trans hnm⟩

theorem tupleCount_mono : Monotone tupleCount := by
  intro n m hnm
  exact card_le_card (feasibleSizes_mono hnm)

theorem feasibleSizes_of_lt_three (n : ℕ) (hn : n < 3) : feasibleSizes n={∅} := by
  ext S
  rw [mem_feasibleSizes,mem_singleton]
  constructor
  · rintro ⟨hpos,hcost⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hlo := hpos s hs
    have hhi := mem_le_tupleCost S s hs
    omega
  · rintro rfl
    simp

@[simp] theorem tupleCount_of_lt_three (n : ℕ) (hn : n < 3) : tupleCount n=1 := by
  rw [tupleCount,feasibleSizes_of_lt_three n hn,card_singleton]

end LineSize
end

noncomputable section
/-! Explicit nonvertical real lines and finite avoidance for constructing
generic carrier arrangements. -/
namespace LineSize

structure Carrier where
  slope : ℝ
  intercept : ℝ

noncomputable instance : DecidableEq Carrier := Classical.decEq _

def OnCarrier (C : Carrier) (p : Point) : Prop :=
  p.2=C.slope*p.1+C.intercept

def graphPoint (C : Carrier) (x : ℝ) : Point :=
  (x,C.slope*x+C.intercept)

def carrierLine (C : Carrier) : AffineSubspace ℝ Point :=
  line[ℝ, graphPoint C 0, graphPoint C 1]

@[simp] theorem graphPoint_on (C : Carrier) (x : ℝ) :
    OnCarrier C (graphPoint C x) := rfl

theorem mem_carrierLine (C : Carrier) (p : Point) :
    p ∈ carrierLine C ↔ OnCarrier C p := by
  unfold carrierLine
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t,rfl⟩
    simp [OnCarrier, graphPoint, AffineMap.lineMap_apply_module]
    ring
  · intro h
    refine ⟨p.1,?_⟩
    apply Prod.ext
    · simp [graphPoint, AffineMap.lineMap_apply_module]
    · simp only [graphPoint, AffineMap.lineMap_apply_module, Prod.snd_add,
        Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, mul_one]
      unfold OnCarrier at h
      nlinarith

def meet (C D : Carrier) : Point :=
  graphPoint C ((D.intercept-C.intercept)/(C.slope-D.slope))

theorem meet_on_left (C D : Carrier) : OnCarrier C (meet C D) := rfl

theorem meet_on_right (C D : Carrier) (hne : C.slope ≠ D.slope) :
    OnCarrier D (meet C D) := by
  unfold OnCarrier meet graphPoint
  dsimp
  field_simp [sub_ne_zero.mpr hne]
  ring

theorem meet_unique (C D : Carrier) (hne : C.slope ≠ D.slope)
    (p : Point) (hC : OnCarrier C p) (hD : OnCarrier D p) : p=meet C D := by
  have hx : p.1=(D.intercept-C.intercept)/(C.slope-D.slope) := by
    apply (eq_div_iff (sub_ne_zero.mpr hne)).2
    unfold OnCarrier at hC hD
    nlinarith
  apply Prod.ext hx
  change p.2=C.slope*((D.intercept-C.intercept)/(C.slope-D.slope))+C.intercept
  rw [← hx]
  exact hC

theorem meet_comm (C D : Carrier) (hne : C.slope ≠ D.slope) : meet C D=meet D C := by
  exact (meet_unique C D hne (meet D C) (meet_on_right D C hne.symm)
    (meet_on_left D C)).symm

theorem exists_transversal_avoiding (C : Finset Carrier) (F : Finset Point) :
    ∃ D : Carrier, (∀ c ∈ C, D.slope ≠ c.slope) ∧
      (∀ p ∈ F, ¬OnCarrier D p) := by
  classical
  obtain ⟨m,hm⟩ := Infinite.exists_notMem_finset (C.image Carrier.slope)
  obtain ⟨b,hb⟩ := Infinite.exists_notMem_finset (F.image fun p => p.2-m*p.1)
  refine ⟨⟨m,b⟩,?_,?_⟩
  · intro c hc heq
    apply hm
    exact Finset.mem_image.mpr ⟨c,hc,heq.symm⟩
  · intro p hp hon
    apply hb
    refine Finset.mem_image.mpr ⟨p,hp,?_⟩
    change p.2=m*p.1+b at hon
    linarith

theorem graphPoint_injective (C : Carrier) : Function.Injective (graphPoint C) := by
  intro x y h
  exact congrArg Prod.fst h

theorem exists_point_avoiding (C : Carrier) (F : Finset Point) :
    ∃ p : Point, OnCarrier C p ∧ p ∉ F := by
  classical
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset (F.image Prod.fst)
  refine ⟨graphPoint C x,graphPoint_on C x,?_⟩
  intro hp
  apply hx
  exact Finset.mem_image.mpr ⟨graphPoint C x,hp,rfl⟩

end LineSize
end

section
/-! Intersections of distinct actual lines form a finite forbidden set. -/
namespace LineSize

theorem line_inter_subsingleton (a b c d : Point)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) :
    ((line[ℝ, a, b] : Set Point) ∩ (line[ℝ, c, d] : Set Point)).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have h₁ := affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hxy
  have h₂ := affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 hxy
  exact hne (h₁.symm.trans h₂)

noncomputable def lineCrossing (a b c d : Point) : Finset Point := by
  classical
  exact if h : line[ℝ, a, b] = line[ℝ, c, d] then ∅ else
    (line_inter_subsingleton a b c d h).finite.toFinset

theorem mem_lineCrossing (a b c d p : Point)
    (hne : line[ℝ, a, b] ≠ line[ℝ, c, d]) :
    p ∈ lineCrossing a b c d ↔ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
  classical
  simp [lineCrossing,hne]

noncomputable def forbiddenCrossings (P : Finset Point) (a b : Point) : Finset Point := by
  classical
  exact P.biUnion fun p => P.biUnion fun q => lineCrossing a b p q

theorem secant_forbidden (P : Finset Point) (a b p q x : Point)
    (hp : p ∈ P) (hq : q ∈ P)
    (hne : line[ℝ, a, b] ≠ line[ℝ, p, q])
    (hx : x ∈ line[ℝ, a, b]) (hsec : x ∈ line[ℝ, p, q]) :
    x ∈ forbiddenCrossings P a b := by
  classical
  apply Finset.mem_biUnion.mpr
  refine ⟨p,hp,Finset.mem_biUnion.mpr ⟨q,hq,?_⟩⟩
  exact (mem_lineCrossing a b p q x hne).mpr ⟨hx,hsec⟩

end LineSize
end

section
/-! The coordinate Sylvester–Gallai theorem gives an actual affine line
containing exactly two points of any finite noncollinear real-plane set. -/
namespace LineSize

theorem lineMap_coordinates (a b : Point) (t : ℝ) :
    AffineMap.lineMap a b t =
      (a.1+t*(b.1-a.1),a.2+t*(b.2-a.2)) := by
  rw [AffineMap.lineMap_apply_module']
  apply Prod.ext
  · change t*(b.1-a.1)+a.1=a.1+t*(b.1-a.1)
    ring
  · change t*(b.2-a.2)+a.2=a.2+t*(b.2-a.2)
    ring

theorem coordinate_collinear_iff_mem_line (a b r : Point) (hab : a ≠ b) :
    SylvesterGallai.Collinear a b r ↔ r ∈ line[ℝ,a,b] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (SylvesterGallai.collinear_iff_param a b r hab).mp h
    exact ⟨t,(lineMap_coordinates a b t).trans ht.symm⟩
  · rintro ⟨t,rfl⟩
    rw [lineMap_coordinates]
    exact SylvesterGallai.collinear_of_param a b t

theorem coordinate_setCollinear_iff (P : Finset Point) :
    SylvesterGallai.SetCollinear P ↔ Collinear ℝ (P : Set Point) := by
  classical
  constructor
  · intro h
    by_cases hP : P.Nonempty
    · obtain ⟨a,ha⟩ := hP
      apply (collinear_iff_of_mem (k := ℝ) (show a ∈ (P : Set Point) from ha)).mpr
      by_cases hsingle : ∀ q ∈ P, q=a
      · refine ⟨(0 : Point),?_⟩
        intro q hq
        refine ⟨0,?_⟩
        rw [zero_smul,zero_vadd]
        exact hsingle q hq
      · push Not at hsingle
        obtain ⟨b,hb,hba⟩ := hsingle
        refine ⟨(b -ᵥ a : Point),?_⟩
        intro q hq
        have hline : q ∈ line[ℝ,a,b] :=
          (coordinate_collinear_iff_mem_line a b q hba.symm).mp (h a ha b hb q hq)
        obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
        exact ⟨t,by simpa only [AffineMap.lineMap_apply] using ht.symm⟩
    · have hP0 : P=∅ := Finset.not_nonempty_iff_eq_empty.mp hP
      subst P
      simpa only [Finset.coe_empty] using (collinear_empty ℝ Point)
  · intro h a ha b hb r hr
    by_cases hab : a=b
    · subst b
      exact SylvesterGallai.collinear_self_left a r
    · exact (coordinate_collinear_iff_mem_line a b r hab).mpr
        (h.mem_affineSpan_of_mem_of_ne ha hb hr hab)

theorem linePoints_eq_self_of_collinear (P : Finset Point)
    (hP : Collinear ℝ (P : Set Point)) (a b : Point)
    (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) :
    linePoints P a b=P := by
  ext r
  constructor
  · intro hr
    exact ((mem_linePoints P a b r).mp hr).1
  · intro hr
    exact (mem_linePoints P a b r).mpr
      ⟨hr,hP.mem_affineSpan_of_mem_of_ne ha hb hr hab⟩

theorem hasLineSize_eq_card_of_collinear (P : Finset Point)
    (hP : Collinear ℝ (P : Set Point)) {d : ℕ} (hd : HasLineSize P d) :
    d=P.card := by
  obtain ⟨a,ha,b,hb,hab,hsize⟩ := hd
  rw [linePoints_eq_self_of_collinear P hP a b ha hb hab] at hsize
  exact hsize.symm

theorem not_collinear_of_distinct_sizes (P : Finset Point) {d e : ℕ}
    (hd : HasLineSize P d) (he : HasLineSize P e) (hne : d ≠ e) :
    ¬Collinear ℝ (P : Set Point) := by
  intro hP
  exact hne ((hasLineSize_eq_card_of_collinear P hP hd).trans
    (hasLineSize_eq_card_of_collinear P hP he).symm)

theorem linePoints_eq_pair_of_ordinary (P : Finset Point) (a b : Point)
    (h : SylvesterGallai.IsOrdinaryLine P a b) :
    linePoints P a b={a,b} := by
  classical
  obtain ⟨ha,hb,hab,hordinary⟩ := h
  ext r
  constructor
  · intro hr
    obtain ⟨hrP,hrline⟩ := (mem_linePoints P a b r).mp hr
    have hcol := (coordinate_collinear_iff_mem_line a b r hab).mpr hrline
    rcases hordinary r hrP hcol with rfl | rfl <;> simp
  · intro hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with hr | hr
    · subst r
      exact (mem_linePoints P a b a).mpr ⟨ha,left_mem_affineSpan_pair ℝ a b⟩
    · subst r
      exact (mem_linePoints P a b b).mpr ⟨hb,right_mem_affineSpan_pair ℝ a b⟩

theorem hasLineSize_two_of_coordinate_noncollinear (P : Finset Point)
    (hP : ¬SylvesterGallai.SetCollinear P) : HasLineSize P 2 := by
  classical
  obtain ⟨a,ha,b,hb,hab,hordinary⟩ := SylvesterGallai.sylvester_gallai P hP
  refine ⟨a,ha,b,hb,hab,?_⟩
  rw [linePoints_eq_pair_of_ordinary P a b hordinary]
  simp [hab]

/-- Every finite noncollinear set of actual real-plane points has a
determined affine line containing exactly two of its points. -/
theorem ordinary_line_exists (P : Finset Point)
    (hP : ¬Collinear ℝ (P : Set Point)) : HasLineSize P 2 :=
  hasLineSize_two_of_coordinate_noncollinear P
    (fun h => hP ((coordinate_setCollinear_iff P).mp h))

theorem ordinary_line_exists_of_distinct_sizes (P : Finset Point) {d e : ℕ}
    (hd : HasLineSize P d) (he : HasLineSize P e) (hne : d ≠ e) :
    HasLineSize P 2 :=
  ordinary_line_exists P (not_collinear_of_distinct_sizes P hd he hne)

theorem ordinary_line_exists_of_triangle (P : Finset Point) (a b c : Point)
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b)
    (hnot : c ∉ line[ℝ,a,b]) : HasLineSize P 2 := by
  apply hasLineSize_two_of_coordinate_noncollinear P
  intro h
  exact hnot ((coordinate_collinear_iff_mem_line a b c hab).mp (h a ha b hb c hc))

end LineSize
end

noncomputable section
/-! Records consist of the actual sizes of lines determined by two distinct
points. The count ranges over a finite set of records, while realizability
quantifies over arbitrary finite subsets of the real plane. -/
namespace LineSize

theorem hasLineSize_bounds (P : Finset Point) (s : ℕ)
    (hs : HasLineSize P s) : 2 ≤ s ∧ s ≤ P.card := by
  classical
  obtain ⟨a,ha,b,hb,hab,he⟩ := hs
  have hpair : ({a,b} : Finset Point) ⊆ linePoints P a b := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hpa | hp
    · subst p
      exact (mem_linePoints P a b a).mpr ⟨ha,left_mem_affineSpan_pair _ _ _⟩
    · have hp' : p=b := Finset.mem_singleton.mp hp
      subst p
      exact (mem_linePoints P a b b).mpr ⟨hb,right_mem_affineSpan_pair _ _ _⟩
  have hlo := Finset.card_le_card hpair
  have hhi := Finset.card_le_card (linePoints_subset P a b)
  rw [Finset.card_pair hab,he] at hlo
  rw [he] at hhi
  exact ⟨hlo,hhi⟩

def lineSizeRecord (P : Finset Point) : Finset ℕ := by
  classical
  exact (Finset.range (P.card+1)).filter (HasLineSize P)

@[simp] theorem mem_lineSizeRecord (P : Finset Point) (s : ℕ) :
    s ∈ lineSizeRecord P ↔ HasLineSize P s := by
  classical
  simp only [lineSizeRecord,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨by have := (hasLineSize_bounds P s h).2; omega,h⟩⟩

theorem lineSizeRecord_bounds (P : Finset Point) {s : ℕ}
    (hs : s ∈ lineSizeRecord P) : 2 ≤ s ∧ s ≤ P.card :=
  hasLineSize_bounds P s ((mem_lineSizeRecord P s).mp hs)

theorem lineSizeRecord_subset (P : Finset Point) :
    lineSizeRecord P ⊆ Finset.range (P.card+1) := by
  intro s hs
  exact Finset.mem_range.mpr (by have := (lineSizeRecord_bounds P hs).2; omega)

theorem lineSizeRecord_eq_empty_of_card_le_one (P : Finset Point)
    (hP : P.card ≤ 1) : lineSizeRecord P = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  have hb := lineSizeRecord_bounds P hs
  omega

def largeLineSizeRecord (P : Finset Point) : Finset ℕ :=
  (lineSizeRecord P).filter (3 ≤ ·)

@[simp] theorem mem_largeLineSizeRecord (P : Finset Point) (s : ℕ) :
    s ∈ largeLineSizeRecord P ↔ HasLineSize P s ∧ 3 ≤ s := by
  simp [largeLineSizeRecord]

theorem lineSizeRecord_eq_insert_two (P : Finset Point)
    (h2 : HasLineSize P 2) :
    lineSizeRecord P = insert 2 (largeLineSizeRecord P) := by
  ext s
  simp only [mem_lineSizeRecord,Finset.mem_insert,mem_largeLineSizeRecord]
  constructor
  · intro hs
    have hb := (hasLineSize_bounds P s hs).1
    by_cases he : s=2
    · exact Or.inl he
    · exact Or.inr ⟨hs,by omega⟩
  · rintro (rfl | ⟨hs,_⟩)
    · exact h2
    · exact hs

def attainableRecords (n : ℕ) : Finset (Finset ℕ) := by
  classical
  exact (Finset.range (n+1)).powerset.filter
    (fun record => ∃ P : Finset Point, P.card=n ∧ lineSizeRecord P=record)

@[simp] theorem mem_attainableRecords (n : ℕ) (record : Finset ℕ) :
    record ∈ attainableRecords n ↔
      ∃ P : Finset Point, P.card=n ∧ lineSizeRecord P=record := by
  classical
  simp only [attainableRecords,Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨P,hP,rfl⟩
    refine ⟨Finset.mem_powerset.mpr ?_,P,hP,rfl⟩
    rw [← hP]
    exact lineSizeRecord_subset P

def lineSizeCount (n : ℕ) : ℕ := (attainableRecords n).card

theorem record_cost_le (n : ℕ) (record : Finset ℕ)
    (hrecord : record ∈ attainableRecords n) (d : ℕ → ℕ) (k : ℕ)
    (hd : ∀ i < k, d i ∈ record)
    (hdistinct : ∀ i j, i < j → j < k → d i ≠ d j) :
    pointCost d k ≤ n := by
  obtain ⟨P,hP,rfl⟩ := (mem_attainableRecords n record).mp hrecord
  rw [← hP]
  exact realizable_cost_le P d k
    (fun i hi => (mem_lineSizeRecord P (d i)).mp (hd i hi)) hdistinct

theorem attainableRecords_zero : attainableRecords 0 = {∅} := by
  classical
  ext record
  rw [mem_attainableRecords,Finset.mem_singleton]
  constructor
  · rintro ⟨P,hP,hrecord⟩
    rw [Finset.card_eq_zero.mp hP] at hrecord
    rw [← hrecord]
    exact lineSizeRecord_eq_empty_of_card_le_one ∅ (by simp)
  · rintro rfl
    exact ⟨∅,by simp,lineSizeRecord_eq_empty_of_card_le_one ∅ (by simp)⟩

theorem attainableRecords_one : attainableRecords 1 = {∅} := by
  classical
  ext record
  rw [mem_attainableRecords,Finset.mem_singleton]
  constructor
  · rintro ⟨P,hP,hrecord⟩
    rw [← hrecord]
    exact lineSizeRecord_eq_empty_of_card_le_one P hP.le
  · rintro rfl
    refine ⟨{(0,0)},by simp,?_⟩
    exact lineSizeRecord_eq_empty_of_card_le_one _ (by simp)

@[simp] theorem lineSizeCount_zero : lineSizeCount 0 = 1 := by
  simp [lineSizeCount,attainableRecords_zero]

@[simp] theorem lineSizeCount_one : lineSizeCount 1 = 1 := by
  simp [lineSizeCount,attainableRecords_one]

end LineSize
end

noncomputable section
/-! A quantitative second-order logarithmic expansion of the actual
geometric characteristic factor. The error is explicit in its parameter;
no limiting distribution or local limit theorem is assumed. -/
namespace LineSize.Geometric

open Finset

def linear (x : ℝ) : ℂ := Complex.I * (x : ℂ)

@[simp] theorem linear_norm (x : ℝ) : ‖linear x‖ = |x| := by
  simp [linear, Complex.norm_real, Real.norm_eq_abs]

theorem linear_sq (x : ℝ) : (linear x) ^ 2 = -((x ^ 2 : ℝ) : ℂ) := by
  simp [linear, mul_pow, Complex.I_sq]

theorem phase_quadratic_error {x : ℝ} (hx : |x| ≤ 1) :
    ‖phase x - 1 - linear x‖ ≤ |x| ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le (x := linear x)
    (by simpa only [linear_norm] using hx)
  rw [linear_norm] at h
  simpa only [phase, linear] using h

theorem phase_cubic_error {x : ℝ} (hx : |x| ≤ 1) :
    ‖phase x - 1 - linear x + ((x ^ 2 : ℝ) : ℂ) / 2‖ ≤
      Real.exp 1 * |x| ^ 3 := by
  have hsum : (∑ j ∈ range 3, linear x ^ j / (j.factorial : ℂ)) =
      1 + linear x - ((x ^ 2 : ℝ) : ℂ) / 2 := by
    simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add, linear_sq]
    ring
  have hid : phase x - 1 - linear x + ((x ^ 2 : ℝ) : ℂ) / 2 =
      Complex.exp (linear x) - ∑ j ∈ range 3, linear x ^ j / (j.factorial : ℂ) := by
    rw [hsum]
    change Complex.exp (linear x) - 1 - linear x + ((x ^ 2 : ℝ) : ℂ) / 2 = _
    ring
  rw [hid]
  calc
    _ ≤ ‖linear x‖ ^ 3 * Real.exp ‖linear x‖ :=
      Complex.norm_exp_sub_sum_le_norm_mul_exp _ 3
    _ = |x| ^ 3 * Real.exp |x| := by rw [linear_norm]
    _ ≤ |x| ^ 3 * Real.exp 1 := by gcongr
    _ = Real.exp 1 * |x| ^ 3 := by ring

theorem inverse_log_quadratic_error {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)⁻¹ - (w + w ^ 2 / 2)‖ ≤ (2 / 3 : ℝ) * ‖w‖ ^ 3 := by
  have hw1 : ‖w‖ < 1 := lt_of_le_of_lt hw (by norm_num)
  have h := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 2 hw1
  have hpoly : Complex.logTaylor 3 (-w) = -w - w ^ 2 / 2 := by
    simp only [Complex.logTaylor, sum_range_succ, sum_range_zero, pow_zero,
      pow_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, div_zero, div_one,
      zero_add]
    ring
  have hid : Complex.log (1 - w)⁻¹ + Complex.logTaylor 3 (-w) =
      Complex.log (1 - w)⁻¹ - (w + w ^ 2 / 2) := by rw [hpoly]; ring
  norm_num only at h
  rw [hid] at h
  have hinv : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (sub_pos.mpr hw1)]
    linarith
  calc
    _ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := h
    _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
    _ = (2 / 3 : ℝ) * ‖w‖ ^ 3 := by ring

theorem perturbation_linear_error {q x : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hx : |x| ≤ 1) :
    ‖perturbation q x - ((q / (1 - q) : ℝ) : ℂ) * linear x‖ ≤
      q / (1 - q) * |x| ^ 2 := by
  have ha : 0 ≤ q / (1 - q) := div_nonneg hq (sub_pos.mpr hq1).le
  have hid : perturbation q x - ((q / (1 - q) : ℝ) : ℂ) * linear x =
      ((q / (1 - q) : ℝ) : ℂ) * (phase x - 1 - linear x) := by
    unfold perturbation
    push_cast
    ring
  rw [hid, norm_mul]
  have hnorm : ‖((q / (1 - q) : ℝ) : ℂ)‖ = q / (1 - q) :=
    Complex.norm_of_nonneg ha
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (phase_quadratic_error hx) ha

theorem perturbation_cubic_error {q x : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hx : |x| ≤ 1) :
    ‖perturbation q x - ((q / (1 - q) : ℝ) : ℂ) * linear x +
      ((q / (1 - q) * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤
      (q / (1 - q)) * Real.exp 1 * |x| ^ 3 := by
  have ha : 0 ≤ q / (1 - q) := div_nonneg hq (sub_pos.mpr hq1).le
  have hid : perturbation q x - ((q / (1 - q) : ℝ) : ℂ) * linear x +
      ((q / (1 - q) * x ^ 2 / 2 : ℝ) : ℂ) =
      ((q / (1 - q) : ℝ) : ℂ) *
        (phase x - 1 - linear x + ((x ^ 2 : ℝ) : ℂ) / 2) := by
    unfold perturbation
    push_cast
    ring
  rw [hid, norm_mul, Complex.norm_of_nonneg ha]
  calc
    _ ≤ (q / (1 - q)) * (Real.exp 1 * |x| ^ 3) :=
      mul_le_mul_of_nonneg_left (phase_cubic_error hx) ha
    _ = (q / (1 - q)) * Real.exp 1 * |x| ^ 3 := by ring

theorem perturbation_square_error {q x : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hx : |x| ≤ 1) :
    ‖(perturbation q x) ^ 2 - (((q / (1 - q) : ℝ) : ℂ) * linear x) ^ 2‖ ≤
      2 * (q / (1 - q)) ^ 2 * |x| ^ 3 := by
  let a : ℝ := q / (1 - q)
  let w := perturbation q x
  let l : ℂ := (a : ℂ) * linear x
  have ha : 0 ≤ a := div_nonneg hq (sub_pos.mpr hq1).le
  have hl : ‖l‖ = a * |x| := by
    dsimp only [l]
    rw [norm_mul, Complex.norm_of_nonneg ha, linear_norm]
  have hlinear : ‖w - l‖ ≤ a * |x| ^ 2 := by
    simpa only [w, l, a]
      using perturbation_linear_error hq hq1 hx
  have hw : ‖w‖ ≤ a * |x| := perturbation_norm hq hq1 x
  change ‖w ^ 2 - l ^ 2‖ ≤ 2 * a ^ 2 * |x| ^ 3
  rw [show w ^ 2 - l ^ 2 = (w - l) * (w + l) by ring, norm_mul]
  calc
    _ ≤ (a * |x| ^ 2) * (‖w‖ + ‖l‖) := mul_le_mul hlinear (norm_add_le _ _) (by positivity) (by positivity)
    _ ≤ (a * |x| ^ 2) * (a * |x| + a * |x|) := by rw [hl]; gcongr
    _ = 2 * a ^ 2 * |x| ^ 3 := by ring

theorem scalarFactor_log_quadratic_error {q x : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hx : |x| ≤ 1)
    (hw : ‖perturbation q x‖ ≤ 1 / 2) :
    ‖Complex.log (scalarFactor q x) -
      (((q / (1 - q) : ℝ) : ℂ) * linear x -
        ((q / (1 - q) ^ 2 * x ^ 2 / 2 : ℝ) : ℂ))‖ ≤
      (Real.exp 1 * (q / (1 - q)) + (q / (1 - q)) ^ 2 +
        (2 / 3 : ℝ) * (q / (1 - q)) ^ 3) * |x| ^ 3 := by
  let a : ℝ := q / (1 - q)
  let w := perturbation q x
  let l : ℂ := (a : ℂ) * linear x
  have ha : 0 ≤ a := div_nonneg hq (sub_pos.mpr hq1).le
  have hl2 : l ^ 2 = -((a ^ 2 * x ^ 2 : ℝ) : ℂ) := by
    dsimp only [l]
    rw [mul_pow, linear_sq]
    push_cast
    ring
  have hparam : a + a ^ 2 = q / (1 - q) ^ 2 := by
    dsimp [a]
    field_simp
    ring
  let target : ℂ := l - (((a + a ^ 2) * x ^ 2 / 2 : ℝ) : ℂ)
  have hid : w + w ^ 2 / 2 - target =
      (w - l + ((a * x ^ 2 / 2 : ℝ) : ℂ)) + (w ^ 2 - l ^ 2) / 2 := by
    rw [hl2]
    dsimp [target]
    push_cast
    ring
  have hpoly : ‖w + w ^ 2 / 2 - target‖ ≤
      (Real.exp 1 * a + a ^ 2) * |x| ^ 3 := by
    have h1 : ‖w - l + ((a * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ a * Real.exp 1 * |x| ^ 3 := by
      simpa only [w, l, a]
        using perturbation_cubic_error hq hq1 hx
    have h2 : ‖w ^ 2 - l ^ 2‖ ≤ 2 * a ^ 2 * |x| ^ 3 := by
      simpa only [w, l, a]
        using perturbation_square_error hq hq1 hx
    rw [hid]
    calc
      _ ≤ ‖w - l + ((a * x ^ 2 / 2 : ℝ) : ℂ)‖ + ‖(w ^ 2 - l ^ 2) / 2‖ := norm_add_le _ _
      _ = ‖w - l + ((a * x ^ 2 / 2 : ℝ) : ℂ)‖ + ‖w ^ 2 - l ^ 2‖ / 2 := by norm_num [norm_div]
      _ ≤ a * Real.exp 1 * |x| ^ 3 + (2 * a ^ 2 * |x| ^ 3) / 2 := by gcongr
      _ = (Real.exp 1 * a + a ^ 2) * |x| ^ 3 := by ring
  have hlog : ‖Complex.log (scalarFactor q x) - (w + w ^ 2 / 2)‖ ≤
      (2 / 3 : ℝ) * a ^ 3 * |x| ^ 3 := by
    rw [scalarFactor_eq_inv_one_sub hq1]
    calc
      _ ≤ (2 / 3 : ℝ) * ‖w‖ ^ 3 := inverse_log_quadratic_error hw
      _ ≤ (2 / 3 : ℝ) * (a * |x|) ^ 3 := by gcongr; exact perturbation_norm hq hq1 x
      _ = (2 / 3 : ℝ) * a ^ 3 * |x| ^ 3 := by ring
  have htarget : target = ((q / (1 - q) : ℝ) : ℂ) * linear x -
      ((q / (1 - q) ^ 2 * x ^ 2 / 2 : ℝ) : ℂ) := by
    dsimp [target, l]
    rw [hparam]
  rw [← htarget]
  have hsplit : Complex.log (scalarFactor q x) - target =
      (Complex.log (scalarFactor q x) - (w + w ^ 2 / 2)) +
        (w + w ^ 2 / 2 - target) := by ring
  rw [hsplit]
  calc
    _ ≤ ‖Complex.log (scalarFactor q x) - (w + w ^ 2 / 2)‖ +
      ‖w + w ^ 2 / 2 - target‖ := norm_add_le _ _
    _ ≤ (2 / 3 : ℝ) * a ^ 3 * |x| ^ 3 +
      (Real.exp 1 * a + a ^ 2) * |x| ^ 3 := add_le_add hlog hpoly
    _ = _ := by dsimp [a]; ring

end LineSize.Geometric
end

noncomputable section
/-! Coefficient recovery for an arbitrary absolutely convergent complex series.
The hypothesis is the summability of `‖a n‖ * q^n` at one real radius.
Termwise integration follows from a constant summable norm majorant. -/
namespace LineSize.CoefficientIntegral

open Complex Real Finset MeasureTheory PowerSeries
open Generating
open scoped Interval

def coefficientSeries (a : ℕ → ℂ) (z : ℂ) : ℂ := ∑' m : ℕ, a m*z^m

def coefficientFourierTerm (a : ℕ → ℂ) (q : ℝ) (n m : ℕ) (theta : ℝ) : ℂ :=
  a m*circlePoint q theta^m*fourierKernel n theta

theorem continuous_coefficientFourierTerm (a : ℕ → ℂ) (q : ℝ) (n m : ℕ) :
    Continuous (coefficientFourierTerm a q n m) := by
  unfold coefficientFourierTerm circlePoint fourierKernel
  fun_prop

theorem norm_coefficientFourierTerm (a : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (n m : ℕ) (theta : ℝ) :
    ‖coefficientFourierTerm a q n m theta‖=‖a m‖*q^m := by
  rw [coefficientFourierTerm,norm_mul,norm_mul,norm_pow,
    norm_circlePoint hq,norm_fourierKernel,mul_one]

theorem hasSum_circleSeries (a : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hsum : Summable (fun m : ℕ => ‖a m‖*q^m)) (theta : ℝ) :
    HasSum (fun m : ℕ => a m*circlePoint q theta^m)
      (coefficientSeries a (circlePoint q theta)) := by
  have hs : Summable (fun m : ℕ => ‖a m*circlePoint q theta^m‖) := by
    simpa only [norm_mul,norm_pow,norm_circlePoint hq] using hsum
  exact hs.of_norm.hasSum

theorem coefficientFourierTerm_eq_frequency (a : ℕ → ℂ) (q theta : ℝ)
    (n m : ℕ) :
    coefficientFourierTerm a q n m theta=(a m*(q : ℂ)^m)*frequency m n theta := by
  rw [coefficientFourierTerm,mul_assoc,circlePoint_pow_mul_kernel,← mul_assoc]

theorem integral_coefficientFourierTerm (a : ℕ → ℂ) (q : ℝ) (n m : ℕ) :
    (∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta)=
      if m=n then (2*(Real.pi : ℂ))*(a n*(q : ℂ)^n) else 0 := by
  simp_rw [coefficientFourierTerm_eq_frequency]
  rw [intervalIntegral.integral_const_mul,integral_frequency]
  by_cases hmn : m=n
  · subst m
    rw [if_pos rfl, if_pos rfl]
    ring
  · simp only [if_neg hmn,mul_zero]

theorem hasSum_integral_coefficientFourierTerm (a : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hsum : Summable (fun m : ℕ => ‖a m‖*q^m)) (n : ℕ) :
    HasSum
      (fun m : ℕ => ∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta)
      (∫ theta in -Real.pi..Real.pi,
        coefficientSeries a (circlePoint q theta)*fourierKernel n theta) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun m (_theta : ℝ) => ‖a m‖*q^m)
  · intro m
    exact (continuous_coefficientFourierTerm a q n m).aestronglyMeasurable
  · intro m
    exact Filter.Eventually.of_forall
      (fun theta _ => le_of_eq (norm_coefficientFourierTerm a hq n m theta))
  · exact Filter.Eventually.of_forall (fun _ _ => hsum)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall
      (fun theta _ => (hasSum_circleSeries a hq hsum theta).mul_right (fourierKernel n theta))

theorem integral_coefficientSeries (a : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hsum : Summable (fun m : ℕ => ‖a m‖*q^m)) (n : ℕ) :
    (∫ theta in -Real.pi..Real.pi,
      coefficientSeries a (circlePoint q theta)*fourierKernel n theta)=
        (2*(Real.pi : ℂ))*(a n*(q : ℂ)^n) := by
  have hoff : ∀ m ∉ ({n} : Finset ℕ),
      (∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta)=0 := by
    intro m hm
    rw [integral_coefficientFourierTerm,
      if_neg (by simpa only [mem_singleton] using hm)]
  have hfinite : HasSum
      (fun m : ℕ => ∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta)
      ((2*(Real.pi : ℂ))*(a n*(q : ℂ)^n)) := by
    have h : HasSum
        (fun m : ℕ => ∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta)
        (∑ m ∈ ({n} : Finset ℕ),
          ∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n m theta) :=
      hasSum_sum_of_ne_finset_zero hoff
    have hself : (∫ theta in -Real.pi..Real.pi, coefficientFourierTerm a q n n theta)=
        (2*(Real.pi : ℂ))*(a n*(q : ℂ)^n) := by
      rw [integral_coefficientFourierTerm,if_pos rfl]
    rw [sum_singleton,hself] at h
    exact h
  exact (hasSum_integral_coefficientFourierTerm a hq hsum n).unique hfinite

theorem coefficientSeries_fourier (a : ℕ → ℂ) {q : ℝ} (hq : 0 ≤ q)
    (hsum : Summable (fun m : ℕ => ‖a m‖*q^m)) (n : ℕ) :
    a n*(q : ℂ)^n=(1/(2*(Real.pi : ℂ)))*
      ∫ theta in -Real.pi..Real.pi,
        coefficientSeries a (circlePoint q theta)*fourierKernel n theta := by
  have hpi : 2*(Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  rw [integral_coefficientSeries a hq hsum n,one_div,inv_mul_cancel_left₀ hpi]

def powerSeriesValue (f : PowerSeries ℚ) (z : ℂ) : ℂ :=
  coefficientSeries (fun m : ℕ => Rat.castHom ℂ (coeff m f)) z

theorem powerSeriesValue_eq {f : PowerSeries ℚ} {z value : ℂ}
    (hf : HasSeriesValue f z value) : powerSeriesValue f z=value := by
  simpa only [powerSeriesValue,coefficientSeries,seriesTerm] using hf.hasSum.tsum_eq

theorem summable_radius_of_hasSeriesValue {f : PowerSeries ℚ} {q : ℝ} {value : ℂ}
    (hq : 0 ≤ q) (hf : HasSeriesValue f (q : ℂ) value) :
    Summable (fun m : ℕ => ‖Rat.castHom ℂ (coeff m f)‖*q^m) := by
  simpa only [seriesTerm,norm_mul,norm_pow,Complex.norm_of_nonneg hq] using hf.summable_norm

theorem powerSeries_integral {f : PowerSeries ℚ} {q : ℝ} {value : ℂ}
    (hq : 0 ≤ q) (hf : HasSeriesValue f (q : ℂ) value) (n : ℕ) :
    (∫ theta in -Real.pi..Real.pi,
      powerSeriesValue f (circlePoint q theta)*fourierKernel n theta)=
        (2*(Real.pi : ℂ))*(Rat.castHom ℂ (coeff n f)*(q : ℂ)^n) := by
  exact integral_coefficientSeries (fun m : ℕ => Rat.castHom ℂ (coeff m f)) hq
    (summable_radius_of_hasSeriesValue hq hf) n

theorem powerSeries_coefficient_integral {f : PowerSeries ℚ} {q : ℝ} {value : ℂ}
    (hq : 0 ≤ q) (hf : HasSeriesValue f (q : ℂ) value) (n : ℕ) :
    Rat.castHom ℂ (coeff n f)*(q : ℂ)^n=(1/(2*(Real.pi : ℂ)))*
      ∫ theta in -Real.pi..Real.pi,
        powerSeriesValue f (circlePoint q theta)*fourierKernel n theta := by
  exact coefficientSeries_fourier (fun m : ℕ => Rat.castHom ℂ (coeff m f)) hq
    (summable_radius_of_hasSeriesValue hq hf) n

end LineSize.CoefficientIntegral
end

noncomputable section
/-!
# Limits of scaled sums on shifted lattices

The convergence statements keep the coefficient limits explicit.  A shrinking
cell width and an origin tending to negative infinity do not, by themselves,
imply convergence of an arbitrary family of coefficient sequences.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace LineSize.Lattice

theorem leftEndpoint_tendsto {ι : Type*} {l : Filter ι} {h c : ι → ℝ}
    (hh : ∀ᶠ i in l, 0 < h i) (hlim : Tendsto h l (𝓝 0))
    (clim : Tendsto c l atBot) (x : ℝ) :
    Tendsto (fun i => leftEndpoint (h i) (c i) x) l (𝓝 x) := by
  have hc : ∀ᶠ i in l, c i ≤ x := (tendsto_atBot.1 clim) x
  have hlo : ∀ᶠ i in l, 0 ≤ x-leftEndpoint (h i) (c i) x := by
    filter_upwards [hh, hc] with i hi hci
    exact sub_nonneg.mpr (leftEndpoint_bounds hi hci).1
  have hhi : ∀ᶠ i in l, x-leftEndpoint (h i) (c i) x ≤ h i := by
    filter_upwards [hh, hc] with i hi hci
    linarith [(leftEndpoint_bounds hi hci).2]
  have hdiff : Tendsto (fun i => x-leftEndpoint (h i) (c i) x) l (𝓝 0) :=
    squeeze_zero' hlo hhi hlim
  have ht : Tendsto (fun i => x-(x-leftEndpoint (h i) (c i) x)) l (𝓝 (x-0)) :=
    tendsto_const_nhds.sub hdiff
  simpa only [sub_sub_cancel, sub_zero] using ht

theorem step_tendsto_of_grid_values {ι : Type*} {l : Filter ι} {h c : ι → ℝ}
    {A : ι → ℕ → ℂ} {x : ℝ} {z : ℂ} (clim : Tendsto c l atBot)
    (hA : Tendsto (fun i => A i ⌊(x-c i)/h i⌋₊) l (𝓝 z)) :
    Tendsto (fun i => step (h i) (c i) (A i) x) l (𝓝 z) := by
  apply Tendsto.congr' ?_ hA
  filter_upwards [(tendsto_atBot.1 clim) x] with i hci
  simp only [step, not_lt.mpr hci, ite_false]

theorem scaled_tsum_tendsto_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h c : ι → ℝ} {A : ι → ℕ → ℂ} {f : ℝ → ℂ}
    (hh : ∀ᶠ i in l, 0 < h i)
    (hA : ∀ᶠ i in l, Summable (fun r : ℕ => ‖A i r‖)) (bound : ℝ → ℝ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x : ℝ, ‖step (h i) (c i) (A i) x‖ ≤ bound x)
    (hboundInt : Integrable bound)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun i => step (h i) (c i) (A i) x) l (𝓝 (f x))) :
    Tendsto (fun i => (h i : ℂ) * ∑' r : ℕ, A i r) l (𝓝 (∫ x : ℝ, f x)) := by
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (step (h i) (c i) (A i)) :=
    Eventually.of_forall (fun i => (measurable_step (h i) (c i) (A i)).aestronglyMeasurable)
  have ht := tendsto_integral_filter_of_dominated_convergence bound hm hbound hboundInt hlim
  apply Tendsto.congr' ?_ ht
  filter_upwards [hh, hA] with i hi hAi
  exact integral_step hi (A i) hAi

theorem scaled_tsum_tendsto_of_gaussian_bound {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h c : ι → ℝ} {A : ι → ℕ → ℂ} {f : ℝ → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hh : ∀ᶠ i in l, 0 < h i ∧ h i ≤ 1)
    (hA : ∀ᶠ i in l, ∀ r : ℕ, ‖A i r‖ ≤
      C * (1+|c i+h i*(r:ℝ)|) * Real.exp (-(c i+h i*(r:ℝ))^2))
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun i => step (h i) (c i) (A i) x) l (𝓝 (f x))) :
    Tendsto (fun i => (h i : ℂ) * ∑' r : ℕ, A i r) l (𝓝 (∫ x : ℝ, f x)) := by
  apply scaled_tsum_tendsto_of_dominated (hh.mono (fun _ hi => hi.1))
    (bound := gaussianEnvelope C)
  · filter_upwards [hh, hA] with i hi hAi
    exact summable_norm_of_gaussian_bound hi.1 hi.2 hC (A i) hAi
  · filter_upwards [hh, hA] with i hi hAi
    exact ae_of_all _ (step_norm_le_gaussianEnvelope hi.1 hi.2 hC (A i) hAi)
  · exact integrable_gaussianEnvelope C
  · exact hlim

theorem shifted_lattice_gaussian_limit {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {h c : ι → ℝ} {A : ι → ℕ → ℂ} {f : ℝ → ℂ}
    {C : ℝ} (hC : 0 ≤ C) (hh : ∀ᶠ i in l, 0 < h i)
    (hlim : Tendsto h l (𝓝 0)) (clim : Tendsto c l atBot)
    (hA : ∀ᶠ i in l, ∀ r : ℕ, ‖A i r‖ ≤
      C * (1+|c i+h i*(r:ℝ)|) * Real.exp (-(c i+h i*(r:ℝ))^2))
    (hgrid : ∀ᵐ x : ℝ,
      Tendsto (fun i => A i ⌊(x-c i)/h i⌋₊) l (𝓝 (f x))) :
    Tendsto (fun i => (h i : ℂ) * ∑' r : ℕ, A i r) l (𝓝 (∫ x : ℝ, f x)) := by
  apply scaled_tsum_tendsto_of_gaussian_bound hC (hA := hA)
  · have hs : ∀ᶠ i in l, h i < 1 :=
      hlim.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hh, hs] with i hi hsi
    exact ⟨hi, hsi.le⟩
  · filter_upwards [hgrid] with x hx
    exact step_tendsto_of_grid_values clim hx

end LineSize.Lattice
end

noncomputable section
/-!
# Reserving half of the lattice Gaussian

The slower Gaussian leaves a factor available for Fourier
domination in the short-core region.
-/


open Set MeasureTheory
open scoped Topology

namespace LineSize.Lattice

def halfGaussianEnvelope (C x : ℝ) : ℝ :=
  4 * C * Real.exp (1/2) * Real.exp (-x^2/8)

theorem abs_le_two_exp_eighth_sq (x : ℝ) : |x| ≤ 2 * Real.exp (x^2/8) := by
  calc
    |x| ≤ 2 * (x^2/8+1) := by nlinarith [sq_nonneg (|x|-2), sq_abs x]
    _ ≤ 2 * Real.exp (x^2/8) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by norm_num)

theorem half_gaussian_shift_bound {x y : ℝ} (hxy : |x-y| ≤ 1) :
    (1+|y|) * Real.exp (-y^2/2) ≤
      4 * Real.exp (1/2) * Real.exp (-x^2/8) := by
  have hdiff : (x-y)^2 ≤ 1 := by
    have hs := pow_le_pow_left₀ (abs_nonneg (x-y)) hxy 2
    simpa only [sq_abs, one_pow] using hs
  have hsq : x^2/2-1 ≤ y^2 := by
    nlinarith [sq_nonneg (y-(x-y))]
  have hyabs : |y| ≤ |x|+1 := by
    calc
      |y| = |x-(x-y)| := by congr 1; ring
      _ ≤ |x|+|x-y| := abs_sub _ _
      _ ≤ |x|+1 := add_le_add (le_refl |x|) hxy
  have hexp : 1 ≤ Real.exp (x^2/8) := by
    have hs : 0 ≤ x^2/8 := by positivity
    linarith [Real.add_one_le_exp (x^2/8)]
  have hlinear : 1+|y| ≤ 4 * Real.exp (x^2/8) := by
    linarith [abs_le_two_exp_eighth_sq x]
  have hexpY : Real.exp (-y^2/2) ≤ Real.exp (1/2-x^2/4) :=
    Real.exp_le_exp.mpr (by linarith)
  calc
    (1+|y|) * Real.exp (-y^2/2) ≤
        (4 * Real.exp (x^2/8)) * Real.exp (1/2-x^2/4) :=
      mul_le_mul hlinear hexpY (Real.exp_pos _).le (by positivity)
    _ = 4 * Real.exp (x^2/8 + (1/2-x^2/4)) := by
      rw [Real.exp_add]
      ring
    _ = 4 * Real.exp (1/2) * Real.exp (-x^2/8) := by
      have he : x^2/8 + (1/2-x^2/4) = 1/2 + (-x^2/8) := by ring
      rw [he, Real.exp_add]
      ring

theorem halfGaussianEnvelope_nonneg {C : ℝ} (hC : 0 ≤ C) (x : ℝ) :
    0 ≤ halfGaussianEnvelope C x := by
  unfold halfGaussianEnvelope
  positivity

theorem integrable_halfGaussianEnvelope (C : ℝ) : Integrable (halfGaussianEnvelope C) := by
  have hi := (integrable_exp_neg_mul_sq (b := (1/8 : ℝ)) (by norm_num)).const_mul
    (4 * C * Real.exp (1/2))
  convert hi using 1
  funext x
  unfold halfGaussianEnvelope
  congr 2
  ring

theorem step_norm_le_halfGaussianEnvelope {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2/2)) (x : ℝ) :
    ‖step h c A x‖ ≤ halfGaussianEnvelope C x := by
  by_cases hx : x < c
  · rw [step_eq_zero_of_lt A hx, norm_zero]
    exact halfGaussianEnvelope_nonneg hC x
  · let n := ⌊(x-c)/h⌋₊
    let y := leftEndpoint h c x
    have hb := leftEndpoint_bounds hh (le_of_not_gt hx)
    have hxy : |x-y| ≤ 1 := by
      rw [abs_of_nonneg (by dsimp [y]; linarith [hb.1])]
      dsimp [y]
      linarith [hb.2]
    calc
      ‖step h c A x‖ = ‖A n‖ := by simp only [step, hx, ite_false, n]
      _ ≤ C * (1+|y|) * Real.exp (-y^2/2) := hA n
      _ = C * ((1+|y|) * Real.exp (-y^2/2)) := by ring
      _ ≤ C * (4 * Real.exp (1/2) * Real.exp (-x^2/8)) :=
        mul_le_mul_of_nonneg_left (half_gaussian_shift_bound hxy) hC
      _ = halfGaussianEnvelope C x := by unfold halfGaussianEnvelope; ring

theorem integrable_step_of_half_gaussian_bound {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2/2)) :
    Integrable (step h c A) := by
  apply (integrable_halfGaussianEnvelope C).mono' (measurable_step h c A).aestronglyMeasurable
  exact ae_of_all _ (step_norm_le_halfGaussianEnvelope hh hh1 hC A hA)

theorem summable_norm_of_half_gaussian_bound {h c C : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (hC : 0 ≤ C) (A : ℕ → ℂ)
    (hA : ∀ r : ℕ, ‖A r‖ ≤
      C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2/2)) :
    Summable (fun r : ℕ => ‖A r‖) :=
  summable_norm_of_integrable_step hh A
    (integrable_step_of_half_gaussian_bound hh hh1 hC A hA)

end LineSize.Lattice
end

section
/-! The literal saddle-profile functions for the line-size asymptotic.
The logarithmic term has a singularity at zero. -/
namespace LineSize.Profile

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def f (x : ℝ) : ℝ := -Real.log (1-Real.exp (-x))
noncomputable def u0 : ℝ := Real.log 2
noncomputable def A : ℝ := Real.pi^2/12+(Real.log 2)^2/2
noncomputable def I (u : ℝ) : ℝ := ∫ x in 0..u, f x
noncomputable def Phi (u : ℝ) : ℝ := u*Real.log 2-u^2+I u
noncomputable def meanKernel (x : ℝ) : ℝ := x/(Real.exp x-1)
noncomputable def varianceKernel (x : ℝ) : ℝ :=
  x^2*Real.exp x/(Real.exp x-1)^2
noncomputable def M (u : ℝ) : ℝ := u^2+∫ x in 0..u, meanKernel x
noncomputable def V (u : ℝ) : ℝ := ∫ x in 0..u, varianceKernel x
noncomputable def PhiPrime (u : ℝ) : ℝ := Real.log 2-2*u+f u

theorem u0_pos : 0<u0 := Real.log_pos (by norm_num)

theorem exp_u0 : Real.exp u0=2 := Real.exp_log (by norm_num)

theorem exp_neg_u0 : Real.exp (-u0)=1/2 := by
  rw [Real.exp_neg,exp_u0]
  norm_num

theorem exp_sub_one_pos {x : ℝ} (hx : 0<x) : 0<Real.exp x-1 :=
  RectangleEuler.exp_sub_one_pos hx

theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0<x) : 0<1-Real.exp (-x) := by
  have h := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  linarith

@[simp] theorem f_zero : f 0=0 := by simp [f]
@[simp] theorem I_zero : I 0=0 := by simp [I]
@[simp] theorem Phi_zero : Phi 0=0 := by simp [Phi]
@[simp] theorem M_zero : M 0=0 := by simp [M]
@[simp] theorem V_zero : V 0=0 := by simp [V]

theorem f_pos {x : ℝ} (hx : 0<x) : 0<f x := by
  unfold f
  have h := Real.log_neg (one_sub_exp_neg_pos hx)
    (by linarith [Real.exp_pos (-x)] : 1-Real.exp (-x)<1)
  linarith

theorem f_involution {x : ℝ} (hx : 0<x) : f (f x)=x := by
  have he : Real.exp (-f x)=1-Real.exp (-x) := by
    simp only [f,neg_neg,Real.exp_log (one_sub_exp_neg_pos hx)]
  rw [f,he]
  simp only [sub_sub_cancel,Real.log_exp,neg_neg]

theorem f_u0 : f u0=u0 := by
  rw [f,exp_neg_u0]
  norm_num only [show (1:ℝ)-1/2=1/2 by norm_num]
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one]
  simp [u0]

theorem hasDerivAt_f {x : ℝ} (hx : 0<x) :
    HasDerivAt f (-(1/(Real.exp x-1))) x := by
  have h := (((hasDerivAt_id x).neg.exp).const_sub 1).log
    (ne_of_gt (one_sub_exp_neg_pos hx))
  convert h.neg using 1 <;> try rfl
  simp only [Pi.neg_apply,id_eq,mul_neg_one,neg_neg]
  have he : Real.exp x≠0 := ne_of_gt (Real.exp_pos x)
  have hd : Real.exp x-1≠0 := ne_of_gt (exp_sub_one_pos hx)
  rw [Real.exp_neg]
  field_simp

theorem continuousAt_f {x : ℝ} (hx : 0<x) : ContinuousAt f x :=
  (hasDerivAt_f hx).continuousAt

theorem continuousOn_f : ContinuousOn f (Ioi 0) :=
  fun _ hx => (continuousAt_f hx).continuousWithinAt

theorem measurable_f : Measurable f := by
  unfold f
  fun_prop

theorem f_strictAntiOn : StrictAntiOn f (Ioi 0) := by
  intro x hx y hy hxy
  have harg : 1-Real.exp (-x)<1-Real.exp (-y) := by
    have h := Real.exp_lt_exp.mpr (neg_lt_neg hxy)
    linarith
  have hlog := Real.log_lt_log (one_sub_exp_neg_pos hx) harg
  unfold f
  linarith

theorem f_le_geom {x : ℝ} (hx : 0<x) :
    f x≤ Real.exp (-x)/(1-Real.exp (-x)) := by
  have hp := one_sub_exp_neg_pos hx
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  calc
    f x≤(1-Real.exp (-x))⁻¹-1 := h
    _=Real.exp (-x)/(1-Real.exp (-x)) := by field_simp; ring

theorem f_le_two_exp {x : ℝ} (hx : u0≤ x) : f x≤2*Real.exp (-x) := by
  have hx0 : 0<x := u0_pos.trans_le hx
  have he : Real.exp (-x)≤1/2 := by
    calc
      _≤ Real.exp (-u0) := Real.exp_le_exp.mpr (neg_le_neg hx)
      _=1/2 := exp_neg_u0
  have hp := one_sub_exp_neg_pos hx0
  apply (f_le_geom hx0).trans
  apply (div_le_iff₀ hp).2
  nlinarith [Real.exp_pos (-x)]

theorem tendsto_f_atTop : Tendsto f atTop (𝓝 0) := by
  have harg : Tendsto (fun x : ℝ => 1-Real.exp (-x)) atTop (𝓝 1) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_sub 1
  have h := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp harg
  change Tendsto (fun x : ℝ => -Real.log (1-Real.exp (-x))) atTop (𝓝 0)
  simpa only [Real.log_one,neg_zero,Function.comp_def] using h.neg

theorem tendsto_mul_f_atTop : Tendsto (fun x : ℝ => x*f x) atTop (𝓝 0) := by
  have hbound : Tendsto (fun x : ℝ => 2*(x*Real.exp (-x))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2
  apply squeeze_zero' _ _ hbound
  · filter_upwards [eventually_ge_atTop u0] with x hx
    exact mul_nonneg (u0_pos.trans_le hx).le (f_pos (u0_pos.trans_le hx)).le
  · filter_upwards [eventually_ge_atTop u0] with x hx
    have h := mul_le_mul_of_nonneg_left (f_le_two_exp hx) (u0_pos.trans_le hx).le
    nlinarith

theorem meanKernel_nonneg {x : ℝ} (hx : 0≤ x) : 0≤ meanKernel x := by
  exact div_nonneg hx (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx))

theorem meanKernel_le_one {x : ℝ} (hx : 0≤ x) : meanKernel x≤1 := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [meanKernel]
  · apply (div_le_iff₀ (exp_sub_one_pos hx)).2
    linarith [Real.add_one_le_exp x]

theorem varianceKernel_eq (x : ℝ) :
    varianceKernel x=(meanKernel x)^2*Real.exp x := by
  simp only [varianceKernel,meanKernel,div_pow]
  ring

theorem varianceKernel_nonneg (x : ℝ) : 0≤ varianceKernel x := by
  rw [varianceKernel_eq]
  positivity

theorem varianceKernel_pos {x : ℝ} (hx : 0<x) : 0<varianceKernel x := by
  unfold varianceKernel
  exact div_pos (mul_pos (sq_pos_of_pos hx) (Real.exp_pos x))
    (sq_pos_of_pos (exp_sub_one_pos hx))

theorem varianceKernel_le_exp {x u : ℝ} (hx : 0≤ x) (hxu : x≤ u) :
    varianceKernel x≤ Real.exp u := by
  have hm0 := meanKernel_nonneg hx
  have hm1 := meanKernel_le_one hx
  have hm2 : meanKernel x^2≤1 := by nlinarith
  rw [varianceKernel_eq]
  calc
    _≤1*Real.exp x := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos x).le
    _≤ Real.exp u := by simpa using Real.exp_le_exp.mpr hxu

theorem continuousAt_meanKernel {x : ℝ} (hx : 0<x) : ContinuousAt meanKernel x := by
  exact continuousAt_id.div (Real.continuous_exp.continuousAt.sub continuousAt_const)
    (ne_of_gt (exp_sub_one_pos hx))

theorem continuousAt_varianceKernel {x : ℝ} (hx : 0<x) :
    ContinuousAt varianceKernel x := by
  rw [show varianceKernel=(fun y => meanKernel y^2*Real.exp y) from
    funext varianceKernel_eq]
  exact ((continuousAt_meanKernel hx).pow 2).mul Real.continuous_exp.continuousAt

theorem measurable_meanKernel : Measurable meanKernel := by
  unfold meanKernel
  fun_prop

theorem measurable_varianceKernel : Measurable varianceKernel := by
  unfold varianceKernel
  fun_prop

end LineSize.Profile
end

noncomputable section
/-! The cumulative tuple count and exact-cost count have the formal
power-series relation `G=(1-X)F`. All coefficients count finite sets. -/
namespace LineSize

open Finset

def exactSizes (n : ℕ) : Finset (Finset ℕ) :=
  (feasibleSizes n).filter (fun S => tupleCost S=n)

def exactCount (n : ℕ) : ℕ := (exactSizes n).card

@[simp] theorem mem_exactSizes (n : ℕ) (S : Finset ℕ) :
    S ∈ exactSizes n ↔ (∀ s ∈ S, 3 ≤ s) ∧ tupleCost S=n := by
  simp only [exactSizes,mem_filter,mem_feasibleSizes]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hpos,heq⟩
    exact ⟨⟨hpos,heq.le⟩,heq⟩

theorem tupleCost_fiber (n m : ℕ) (hm : m ≤ n) :
    (feasibleSizes n).filter (fun S => tupleCost S=m)=exactSizes m := by
  ext S
  simp only [mem_filter,mem_feasibleSizes,mem_exactSizes]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hpos,heq⟩
    exact ⟨⟨hpos,heq.le.trans hm⟩,heq⟩

theorem tupleCount_eq_sum_exactCount (n : ℕ) :
    tupleCount n=∑ m ∈ range (n+1), exactCount m := by
  have hmap : Set.MapsTo tupleCost (↑(feasibleSizes n) : Set (Finset ℕ))
      (↑(range (n+1)) : Set ℕ) := by
    intro S hS
    have hcost := ((mem_feasibleSizes n S).mp hS).2
    exact mem_range.mpr (by omega)
  have hcard := card_eq_sum_card_fiberwise hmap
  unfold tupleCount
  rw [hcard]
  apply sum_congr rfl
  intro m hm
  rw [tupleCost_fiber n m (by have := mem_range.mp hm; omega)]
  rfl

theorem tupleCount_succ (n : ℕ) : exactCount (n+1)+tupleCount n=tupleCount (n+1) := by
  rw [tupleCount_eq_sum_exactCount n,tupleCount_eq_sum_exactCount (n+1),
    sum_range_succ exactCount (n+1)]
  exact Nat.add_comm _ _

@[simp] theorem exactSizes_zero : exactSizes 0={∅} := by
  simp [exactSizes,feasibleSizes_of_lt_three 0 (by omega)]

@[simp] theorem exactCount_zero : exactCount 0=1 := by
  simp [exactCount]

theorem exactSizes_eq_empty_of_pos_lt_three (n : ℕ) (hpos : 0 < n) (hsmall : n < 3) :
    exactSizes n=∅ := by
  simp [exactSizes,feasibleSizes_of_lt_three n hsmall,show ¬(0=n) by omega]

theorem exactCount_eq_zero_of_pos_lt_three (n : ℕ) (hpos : 0 < n) (hsmall : n < 3) :
    exactCount n=0 := by
  rw [exactCount,exactSizes_eq_empty_of_pos_lt_three n hpos hsmall,card_empty]

def tupleCostSeries : PowerSeries ℚ := PowerSeries.mk (fun n => (exactCount n : ℚ))

def tupleCountSeries : PowerSeries ℚ := PowerSeries.mk (fun n => (tupleCount n : ℚ))

@[simp] theorem coeff_tupleCostSeries (n : ℕ) :
    PowerSeries.coeff n tupleCostSeries=(exactCount n : ℚ) := by
  simp [tupleCostSeries]

@[simp] theorem coeff_tupleCountSeries (n : ℕ) :
    PowerSeries.coeff n tupleCountSeries=(tupleCount n : ℚ) := by
  simp [tupleCountSeries]

theorem one_sub_X_mul_tupleCountSeries :
    (1-PowerSeries.X)*tupleCountSeries=tupleCostSeries := by
  ext n
  rw [sub_mul,one_mul,map_sub,coeff_tupleCountSeries,coeff_tupleCostSeries]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul,coeff_tupleCountSeries]
    symm
    apply (eq_sub_iff_add_eq).mpr
    have hcast := congrArg (fun k : ℕ => (k : ℚ)) (tupleCount_succ n)
    simpa only [Nat.cast_add] using hcast

end LineSize
end

noncomputable section
/-! Extract the unique positive core and finite tail from a canonical tuple. -/
namespace LineSize

open Finset

def tupleCoreLength (S : Finset ℕ) : ℕ := by
  classical
  exact Nat.find (exists_core_length (tupleAt S) S.card (tupleAt_decreasing S))

theorem tupleCoreLength_spec (S : Finset ℕ) :
    IsCoreLength (tupleAt S) S.card (tupleCoreLength S) := by
  classical
  exact Nat.find_spec (exists_core_length (tupleAt S) S.card (tupleAt_decreasing S))

theorem tupleCoreLength_le_card (S : Finset ℕ) : tupleCoreLength S ≤ S.card :=
  (tupleCoreLength_spec S).1

theorem tupleCoreLength_eq (S : Finset ℕ) (r : ℕ)
    (hr : IsCoreLength (tupleAt S) S.card r) : tupleCoreLength S=r :=
  core_length_unique (tupleAt S) S.card (tupleCoreLength S) r (tupleCoreLength_spec S) hr

theorem tupleCoreLength_zero_iff (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s) :
    tupleCoreLength S=0 ↔ S=∅ := by
  constructor
  · intro hr
    apply eq_empty_iff_forall_notMem.mpr
    intro s hs
    have hcard : 0 < S.card := card_pos.mpr ⟨s,hs⟩
    have hlo := tupleAt_ge_three S hS 0 hcard
    have hhi := (tupleCoreLength_spec S).2.2 0 (by omega) hcard
    omega
  · rintro rfl
    have hbound := tupleCoreLength_le_card ∅
    simpa only [card_empty,Nat.le_zero] using hbound

theorem tuple_card_eq_small_core (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s)
    (hr : tupleCoreLength S ≤ 2) : S.card=tupleCoreLength S := by
  have hbound := tupleCoreLength_le_card S
  by_contra hne
  have hlt : tupleCoreLength S < S.card := by omega
  have hlo := tupleAt_ge_three S hS (tupleCoreLength S) hlt
  have hhi := tail_size_le_core_length (tupleAt S) S.card (tupleCoreLength S)
    (tupleAt_decreasing S) (tupleCoreLength_spec S) (tupleCoreLength S) le_rfl hlt
  omega

def tupleCoreVector (S : Finset ℕ) : CoreGaps.CoreVector (tupleCoreLength S) :=
  ⟨fun i => tupleAt S i.val-i.val,by
    have hcore := CoreGaps.positive_core_of_sequence (tupleAt S) S.card
      (tupleCoreLength S) (tupleAt_decreasing S) (tupleCoreLength_spec S)
    constructor
    · intro i hi
      rw [CoreGaps.extend_lt _ _ i hi]
      exact hcore.1 i hi
    · intro i hi
      rw [CoreGaps.extend_lt _ _ (i+1) hi,CoreGaps.extend_lt _ _ i (by omega)]
      exact hcore.2 i hi⟩

theorem tupleCoreVector_extend (S : Finset ℕ) :
    CoreGaps.extend (tupleCoreLength S) (tupleCoreVector S).1=(fun i => tupleAt S i-i) := by
  funext i
  by_cases hi : i < tupleCoreLength S
  · exact CoreGaps.extend_lt _ _ i hi
  · rw [CoreGaps.extend_ge _ _ i (by omega)]
    by_cases hik : i < S.card
    · exact (Nat.sub_eq_zero_of_le ((tupleCoreLength_spec S).2.2 i (by omega) hik)).symm
    · rw [tupleAt_eq_zero_of_ge S i (by omega),Nat.zero_sub]

def tupleRawGaps (S : Finset ℕ) : Fin (tupleCoreLength S) → ℕ :=
  CoreGaps.coreEquiv (tupleCoreLength S) (tupleCoreVector S)

theorem tupleCost_eq_rawGapWeight (S : Finset ℕ) :
    tupleCost S=(tupleCoreLength S)^2+
      ∑ j : Fin (tupleCoreLength S), (j.val+1)*tupleRawGaps S j := by
  calc
    tupleCost S = ∑ i : Fin (tupleCoreLength S), (tupleCoreVector S).1 i := by
      unfold tupleCost
      rw [pointCost_eq_core (tupleAt S) S.card (tupleCoreLength S) (tupleCoreLength_spec S)]
      exact (Fin.sum_univ_eq_sum_range (fun i => tupleAt S i-i) (tupleCoreLength S)).symm
    _ = _ := CoreGaps.coreEquiv_weight (tupleCoreLength S) (tupleCoreVector S)

theorem tupleCoreLength_sq_le_cost (S : Finset ℕ) :
    (tupleCoreLength S)^2 ≤ tupleCost S := by
  rw [tupleCost_eq_rawGapWeight]
  omega

theorem tupleCoreLength_le_cost (S : Finset ℕ) : tupleCoreLength S ≤ tupleCost S := by
  have hsq : tupleCoreLength S ≤ (tupleCoreLength S)^2 := by
    simpa only [pow_two] using Nat.le_mul_self (tupleCoreLength S)
  exact hsq.trans (tupleCoreLength_sq_le_cost S)

def tupleCoreSizes (S : Finset ℕ) : Finset ℕ :=
  (range (tupleCoreLength S)).image (tupleAt S)

def tupleTail (S : Finset ℕ) : Finset ℕ :=
  ((range S.card).filter (fun i => tupleCoreLength S ≤ i)).image (tupleAt S)

theorem mem_tupleCoreSizes (S : Finset ℕ) (s : ℕ) :
    s ∈ tupleCoreSizes S ↔ ∃ i < tupleCoreLength S, tupleAt S i=s := by
  simp only [tupleCoreSizes,mem_image,mem_range]

theorem mem_tupleTail (S : Finset ℕ) (s : ℕ) :
    s ∈ tupleTail S ↔ ∃ i, tupleCoreLength S ≤ i ∧ i < S.card ∧ tupleAt S i=s := by
  simp only [tupleTail,mem_image,mem_filter,mem_range]
  constructor
  · rintro ⟨i,⟨hik,hri⟩,heq⟩
    exact ⟨i,hri,hik,heq⟩
  · rintro ⟨i,hri,hik,heq⟩
    exact ⟨i,⟨hik,hri⟩,heq⟩

theorem tupleCoreSizes_subset (S : Finset ℕ) : tupleCoreSizes S ⊆ S := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := (mem_tupleCoreSizes S s).mp hs
  exact tupleAt_mem S i (lt_of_lt_of_le hi (tupleCoreLength_le_card S))

theorem tupleTail_subset (S : Finset ℕ) : tupleTail S ⊆ S := by
  intro s hs
  obtain ⟨i,_,hi,rfl⟩ := (mem_tupleTail S s).mp hs
  exact tupleAt_mem S i hi

theorem tupleCoreSizes_union_tail (S : Finset ℕ) : tupleCoreSizes S ∪ tupleTail S=S := by
  apply subset_antisymm
  · exact union_subset (tupleCoreSizes_subset S) (tupleTail_subset S)
  · intro s hs
    obtain ⟨i,hi,heq⟩ := (mem_iff_tupleAt S s).mp hs
    by_cases hir : i < tupleCoreLength S
    · exact mem_union.mpr (Or.inl ((mem_tupleCoreSizes S s).mpr ⟨i,hir,heq⟩))
    · exact mem_union.mpr (Or.inr ((mem_tupleTail S s).mpr ⟨i,by omega,hi,heq⟩))

theorem tupleCoreSizes_disjoint_tail (S : Finset ℕ) :
    Disjoint (tupleCoreSizes S) (tupleTail S) := by
  apply disjoint_left.mpr
  intro s hcore htail
  obtain ⟨i,hi,hei⟩ := (mem_tupleCoreSizes S s).mp hcore
  obtain ⟨j,hrj,hjk,hej⟩ := (mem_tupleTail S s).mp htail
  have hlt := tupleAt_decreasing S i j (by omega) hjk
  omega

theorem tupleCoreSizes_card (S : Finset ℕ) : (tupleCoreSizes S).card=tupleCoreLength S := by
  have hinj : Set.InjOn (tupleAt S) (↑(range (tupleCoreLength S)) : Set ℕ) := by
    intro i hi j hj heq
    exact tupleAt_injective S i j
      (lt_of_lt_of_le (mem_range.mp hi) (tupleCoreLength_le_card S))
      (lt_of_lt_of_le (mem_range.mp hj) (tupleCoreLength_le_card S)) heq
  rw [tupleCoreSizes,card_image_of_injOn hinj,card_range]

theorem tupleTail_card (S : Finset ℕ) : (tupleTail S).card=S.card-tupleCoreLength S := by
  have hcard := card_union_of_disjoint (tupleCoreSizes_disjoint_tail S)
  rw [tupleCoreSizes_union_tail,tupleCoreSizes_card] at hcard
  omega

theorem tupleTail_le_coreLength (S : Finset ℕ) (s : ℕ) (hs : s ∈ tupleTail S) :
    s ≤ tupleCoreLength S := by
  obtain ⟨i,hri,hi,rfl⟩ := (mem_tupleTail S s).mp hs
  exact tail_size_le_core_length (tupleAt S) S.card (tupleCoreLength S)
    (tupleAt_decreasing S) (tupleCoreLength_spec S) i hri hi

theorem tupleCoreSizes_ge_coreLength (S : Finset ℕ) (s : ℕ) (hs : s ∈ tupleCoreSizes S) :
    tupleCoreLength S ≤ s := by
  obtain ⟨i,hi,rfl⟩ := (mem_tupleCoreSizes S s).mp hs
  have hsize := core_size_lower (tupleAt S) S.card (tupleCoreLength S)
    (tupleAt_decreasing S) (tupleCoreLength_spec S) i hi
  omega

theorem tupleTail_lt_coreSizes (S : Finset ℕ) (s t : ℕ)
    (hs : s ∈ tupleTail S) (ht : t ∈ tupleCoreSizes S) : s < t := by
  obtain ⟨i,hri,hi,rfl⟩ := (mem_tupleTail S s).mp hs
  obtain ⟨j,hj,rfl⟩ := (mem_tupleCoreSizes S t).mp ht
  exact tupleAt_decreasing S j i (by omega) hi

def tupleSmallTail (S : Finset ℕ) : Finset ℕ := (tupleTail S).erase (tupleCoreLength S)

def tupleTailBit (S : Finset ℕ) : ℕ := if tupleCoreLength S ∈ tupleTail S then 1 else 0

theorem tupleTailBit_le_one (S : Finset ℕ) : tupleTailBit S ≤ 1 := by
  unfold tupleTailBit
  split <;> omega

theorem tupleSmallTail_subset (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s) :
    tupleSmallTail S ⊆ Ico 3 (tupleCoreLength S) := by
  intro s hs
  obtain ⟨hne,htail⟩ := mem_erase.mp hs
  have hlo := hS s (tupleTail_subset S htail)
  have hhi := tupleTail_le_coreLength S s htail
  exact mem_Ico.mpr ⟨hlo,by omega⟩

theorem tupleTail_reconstruct (S : Finset ℕ) :
    tupleTail S=if tupleTailBit S=1 then
      insert (tupleCoreLength S) (tupleSmallTail S) else tupleSmallTail S := by
  by_cases h : tupleCoreLength S ∈ tupleTail S <;> simp [tupleTailBit,tupleSmallTail,h]

def tupleGapAt (S : Finset ℕ) (i : ℕ) : ℕ :=
  CoreGaps.gaps (tupleCoreLength S) (fun j => tupleAt S j-j) i

theorem tupleRawGaps_apply (S : Finset ℕ) (i : Fin (tupleCoreLength S)) :
    tupleRawGaps S i=tupleGapAt S i.val := by
  change CoreGaps.gaps (tupleCoreLength S)
    (CoreGaps.extend (tupleCoreLength S) (tupleCoreVector S).1) i.val=
      CoreGaps.gaps (tupleCoreLength S) (fun j => tupleAt S j-j) i.val
  rw [tupleCoreVector_extend]

theorem tupleGapAt_eq_zero_of_ge (S : Finset ℕ) (i : ℕ) (hi : tupleCoreLength S ≤ i) :
    tupleGapAt S i=0 := CoreGaps.gaps_of_ge _ _ i hi

theorem tupleRawGaps_extend (S : Finset ℕ) :
    CoreGaps.extend (tupleCoreLength S) (tupleRawGaps S)=tupleGapAt S := by
  funext i
  by_cases hi : i < tupleCoreLength S
  · rw [CoreGaps.extend_lt _ _ i hi]
    exact tupleRawGaps_apply S ⟨i,hi⟩
  · rw [CoreGaps.extend_ge _ _ i (by omega),tupleGapAt_eq_zero_of_ge S i (by omega)]

theorem tupleGapAt_last (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    tupleGapAt S (tupleCoreLength S-1)=
      tupleAt S (tupleCoreLength S-1)-tupleCoreLength S := by
  unfold tupleGapAt
  simp only [CoreGaps.gaps,if_neg (show ¬tupleCoreLength S-1+1 < tupleCoreLength S by omega),
    if_pos (show tupleCoreLength S-1 < tupleCoreLength S by omega)]
  omega

theorem tupleTailBit_le_lastGap (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    tupleTailBit S ≤ tupleGapAt S (tupleCoreLength S-1) := by
  rw [tupleGapAt_last S hr]
  by_cases h : tupleCoreLength S ∈ tupleTail S
  · rw [tupleTailBit,if_pos h]
    obtain ⟨i,hri,hi,heq⟩ := (mem_tupleTail S (tupleCoreLength S)).mp h
    have hdrop := tupleAt_decreasing S (tupleCoreLength S-1) i (by omega) hi
    omega
  · rw [tupleTailBit,if_neg h]
    exact Nat.zero_le _

def tupleReducedGaps (S : Finset ℕ) : Fin (tupleCoreLength S) → ℕ :=
  CoreGaps.restrict (tupleCoreLength S)
    (CoreGaps.lowerLast (tupleCoreLength S) (tupleTailBit S) (tupleGapAt S))

theorem tupleReducedGaps_extend (S : Finset ℕ) :
    CoreGaps.extend (tupleCoreLength S) (tupleReducedGaps S)=
      CoreGaps.lowerLast (tupleCoreLength S) (tupleTailBit S) (tupleGapAt S) := by
  apply CoreGaps.extend_restrict
  intro i hi
  rw [CoreGaps.lowerLast,if_neg (show ¬i+1=tupleCoreLength S by omega),
    tupleGapAt_eq_zero_of_ge S i hi]

theorem tupleRawGap_reconstruct (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    CoreGaps.bumpLast (tupleCoreLength S) (tupleTailBit S)
      (CoreGaps.extend (tupleCoreLength S) (tupleReducedGaps S))=tupleGapAt S := by
  rw [tupleReducedGaps_extend]
  exact CoreGaps.bump_lower _ _ _ (tupleTailBit_le_lastGap S hr)

theorem weighted_extend (r : ℕ) (z : Fin r → ℕ) :
    (∑ j ∈ range r, (j+1)*CoreGaps.extend r z j)=∑ j : Fin r, (j.val+1)*z j := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [CoreGaps.extend_lt r z j.val j.isLt]

theorem tupleCost_eq_shiftedGapWeight (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    tupleCost S=(tupleCoreLength S)^2+tupleCoreLength S*tupleTailBit S+
      ∑ j : Fin (tupleCoreLength S), (j.val+1)*tupleReducedGaps S j := by
  have hcost : tupleCost S=(tupleCoreLength S)^2+
      ∑ j ∈ range (tupleCoreLength S), (j+1)*tupleGapAt S j :=
    CoreGaps.pointCost_eq_gapWeight (tupleAt S) S.card (tupleCoreLength S)
      (tupleAt_decreasing S) (tupleCoreLength_spec S)
  rw [← tupleRawGap_reconstruct S hr,CoreGaps.weighted_bump,weighted_extend] at hcost
  omega

end LineSize
end

section
/-! Sorted lists and finite vectors realize the canonical tuple enumeration. -/
namespace LineSize

open Finset

theorem tupleValues_eq_of_sortedGT (l : List ℕ) (hl : l.SortedGT) :
    tupleValues l.toFinset=l := by
  unfold tupleValues
  apply (List.toFinset_sort (r := (· ≥ ·)) hl.nodup).mpr
  exact hl.pairwise.imp (fun {_ _} h => h.le)

theorem tupleAt_eq_getD_of_sortedGT (l : List ℕ) (hl : l.SortedGT) (i : ℕ) :
    tupleAt l.toFinset i=l.getD i 0 := by
  rw [tupleAt,tupleValues_eq_of_sortedGT l hl]

theorem tupleCost_eq_of_sortedGT (l : List ℕ) (hl : l.SortedGT) :
    tupleCost l.toFinset=pointCost (fun i => l.getD i 0) l.length := by
  unfold tupleCost
  rw [List.toFinset_card_of_nodup hl.nodup]
  apply congrArg (fun f => pointCost f l.length)
  funext i
  exact tupleAt_eq_getD_of_sortedGT l hl i

theorem tupleAt_append_left (l t : List ℕ) (hlt : (l++t).SortedGT)
    (i : ℕ) (hi : i < l.length) : tupleAt (l++t).toFinset i=l.getD i 0 := by
  rw [tupleAt_eq_getD_of_sortedGT (l++t) hlt,List.getD_append l t 0 i hi]

theorem tupleAt_append_right (l t : List ℕ) (hlt : (l++t).SortedGT)
    (i : ℕ) (hi : l.length ≤ i) :
    tupleAt (l++t).toFinset i=t.getD (i-l.length) 0 := by
  rw [tupleAt_eq_getD_of_sortedGT (l++t) hlt,List.getD_append_right l t 0 i hi]

theorem ofFn_sortedGT_of_decreasing (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k) :
    (List.ofFn (fun i : Fin k => d i.val)).SortedGT := by
  apply List.sortedGT_ofFn_iff.mpr
  intro i j hij
  exact hd i.val j.val hij j.isLt

theorem ofFn_getD (d : ℕ → ℕ) (k i : ℕ) (hi : i < k) :
    (List.ofFn (fun j : Fin k => d j.val)).getD i 0=d i := by
  rw [List.getD_eq_getElem _ 0 (by simpa only [List.length_ofFn] using hi),
    List.getElem_ofFn]

theorem tupleAt_ofFn (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k)
    (i : ℕ) (hi : i < k) :
    tupleAt (List.ofFn (fun j : Fin k => d j.val)).toFinset i=d i := by
  rw [tupleAt_eq_getD_of_sortedGT _ (ofFn_sortedGT_of_decreasing d k hd),ofFn_getD d k i hi]

theorem card_ofFn_of_decreasing (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k) :
    (List.ofFn (fun i : Fin k => d i.val)).toFinset.card=k := by
  rw [List.toFinset_card_of_nodup (ofFn_sortedGT_of_decreasing d k hd).nodup,List.length_ofFn]

end LineSize
end

section
/-! Finite avoidance for adding a carrier to a real-plane arrangement.
The new crossings avoid every old secant except their own carrier. -/
namespace LineSize

theorem carrierLine_pair (C : Carrier) (p q : Point)
    (hp : OnCarrier C p) (hq : OnCarrier C q) (hpq : p ≠ q) :
    line[ℝ, p, q] = carrierLine C := by
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne
    ((mem_carrierLine C p).mpr hp) ((mem_carrierLine C q).mpr hq) hpq

theorem carrierLine_ne (C D : Carrier) (h : C.slope ≠ D.slope) :
    carrierLine C ≠ carrierLine D := by
  intro heq
  have h0 : OnCarrier D (graphPoint C 0) := by
    apply (mem_carrierLine D _).mp
    rw [← heq]
    exact (mem_carrierLine C _).mpr (graphPoint_on C 0)
  have h1 : OnCarrier D (graphPoint C 1) := by
    apply (mem_carrierLine D _).mp
    rw [← heq]
    exact (mem_carrierLine C _).mpr (graphPoint_on C 1)
  simp only [OnCarrier, graphPoint, mul_zero, zero_add, mul_one] at h0 h1
  exact h (by linarith)

theorem exists_carrier_with_safe_crossings (C : Finset Carrier) (P : Finset Point) :
    ∃ D : Carrier,
      (∀ c ∈ C, D.slope ≠ c.slope) ∧
      (∀ p ∈ P, ¬OnCarrier D p) ∧
      (∀ c ∈ C, ∀ p ∈ P, ∀ q ∈ P,
        carrierLine c ≠ line[ℝ, p, q] → meet D c ∉ line[ℝ, p, q]) := by
  classical
  let F := P ∪ C.biUnion (fun c =>
    forbiddenCrossings P (graphPoint c 0) (graphPoint c 1))
  obtain ⟨D,hslope,havoid⟩ := exists_transversal_avoiding C F
  refine ⟨D,hslope,?_,?_⟩
  · intro p hp
    exact havoid p (Finset.mem_union_left _ hp)
  · intro c hc p hp q hq hne hsec
    have hcross : meet D c ∈
        forbiddenCrossings P (graphPoint c 0) (graphPoint c 1) := by
      apply secant_forbidden P _ _ p q _ hp hq hne
      · exact (mem_carrierLine c _).mpr (meet_on_right D c (hslope c hc))
      · exact hsec
    have hF : meet D c ∈ F :=
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c,hc,hcross⟩)
    exact havoid _ hF (meet_on_left D c)

theorem new_crossing_notMem (P : Finset Point) (D c : Carrier)
    (havoid : ∀ p ∈ P, ¬OnCarrier D p) : meet D c ∉ P := by
  intro hp
  exact havoid _ hp (meet_on_left D c)

theorem new_crossings_ne (P : Finset Point) (D c d : Carrier)
    (hcd : c.slope ≠ d.slope) (hDc : D.slope ≠ c.slope)
    (hDd : D.slope ≠ d.slope) (hold : meet c d ∈ P)
    (havoid : ∀ p ∈ P, ¬OnCarrier D p) : meet D c ≠ meet D d := by
  intro heq
  have hc := meet_on_right D c hDc
  have hd : OnCarrier d (meet D c) := by
    rw [heq]
    exact meet_on_right D d hDd
  have hx := meet_unique c d hcd (meet D c) hc hd
  have hD : OnCarrier D (meet c d) := by
    rw [← hx]
    exact meet_on_left D c
  exact havoid _ hold hD

end LineSize
end

noncomputable section
/-!
# Joint domination of core length and Fourier frequency

The short-core hypothesis is an explicit distance from the saddle.  Long
cores use the actual real product bound.  Together they give one integrable
majorant on the product of the Fourier and lattice variables.
-/


open Set Filter MeasureTheory
open scoped Topology

namespace LineSize.Lattice

theorem gaussian_fourier_trade {b t x y : ℝ} (hb : 0 < b) (ht : 0 < t)
    (hgap : b ≤ t*x^2) (hsupport : t^3*y^2 ≤ Real.pi^2) :
    Real.exp (-x^2) ≤ Real.exp (-x^2/2) * Fourier.polynomialEnvelope (b/2) y := by
  have hhalf : (b/2)*t⁻¹ ≤ x^2/2 := by
    change (b/2)/t ≤ x^2/2
    apply (div_le_iff₀ ht).2
    nlinarith
  have hm : (b/2) * min t⁻¹ (y^2) ≤ x^2/2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans hhalf
  have he : Real.exp (-x^2/2) ≤ Real.exp (-(b/2) * min t⁻¹ (y^2)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hbound := he.trans
    (Fourier.damped_min_le_polynomialEnvelope (by positivity : 0 < b/2) ht hsupport)
  calc
    Real.exp (-x^2) = Real.exp (-x^2/2) * Real.exp (-x^2/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-x^2/2) * Fourier.polynomialEnvelope (b/2) y :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le

theorem normalized_small_core_gap {u a t : ℝ} (hau : a < u) (ht : 0 < t)
    {r : ℕ} (hr : (r : ℝ)*t < a) :
    (u-a)^2 ≤ t * (-u/Real.sqrt t + Real.sqrt t*(r:ℝ))^2 := by
  have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
  let z := -u/Real.sqrt t + Real.sqrt t*(r:ℝ)
  have hm : Real.sqrt t*z = (r:ℝ)*t-u := by
    calc
      Real.sqrt t*z = -u*(Real.sqrt t/Real.sqrt t) + (Real.sqrt t)^2*(r:ℝ) := by
        dsimp [z]
        ring
      _ = -u+t*(r:ℝ) := by rw [div_self hs, Real.sq_sqrt ht.le]; ring
      _ = (r:ℝ)*t-u := by ring
  have hid : t*z^2 = ((r:ℝ)*t-u)^2 := by
    calc
      t*z^2 = (Real.sqrt t*z)^2 := by rw [mul_pow, Real.sq_sqrt ht.le]
      _ = ((r:ℝ)*t-u)^2 := by rw [hm]
  calc
    (u-a)^2 ≤ (u-(r:ℝ)*t)^2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hau.le) (by linarith) 2
    _ = ((r:ℝ)*t-u)^2 := by ring
    _ = t*z^2 := hid.symm

def scaledMajorant (r : ℕ) (t y : ℝ) : ℝ :=
  ∏ j ∈ Finset.range r,
    Fourier.geometricMajorant (Real.exp (-t*((j:ℝ)+1)))
      (((j:ℝ)+1)*(t * Real.sqrt t * y))

theorem scaledMajorant_nonneg (r : ℕ) (t y : ℝ) : 0 ≤ scaledMajorant r t y := by
  apply Finset.prod_nonneg
  intro j _hj
  exact (Fourier.geometricMajorant_pos (Real.exp_pos _).le).le

theorem scaledMajorant_le_one (r : ℕ) (t y : ℝ) : scaledMajorant r t y ≤ 1 := by
  apply Finset.prod_le_one
  · intro j _hj
    exact (Fourier.geometricMajorant_pos (Real.exp_pos _).le).le
  · intro j _hj
    exact Fourier.geometricMajorant_le_one (Real.exp_pos _).le

def outerEnvelope (a b y : ℝ) : ℝ :=
  Fourier.polynomialEnvelope (Fourier.prefixDamping a) y +
    Fourier.polynomialEnvelope (b/2) y

theorem outerEnvelope_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    0 ≤ outerEnvelope a b y :=
  add_nonneg (Fourier.polynomialEnvelope_nonneg (Fourier.prefixDamping_pos ha) y)
    (Fourier.polynomialEnvelope_nonneg (by positivity : 0 < b/2) y)

theorem integrable_outerEnvelope (a b : ℝ) : Integrable (outerEnvelope a b) := by
  unfold outerEnvelope
  exact (Fourier.integrable_polynomialEnvelope (Fourier.prefixDamping a)).add
    (Fourier.integrable_polynomialEnvelope (b/2))

def jointEnvelope (C a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  outerEnvelope a b p.1 * halfGaussianEnvelope C p.2

theorem jointEnvelope_nonneg {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    (p : ℝ × ℝ) : 0 ≤ jointEnvelope C a b p :=
  mul_nonneg (outerEnvelope_nonneg ha hb p.1) (halfGaussianEnvelope_nonneg hC p.2)

theorem integrable_jointEnvelope (C a b : ℝ) :
    Integrable (jointEnvelope C a b) (volume.prod volume) := by
  unfold jointEnvelope
  exact (integrable_outerEnvelope a b).mul_prod (integrable_halfGaussianEnvelope C)

theorem coefficient_half_gaussian_bound {C a b h c t : ℝ} (hC : 0 ≤ C)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hsmall : t ≤ a/64)
    (A : ℕ → ℝ → ℂ)
    (hA : ∀ r y, |t * Real.sqrt t * y| ≤ Real.pi → ‖A r y‖ ≤ C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2) *
      scaledMajorant r t y)
    (hgap : ∀ r : ℕ, (r:ℝ)*t < a → b ≤ t*(c+h*(r:ℝ))^2)
    {y : ℝ} (hsupport : |t * Real.sqrt t * y| ≤ Real.pi) (r : ℕ) :
    ‖A r y‖ ≤ (C * outerEnvelope a b y) *
      (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2/2) := by
  let z := c+h*(r:ℝ)
  have hprod : Real.exp (-z^2) * scaledMajorant r t y ≤
      Real.exp (-z^2/2) * outerEnvelope a b y := by
    by_cases hr : a ≤ (r:ℝ)*t
    · have hp : scaledMajorant r t y ≤ Fourier.polynomialEnvelope (Fourier.prefixDamping a) y :=
        Fourier.geometric_product_scaled_envelope ha ht hsmall hr hsupport
      have hpo : scaledMajorant r t y ≤ outerEnvelope a b y := hp.trans
        (le_add_of_nonneg_right (Fourier.polynomialEnvelope_nonneg (by positivity : 0 < b/2) y))
      have he : Real.exp (-z^2) ≤ Real.exp (-z^2/2) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_nonneg z])
      exact mul_le_mul he hpo (scaledMajorant_nonneg r t y) (Real.exp_pos _).le
    · have hg : b ≤ t*z^2 := hgap r (lt_of_not_ge hr)
      have htrade := gaussian_fourier_trade hb ht hg
        (Fourier.rescaled_fourier_support ht.le hsupport)
      calc
        Real.exp (-z^2) * scaledMajorant r t y ≤ Real.exp (-z^2) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (scaledMajorant_le_one r t y)
        _ ≤ Real.exp (-z^2/2) * Fourier.polynomialEnvelope (b/2) y := htrade
        _ ≤ Real.exp (-z^2/2) * outerEnvelope a b y :=
          mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left
              (Fourier.polynomialEnvelope_nonneg (Fourier.prefixDamping_pos ha) y))
            (Real.exp_pos _).le
  calc
    ‖A r y‖ ≤ C * (1+|z|) * Real.exp (-z^2) * scaledMajorant r t y := hA r y hsupport
    _ = (C * (1+|z|)) * (Real.exp (-z^2) * scaledMajorant r t y) := by ring
    _ ≤ (C * (1+|z|)) * (Real.exp (-z^2/2) * outerEnvelope a b y) :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (C * outerEnvelope a b y) * (1+|z|) * Real.exp (-z^2/2) := by ring

/-- The first coordinate is Fourier frequency; the second is the lattice coordinate. -/
def jointStep (h c t : ℝ) (A : ℕ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  if |t * Real.sqrt t * p.1| ≤ Real.pi then step h c (fun r => A r p.1) p.2 else 0

theorem measurable_jointStep (h c t : ℝ) (A : ℕ → ℝ → ℂ)
    (hA : ∀ r, Measurable (A r)) : Measurable (jointStep h c t A) := by
  have hmA : Measurable (fun p : ℕ × ℝ => A p.1 p.2) :=
    measurable_from_prod_countable_right hA
  have hmIndex : Measurable (fun p : ℝ × ℝ => (⌊(p.2-c)/h⌋₊, p.1)) := by
    fun_prop
  have hev : Measurable (fun p : ℝ × ℝ => A ⌊(p.2-c)/h⌋₊ p.1) :=
    hmA.comp hmIndex
  have hmStep : Measurable (fun p : ℝ × ℝ => step h c (fun r => A r p.1) p.2) :=
    Measurable.ite (measurableSet_lt measurable_snd measurable_const) measurable_const hev
  have hs : MeasurableSet {p : ℝ × ℝ | |t * Real.sqrt t * p.1| ≤ Real.pi} :=
    measurableSet_le (by fun_prop) measurable_const
  exact Measurable.ite hs hmStep measurable_const

theorem jointStep_norm_bound {C a b h c t : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t) (hsmall : t ≤ a/64)
    (A : ℕ → ℝ → ℂ)
    (hA : ∀ r y, |t * Real.sqrt t * y| ≤ Real.pi → ‖A r y‖ ≤ C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2) *
      scaledMajorant r t y)
    (hgap : ∀ r : ℕ, (r:ℝ)*t < a → b ≤ t*(c+h*(r:ℝ))^2) (p : ℝ × ℝ) :
    ‖jointStep h c t A p‖ ≤ jointEnvelope C a b p := by
  by_cases hs : |t * Real.sqrt t * p.1| ≤ Real.pi
  · rw [jointStep, if_pos hs]
    have hcoef := coefficient_half_gaussian_bound hC ha hb ht hsmall A hA hgap hs
    have hbound := step_norm_le_halfGaussianEnvelope hh hh1
      (mul_nonneg hC (outerEnvelope_nonneg ha hb p.1)) (fun r => A r p.1) hcoef p.2
    apply hbound.trans_eq
    unfold jointEnvelope halfGaussianEnvelope
    ring
  · rw [jointStep, if_neg hs, norm_zero]
    exact jointEnvelope_nonneg hC ha hb p

theorem integrable_jointStep {C a b h c t : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t) (hsmall : t ≤ a/64)
    (A : ℕ → ℝ → ℂ) (hAm : ∀ r, Measurable (A r))
    (hA : ∀ r y, |t * Real.sqrt t * y| ≤ Real.pi → ‖A r y‖ ≤ C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2) *
      scaledMajorant r t y)
    (hgap : ∀ r : ℕ, (r:ℝ)*t < a → b ≤ t*(c+h*(r:ℝ))^2) :
    Integrable (jointStep h c t A) (volume.prod volume) := by
  apply (integrable_jointEnvelope C a b).mono' (measurable_jointStep h c t A hAm).aestronglyMeasurable
  exact ae_of_all _ (jointStep_norm_bound hC ha hb hh hh1 ht hsmall A hA hgap)

theorem integral_jointStep {C a b h c t : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (hb : 0 < b) (hh : 0 < h) (hh1 : h ≤ 1) (ht : 0 < t) (hsmall : t ≤ a/64)
    (A : ℕ → ℝ → ℂ) (hAm : ∀ r, Measurable (A r))
    (hA : ∀ r y, |t * Real.sqrt t * y| ≤ Real.pi → ‖A r y‖ ≤ C * (1+|c+h*(r:ℝ)|) * Real.exp (-(c+h*(r:ℝ))^2) *
      scaledMajorant r t y)
    (hgap : ∀ r : ℕ, (r:ℝ)*t < a → b ≤ t*(c+h*(r:ℝ))^2) :
    (∫ p : ℝ × ℝ, jointStep h c t A p ∂(volume.prod volume)) =
      ∫ y : ℝ, if |t * Real.sqrt t * y| ≤ Real.pi then
        (h : ℂ) * ∑' r : ℕ, A r y else 0 := by
  rw [integral_prod _ (integrable_jointStep hC ha hb hh hh1 ht hsmall A hAm hA hgap)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases hs : |t * Real.sqrt t * y| ≤ Real.pi
  · have hcoef := coefficient_half_gaussian_bound hC ha hb ht hsmall A hA hgap hs
    have hsum := summable_norm_of_half_gaussian_bound hh hh1
      (mul_nonneg hC (outerEnvelope_nonneg ha hb y)) (fun r => A r y) hcoef
    simp only [jointStep, hs, ite_true]
    exact integral_step hh (fun r => A r y) hsum
  · simp only [jointStep, if_neg hs, integral_zero]

theorem jointStep_dominated_convergence {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    {h c t : ι → ℝ} {A : ι → ℕ → ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hdata : ∀ᶠ i in l, 0 < h i ∧ h i ≤ 1 ∧ 0 < t i ∧ t i ≤ a/64)
    (hAm : ∀ᶠ i in l, ∀ r, Measurable (A i r))
    (hA : ∀ᶠ i in l, ∀ r y, |t i * Real.sqrt (t i) * y| ≤ Real.pi → ‖A i r y‖ ≤
      C * (1+|c i+h i*(r:ℝ)|) * Real.exp (-(c i+h i*(r:ℝ))^2) * scaledMajorant r (t i) y)
    (hgap : ∀ᶠ i in l, ∀ r : ℕ, (r:ℝ)*t i < a → b ≤ t i*(c i+h i*(r:ℝ))^2)
    (hlim : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun i => jointStep (h i) (c i) (t i) (A i) p) l (𝓝 (f p))) :
    Tendsto (fun i => ∫ p : ℝ × ℝ, jointStep (h i) (c i) (t i) (A i) p ∂(volume.prod volume))
      l (𝓝 (∫ p : ℝ × ℝ, f p ∂(volume.prod volume))) := by
  apply tendsto_integral_filter_of_dominated_convergence (jointEnvelope C a b)
  · filter_upwards [hAm] with i hmi
    exact (measurable_jointStep (h i) (c i) (t i) (A i) hmi).aestronglyMeasurable
  · filter_upwards [hdata, hA, hgap] with i hi hAi hgi
    rcases hi with ⟨hhi, hh1i, hti, hsmalli⟩
    exact ae_of_all _ (jointStep_norm_bound hC ha hb hhi hh1i hti hsmalli (A i) hAi hgi)
  · exact integrable_jointEnvelope C a b
  · exact hlim

theorem scaled_sum_integral_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hb : 0 < b)
    {h c t : ι → ℝ} {A : ι → ℕ → ℝ → ℂ} {f : ℝ × ℝ → ℂ}
    (hdata : ∀ᶠ i in l, 0 < h i ∧ h i ≤ 1 ∧ 0 < t i ∧ t i ≤ a/64)
    (hAm : ∀ᶠ i in l, ∀ r, Measurable (A i r))
    (hA : ∀ᶠ i in l, ∀ r y, |t i * Real.sqrt (t i) * y| ≤ Real.pi → ‖A i r y‖ ≤
      C * (1+|c i+h i*(r:ℝ)|) * Real.exp (-(c i+h i*(r:ℝ))^2) * scaledMajorant r (t i) y)
    (hgap : ∀ᶠ i in l, ∀ r : ℕ, (r:ℝ)*t i < a → b ≤ t i*(c i+h i*(r:ℝ))^2)
    (hlim : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun i => jointStep (h i) (c i) (t i) (A i) p) l (𝓝 (f p))) :
    Tendsto (fun i => ∫ y : ℝ, if |t i * Real.sqrt (t i) * y| ≤ Real.pi then
        (h i : ℂ) * ∑' r : ℕ, A i r y else 0)
      l (𝓝 (∫ p : ℝ × ℝ, f p ∂(volume.prod volume))) := by
  have ht := jointStep_dominated_convergence hC ha hb hdata hAm hA hgap hlim
  apply Tendsto.congr' ?_ ht
  filter_upwards [hdata, hAm, hA, hgap] with i hi hmi hAi hgi
  rcases hi with ⟨hhi, hh1i, hti, hsmalli⟩
  exact integral_jointStep hC ha hb hhi hh1i hti hsmalli (A i) hmi hAi hgi

end LineSize.Lattice
end

section
/-! Integrability at the singular endpoint, the complete integral, and the
primitive's endpoint limits. The Basel value is obtained by integrating an
absolutely summable exponential series. -/
namespace LineSize.Profile

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def seriesTerm (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (-((m:ℝ)+1)*x)/((m:ℝ)+1)

theorem seriesTerm_pos (m : ℕ) (x : ℝ) : 0<seriesTerm m x := by
  unfold seriesTerm
  positivity

theorem f_hasSum {x : ℝ} (hx : 0<x) :
    HasSum (fun m : ℕ => seriesTerm m x) (f x) := by
  have h : HasSum (fun m : ℕ => Real.exp (-x)^(m+1)/((m:ℝ)+1)) (f x) := by
    apply Real.hasSum_pow_div_log_of_abs_lt_one
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  convert h using 1
  funext m
  unfold seriesTerm
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem integrableOn_seriesTerm (m : ℕ) : IntegrableOn (seriesTerm m) (Ioi 0) := by
  exact (integrableOn_exp_mul_Ioi
    (neg_neg_of_pos (show 0<((m:ℝ)+1) by positivity)) 0).div_const ((m:ℝ)+1)

theorem integral_seriesTerm (m : ℕ) :
    (∫ x in Ioi (0:ℝ), seriesTerm m x)=1/((m:ℝ)+1)^2 := by
  unfold seriesTerm
  rw [integral_div,integral_exp_mul_Ioi
    (neg_neg_of_pos (show 0<((m:ℝ)+1) by positivity))]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
  rw [div_div,pow_two]

theorem integral_f_Ioi : (∫ x in Ioi (0:ℝ), f x)=Real.pi^2/6 := by
  have hnorm : ∀ m x, ‖seriesTerm m x‖=seriesTerm m x :=
    fun m x => Real.norm_of_nonneg (seriesTerm_pos m x).le
  have hs : Summable (fun m : ℕ => ∫ x in Ioi (0:ℝ), ‖seriesTerm m x‖) := by
    simp_rw [hnorm,integral_seriesTerm]
    exact RectangleEuler.basel_summable
  have hint := integral_tsum_of_summable_integral_norm integrableOn_seriesTerm hs
  have hae : (fun x : ℝ => ∑' m, seriesTerm m x)=ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (f_hasSum hx).tsum_eq
  calc
    (∫ x in Ioi (0:ℝ), f x)=(∫ x in Ioi (0:ℝ), ∑' m, seriesTerm m x) :=
      integral_congr_ae hae.symm
    _=∑' m, (∫ x in Ioi (0:ℝ), seriesTerm m x) := hint.symm
    _=RectangleEuler.basel := by simp only [integral_seriesTerm,RectangleEuler.basel]
    _=Real.pi^2/6 := RectangleEuler.basel_eq_pi_sq_div_six

theorem integrableOn_f : IntegrableOn f (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [integral_f_Ioi] at hz
  have hp : 0<Real.pi^2/6 := div_pos (sq_pos_of_pos Real.pi_pos) (by norm_num)
  linarith

theorem intervalIntegrable_f {u : ℝ} (hu : 0≤ u) : IntervalIntegrable f volume 0 u := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).2
  exact integrableOn_f.mono_set Ioc_subset_Ioi_self

theorem hasDerivAt_I {u : ℝ} (hu : 0<u) : HasDerivAt I (f u) u := by
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_f hu.le)
    measurable_f.stronglyMeasurable.stronglyMeasurableAtFilter (continuousAt_f hu)

theorem continuousWithinAt_I_zero : ContinuousWithinAt I (Ici 0) 0 := by
  have hc := intervalIntegral.continuousWithinAt_primitive
    (f:=f) (a:=0) (b₁:=0) (b₂:=1) (b₀:=0) (μ:=volume)
    (by simp) (by simpa using intervalIntegrable_f (u:=1) (by norm_num))
  change Tendsto I (𝓝[Icc 0 1] 0) (𝓝 (I 0)) at hc
  rw [nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ)<1)] at hc
  exact hc

theorem tendsto_I_zero : Tendsto I (𝓝[>] 0) (𝓝 0) := by
  have h := continuousWithinAt_I_zero.mono Ioi_subset_Ici_self
  change Tendsto I (𝓝[>] 0) (𝓝 (I 0)) at h
  simpa only [I_zero] using h

theorem tendsto_I_atTop : Tendsto I atTop (𝓝 (Real.pi^2/6)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 integrableOn_f tendsto_id
  change Tendsto (fun u : ℝ => ∫ x in 0..u, f x) atTop (𝓝 (Real.pi^2/6))
  simpa only [integral_f_Ioi,id_eq] using h

theorem mul_f_le_I {u : ℝ} (hu : 0<u) : u*f u≤ I u := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hu.le
    (intervalIntegrable_const (c:=f u)) (intervalIntegrable_f hu.le)
    (fun x hx => (f_strictAntiOn hx.1 hu hx.2).le)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,I] using h

theorem tendsto_mul_f_zero : Tendsto (fun x : ℝ => x*f x) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_I_zero
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg hx.le (f_pos hx).le
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_f_le_I hx

theorem integrableOn_meanKernel {u : ℝ} : IntegrableOn meanKernel (Icc 0 u) := by
  have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc 0 u) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hc.mono' measurable_meanKernel.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (meanKernel_nonneg hx.1)]
  exact meanKernel_le_one hx.1

theorem intervalIntegrable_meanKernel {u : ℝ} (hu : 0≤ u) :
    IntervalIntegrable meanKernel volume 0 u :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 integrableOn_meanKernel

theorem integrableOn_varianceKernel {u : ℝ} : IntegrableOn varianceKernel (Icc 0 u) := by
  have hc : IntegrableOn (fun _ : ℝ => Real.exp u) (Icc 0 u) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  apply hc.mono' measurable_varianceKernel.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (varianceKernel_nonneg x)]
  exact varianceKernel_le_exp hx.1 hx.2

theorem intervalIntegrable_varianceKernel {u : ℝ} (hu : 0≤ u) :
    IntervalIntegrable varianceKernel volume 0 u :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hu).2 integrableOn_varianceKernel

theorem V_pos {u : ℝ} (hu : 0<u) : 0<V u :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_varianceKernel hu.le)
    (fun _x hx => varianceKernel_pos hx.1) hu

end LineSize.Profile
end

noncomputable section
/-! Reconstruct a strictly decreasing tuple from a positive core and a
smaller tail. The core length, tail, and cost are recovered exactly. -/
namespace LineSize.TupleBuild

open Finset

theorem positiveCore_drop (r : ℕ) (y : ℕ → ℕ) (hy : CoreGaps.IsPositiveCore r y)
    (i n : ℕ) (hin : i+n < r) : y (i+n)+2*n ≤ y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev := ih (by omega)
    have hstep : y (i+(n+1))+2 ≤ y (i+n) := by
      simpa only [Nat.add_assoc] using hy.2 (i+n) (by omega)
    omega

def coreAt (r : ℕ) (z : ℕ → ℕ) (i : ℕ) : ℕ := CoreGaps.fromGaps r z i+i

theorem coreAt_decreasing (r : ℕ) (z : ℕ → ℕ) : Decreasing (coreAt r z) r := by
  intro i j hij hj
  have hdrop := positiveCore_drop r (CoreGaps.fromGaps r z)
    (CoreGaps.fromGaps_positive r z) i (j-i) (by omega)
  rw [show i+(j-i)=j by omega] at hdrop
  unfold coreAt
  omega

theorem coreAt_positive (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) : i < coreAt r z i := by
  have hpos := (CoreGaps.fromGaps_positive r z).1 i hi
  unfold coreAt
  omega

theorem coreAt_last (r : ℕ) (z : ℕ → ℕ) : coreAt (r+1) z r=r+1+z r := by
  rw [coreAt,CoreGaps.fromGaps_last]
  omega

theorem coreAt_lower (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    r+z (r-1) ≤ coreAt r z i := by
  cases r with
  | zero => omega
  | succ r =>
    change r+1+z r ≤ coreAt (r+1) z i
    by_cases hir : i=r
    · subst i
      exact (coreAt_last r z).symm.le
    · have hlast := coreAt_last r z
      have hdrop := coreAt_decreasing (r+1) z i r (by omega) (by omega)
      omega

theorem coreAt_bump_lower (r b : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    r+b ≤ coreAt r (CoreGaps.bumpLast r b z) i := by
  have hbound := coreAt_lower r (CoreGaps.bumpLast r b z) i hi
  rw [CoreGaps.bumpLast,if_pos (show r-1+1=r by omega)] at hbound
  omega

def coreList (r : ℕ) (z : ℕ → ℕ) : List ℕ := List.ofFn (fun i : Fin r => coreAt r z i.val)

@[simp] theorem coreList_length (r : ℕ) (z : ℕ → ℕ) : (coreList r z).length=r := by
  simp [coreList]

theorem coreList_sortedGT (r : ℕ) (z : ℕ → ℕ) : (coreList r z).SortedGT :=
  ofFn_sortedGT_of_decreasing (coreAt r z) r (coreAt_decreasing r z)

theorem coreList_getD (r : ℕ) (z : ℕ → ℕ) (i : ℕ) (hi : i < r) :
    (coreList r z).getD i 0=coreAt r z i := ofFn_getD (coreAt r z) r i hi

theorem mem_coreList (r : ℕ) (z : ℕ → ℕ) (s : ℕ) :
    s ∈ coreList r z ↔ ∃ i < r, coreAt r z i=s := by
  constructor
  · intro hs
    obtain ⟨i,heq⟩ := List.mem_ofFn.mp hs
    exact ⟨i.val,i.isLt,heq⟩
  · rintro ⟨i,hi,heq⟩
    exact List.mem_ofFn.mpr ⟨⟨i,hi⟩,heq⟩

def assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ) : Finset ℕ :=
  (coreList r z++tupleValues T).toFinset

def Separated (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ) : Prop :=
  ∀ i < r, ∀ s ∈ T, s < coreAt r z i

theorem assemble_sorted (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ) (hsep : Separated r z T) :
    (coreList r z++tupleValues T).SortedGT := by
  rw [List.sortedGT_iff_pairwise, List.pairwise_append]
  refine ⟨(coreList_sortedGT r z).pairwise, T.sortedGT_sort.pairwise, ?_⟩
  intro s hs t ht
  obtain ⟨i,hi,rfl⟩ := (mem_coreList r z s).mp hs
  exact hsep i hi t ((mem_tupleValues T t).mp ht)

theorem tupleValues_assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) : tupleValues (assemble r z T)=coreList r z++tupleValues T :=
  tupleValues_eq_of_sortedGT _ (assemble_sorted r z T hsep)

theorem assemble_card (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ) (hsep : Separated r z T) :
    (assemble r z T).card=r+T.card := by
  rw [assemble,List.toFinset_card_of_nodup (assemble_sorted r z T hsep).nodup,
    List.length_append,coreList_length,tupleValues_length]

theorem tupleAt_assemble_prefix (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (i : ℕ) (hi : i < r) :
    tupleAt (assemble r z T) i=coreAt r z i := by
  exact (tupleAt_append_left _ _ (assemble_sorted r z T hsep) i
    (by simpa only [coreList_length] using hi)).trans (coreList_getD r z i hi)

theorem tupleAt_assemble_tail (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (i : ℕ) (hi : r ≤ i) :
    tupleAt (assemble r z T) i=tupleAt T (i-r) := by
  change tupleAt (coreList r z++tupleValues T).toFinset i=(tupleValues T).getD (i-r) 0
  simpa only [coreList_length] using tupleAt_append_right _ _
    (assemble_sorted r z T hsep) i (by simpa only [coreList_length] using hi)

theorem assemble_core_spec (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (htail : ∀ s ∈ T, s ≤ r) :
    IsCoreLength (tupleAt (assemble r z T)) (assemble r z T).card r := by
  refine ⟨?_,?_,?_⟩
  · rw [assemble_card r z T hsep]
    omega
  · intro i hi
    rw [tupleAt_assemble_prefix r z T hsep i hi]
    exact coreAt_positive r z i hi
  · intro i hri hi
    have hindex : i-r < T.card := by
      rw [assemble_card r z T hsep] at hi
      omega
    rw [tupleAt_assemble_tail r z T hsep i hri]
    exact (htail _ (tupleAt_mem T (i-r) hindex)).trans hri

theorem tupleCoreLength_assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (htail : ∀ s ∈ T, s ≤ r) : tupleCoreLength (assemble r z T)=r :=
  tupleCoreLength_eq _ r (assemble_core_spec r z T hsep htail)

theorem tupleCost_assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (htail : ∀ s ∈ T, s ≤ r) :
    tupleCost (assemble r z T)=r^2+∑ i ∈ range r, (i+1)*z i := by
  unfold tupleCost
  rw [pointCost_eq_core _ _ r (assemble_core_spec r z T hsep htail)]
  unfold pointCost
  calc
    (∑ i ∈ range r, (tupleAt (assemble r z T) i-i)) =
        ∑ i ∈ range r, CoreGaps.fromGaps r z i := by
      apply sum_congr rfl
      intro i hi
      rw [tupleAt_assemble_prefix r z T hsep i (mem_range.mp hi),coreAt,Nat.add_sub_cancel]
    _ = _ := CoreGaps.sum_fromGaps r z

theorem tupleTail_assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (htail : ∀ s ∈ T, s ≤ r) : tupleTail (assemble r z T)=T := by
  ext s
  rw [mem_tupleTail,tupleCoreLength_assemble r z T hsep htail]
  constructor
  · rintro ⟨i,hri,hi,heq⟩
    have hindex : i-r < T.card := by
      rw [assemble_card r z T hsep] at hi
      omega
    rw [tupleAt_assemble_tail r z T hsep i hri] at heq
    exact heq ▸ tupleAt_mem T (i-r) hindex
  · intro hs
    obtain ⟨i,hi,heq⟩ := (mem_iff_tupleAt T s).mp hs
    refine ⟨r+i,by omega,?_,?_⟩
    · rw [assemble_card r z T hsep]
      omega
    · rw [tupleAt_assemble_tail r z T hsep (r+i) (by omega),Nat.add_sub_cancel_left]
      exact heq

theorem tupleCoreSizes_assemble (r : ℕ) (z : ℕ → ℕ) (T : Finset ℕ)
    (hsep : Separated r z T) (htail : ∀ s ∈ T, s ≤ r) :
    tupleCoreSizes (assemble r z T)=(range r).image (coreAt r z) := by
  ext s
  rw [mem_tupleCoreSizes,tupleCoreLength_assemble r z T hsep htail]
  constructor
  · rintro ⟨i,hi,heq⟩
    rw [tupleAt_assemble_prefix r z T hsep i hi] at heq
    exact mem_image.mpr ⟨i,mem_range.mpr hi,heq⟩
  · intro hs
    obtain ⟨i,hi,heq⟩ := mem_image.mp hs
    exact ⟨i,mem_range.mp hi,(tupleAt_assemble_prefix r z T hsep i (mem_range.mp hi)).trans heq⟩

theorem coreAt_actual (S : Finset ℕ) (i : ℕ) (hi : i < tupleCoreLength S) :
    coreAt (tupleCoreLength S) (tupleGapAt S) i=tupleAt S i := by
  unfold coreAt
  change CoreGaps.fromGaps (tupleCoreLength S)
    (CoreGaps.gaps (tupleCoreLength S) (fun j => tupleAt S j-j)) i+i=tupleAt S i
  rw [CoreGaps.fromGaps_gaps (tupleCoreLength S) (fun j => tupleAt S j-j)
    (CoreGaps.positive_core_of_sequence (tupleAt S) S.card (tupleCoreLength S)
      (tupleAt_decreasing S) (tupleCoreLength_spec S)) i hi]
  exact Nat.sub_add_cancel ((tupleCoreLength_spec S).2.1 i hi).le

theorem actual_separated (S : Finset ℕ) :
    Separated (tupleCoreLength S) (tupleGapAt S) (tupleTail S) := by
  intro i hi s hs
  rw [coreAt_actual S i hi]
  exact tupleTail_lt_coreSizes S s (tupleAt S i) hs
    ((mem_tupleCoreSizes S (tupleAt S i)).mpr ⟨i,hi,rfl⟩)

theorem assemble_actual (S : Finset ℕ) :
    assemble (tupleCoreLength S) (tupleGapAt S) (tupleTail S)=S := by
  have himage : (range (tupleCoreLength S)).image (coreAt (tupleCoreLength S) (tupleGapAt S))=
      tupleCoreSizes S := by
    unfold tupleCoreSizes
    apply image_congr
    intro i hi
    exact coreAt_actual S i (mem_range.mp hi)
  rw [← tupleCoreSizes_union_tail (assemble (tupleCoreLength S) (tupleGapAt S) (tupleTail S)),
    tupleCoreSizes_assemble _ _ _ (actual_separated S) (tupleTail_le_coreLength S),
    tupleTail_assemble _ _ _ (actual_separated S) (tupleTail_le_coreLength S),
    himage,tupleCoreSizes_union_tail]

theorem assemble_reduced_actual (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    assemble (tupleCoreLength S)
      (CoreGaps.bumpLast (tupleCoreLength S) (tupleTailBit S)
        (CoreGaps.extend (tupleCoreLength S) (tupleReducedGaps S)))
      (if tupleTailBit S=1 then insert (tupleCoreLength S) (tupleSmallTail S) else tupleSmallTail S)=S := by
  rw [tupleRawGap_reconstruct S hr,← tupleTail_reconstruct S]
  exact assemble_actual S

end LineSize.TupleBuild
end

section
/-! Adding all new carrier intersections preserves the absence of unintended
three-point lines. All lines here are actual affine lines in the real plane. -/
namespace LineSize

def NoExtraLine (C : Finset Carrier) (P : Finset Point) : Prop :=
  ∀ a b p q r : Point, p ∈ P → q ∈ P → r ∈ P →
    p ≠ q → p ≠ r → q ≠ r →
    p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → r ∈ line[ℝ, a, b] →
    ∃ c ∈ C, line[ℝ, a, b] = carrierLine c

theorem line_eq_carrier_of_two (C : Carrier) (a b p q : Point)
    (hpC : OnCarrier C p) (hqC : OnCarrier C q) (hpq : p ≠ q)
    (hpL : p ∈ line[ℝ, a, b]) (hqL : q ∈ line[ℝ, a, b]) :
    line[ℝ, a, b] = carrierLine C := by
  have he := affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq
  exact he.symm.trans (carrierLine_pair C p q hpC hqC hpq)

theorem noExtraLine_insert (C : Finset Carrier) (P : Finset Point) (D : Carrier)
    (hP : NoExtraLine C P)
    (havoid : ∀ p ∈ P, ¬OnCarrier D p)
    (hsafe : ∀ c ∈ C, ∀ p ∈ P, ∀ q ∈ P,
      carrierLine c ≠ line[ℝ, p, q] → meet D c ∉ line[ℝ, p, q]) :
    NoExtraLine (insert D C) (P ∪ C.image (meet D)) := by
  classical
  let Q := C.image (meet D)
  have hQ : ∀ x ∈ Q, OnCarrier D x := by
    intro x hx
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
    exact meet_on_left D c
  have oneNew : ∀ a b p q x : Point, p ∈ P → q ∈ P → x ∈ Q → p ≠ q →
      p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → x ∈ line[ℝ, a, b] →
      ∃ c ∈ insert D C, line[ℝ, a, b] = carrierLine c := by
    intro a b p q x hp hq hx hpq hpL hqL hxL
    have hL : line[ℝ, a, b] = line[ℝ, p, q] :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hx
    by_cases he : carrierLine c = line[ℝ, p, q]
    · exact ⟨c,Finset.mem_insert_of_mem hc,hL.trans he.symm⟩
    · apply False.elim
      apply hsafe c hc p hp q hq he
      rwa [← hL]
  have twoNew : ∀ a b p q x : Point, p ∈ Q → q ∈ Q → x ∈ P → p ≠ q →
      p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → x ∈ line[ℝ, a, b] → False := by
    intro a b p q x hp hq hx hpq hpL hqL hxL
    have hL := line_eq_carrier_of_two D a b p q (hQ p hp) (hQ q hq) hpq hpL hqL
    rw [hL] at hxL
    exact havoid x hx ((mem_carrierLine D x).mp hxL)
  intro a b p q r hp hq hr hpq hpr hqr hpL hqL hrL
  rcases Finset.mem_union.mp hp with hp | hp
  · rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hr with hr | hr
      · obtain ⟨c,hc,he⟩ := hP a b p q r hp hq hr hpq hpr hqr hpL hqL hrL
        exact ⟨c,Finset.mem_insert_of_mem hc,he⟩
      · exact oneNew a b p q r hp hq hr hpq hpL hqL hrL
    · rcases Finset.mem_union.mp hr with hr | hr
      · exact oneNew a b p r q hp hr hq hpr hpL hrL hqL
      · exact (twoNew a b q r p hq hr hp hqr hqL hrL hpL).elim
  · rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_union.mp hr with hr | hr
      · exact oneNew a b q r p hq hr hp hqr hqL hrL hpL
      · exact (twoNew a b p r q hp hr hq hpr hpL hrL hqL).elim
    · rcases Finset.mem_union.mp hr with hr | hr
      · exact (twoNew a b p q r hp hq hr hpq hpL hqL hrL).elim
      · exact ⟨D,Finset.mem_insert_self _ _,
          line_eq_carrier_of_two D a b p q (hQ p hp) (hQ q hq) hpq hpL hqL⟩

end LineSize
end

section
/-! Exact evaluation at the saddle, using the self-inverse graph identity.
The total integral and both endpoint limits determine the constant. -/
namespace LineSize.Profile

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def symmetricArea (u : ℝ) : ℝ := I u+I (f u)-u*f u

theorem hasDerivAt_symmetricArea {u : ℝ} (hu : 0<u) :
    HasDerivAt symmetricArea 0 u := by
  have hf := hasDerivAt_f hu
  have hi := hasDerivAt_I hu
  have hif := (hasDerivAt_I (f_pos hu)).comp u hf
  have hp := (hasDerivAt_id u).mul hf
  convert (hi.add hif).sub hp using 1 <;> try rfl
  rw [f_involution hu]
  simp only [id_eq]
  ring

theorem symmetricArea_const {u v : ℝ} (hu : 0<u) (hv : 0<v) :
    symmetricArea u=symmetricArea v := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    ?_ ?_ hu hv
  · intro x hx
    exact (hasDerivAt_symmetricArea hx).differentiableAt.differentiableWithinAt
  · intro x hx
    exact (hasDerivAt_symmetricArea hx).deriv

theorem tendsto_symmetricArea_atTop :
    Tendsto symmetricArea atTop (𝓝 (Real.pi^2/6)) := by
  have hf : Tendsto f atTop (𝓝[Ici 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_f_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (f_pos hx).le
  have hzero : Tendsto I (𝓝[Ici 0] 0) (𝓝 0) := by
    have h := continuousWithinAt_I_zero
    change Tendsto I (𝓝[Ici 0] 0) (𝓝 (I 0)) at h
    simpa only [I_zero] using h
  have hif : Tendsto (fun x : ℝ => I (f x)) atTop (𝓝 0) := hzero.comp hf
  change Tendsto (fun x : ℝ => I x+I (f x)-x*f x) atTop (𝓝 (Real.pi^2/6))
  simpa only [add_zero,sub_zero] using
    (tendsto_I_atTop.add hif).sub tendsto_mul_f_atTop

theorem symmetricArea_eq_total {u : ℝ} (hu : 0<u) :
    symmetricArea u=Real.pi^2/6 := by
  have he : symmetricArea =ᶠ[atTop] (fun _ : ℝ => symmetricArea u) := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact symmetricArea_const hx hu
  have hc : Tendsto symmetricArea atTop (𝓝 (symmetricArea u)) :=
    tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique hc tendsto_symmetricArea_atTop

theorem I_u0 : I u0=A := by
  have h := symmetricArea_eq_total u0_pos
  simp only [symmetricArea,f_u0] at h
  unfold A u0 at *
  nlinarith

theorem Phi_u0 : Phi u0=A := by
  rw [Phi,I_u0]
  unfold u0
  ring

theorem A_pos : 0<A := by
  unfold A
  positivity

end LineSize.Profile

/-! Derivatives, the unique critical point, and the global Gaussian phase
bound. The latter follows from the tangent bound for the integral of the
decreasing function `f`, including the endpoint zero. -/
namespace LineSize.Profile

open Real Set Filter MeasureTheory
open scoped Topology

theorem hasDerivAt_Phi {u : ℝ} (hu : 0<u) : HasDerivAt Phi (PhiPrime u) u := by
  have hl := (hasDerivAt_id u).mul_const (Real.log 2)
  have hq := (hasDerivAt_id u).pow 2
  convert (hl.sub hq).add (hasDerivAt_I hu) using 1 <;> try rfl
  simp only [PhiPrime,Nat.cast_ofNat,mul_one,id_eq]
  ring

theorem deriv_Phi {u : ℝ} (hu : 0<u) : deriv Phi u=PhiPrime u :=
  (hasDerivAt_Phi hu).deriv

theorem hasDerivAt_PhiPrime {u : ℝ} (hu : 0<u) :
    HasDerivAt PhiPrime (-2-1/(Real.exp u-1)) u := by
  have h := ((hasDerivAt_const u (Real.log 2)).sub
    ((hasDerivAt_id u).const_mul 2)).add (hasDerivAt_f hu)
  convert h using 1 <;> first | rfl | ring

theorem hasDerivAt_deriv_Phi {u : ℝ} (hu : 0<u) :
    HasDerivAt (deriv Phi) (-2-1/(Real.exp u-1)) u := by
  apply (hasDerivAt_PhiPrime hu).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
  exact deriv_Phi hx

theorem deriv2_Phi {u : ℝ} (hu : 0<u) :
    deriv (deriv Phi) u = -2-1/(Real.exp u-1) :=
  (hasDerivAt_deriv_Phi hu).deriv

theorem deriv2_Phi_le {u : ℝ} (hu : 0<u) : deriv (deriv Phi) u≤-2 := by
  rw [deriv2_Phi hu]
  have hp : 0≤1/(Real.exp u-1) := div_nonneg (by norm_num) (exp_sub_one_pos hu).le
  linarith

theorem strictConcaveOn_Phi : StrictConcaveOn ℝ (Ioi 0) Phi := by
  apply strictConcaveOn_of_deriv2_neg' (convex_Ioi 0)
    (fun x hx => (hasDerivAt_Phi hx).continuousAt.continuousWithinAt)
  intro x hx
  change deriv (deriv Phi) x<0
  have h := deriv2_Phi_le hx
  linarith

theorem PhiPrime_u0 : PhiPrime u0=0 := by
  rw [PhiPrime,f_u0]
  unfold u0
  ring

theorem PhiPrime_strictAntiOn : StrictAntiOn PhiPrime (Ioi 0) := by
  intro x hx y hy hxy
  have h := f_strictAntiOn hx hy hxy
  unfold PhiPrime
  linarith

theorem critical_iff {u : ℝ} (hu : 0<u) : deriv Phi u=0 ↔ u=u0 := by
  rw [deriv_Phi hu]
  constructor
  · intro h
    rcases lt_trichotomy u u0 with hlt | heq | hgt
    · have hi := PhiPrime_strictAntiOn hu u0_pos hlt
      rw [PhiPrime_u0,h] at hi
      exact False.elim (lt_irrefl 0 hi)
    · exact heq
    · have hi := PhiPrime_strictAntiOn u0_pos hu hgt
      rw [PhiPrime_u0,h] at hi
      exact False.elim (lt_irrefl 0 hi)
  · rintro rfl
    exact PhiPrime_u0

noncomputable def h : ℝ := -deriv (deriv Phi) u0

theorem h_eq_three : h=3 := by
  rw [h,deriv2_Phi u0_pos,exp_u0]
  norm_num

theorem h_pos : 0<h := by rw [h_eq_three]; norm_num

theorem I_le_tangent {u : ℝ} (hu : 0≤ u) :
    I u≤ I u0+(u-u0)*u0 := by
  rcases le_total u0 u with hleft | hright
  · have hseg : IntervalIntegrable f volume u0 u :=
      (intervalIntegrable_f u0_pos.le).symm.trans (intervalIntegrable_f hu)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f u0_pos.le) hseg
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo hleft hseg
      (intervalIntegrable_const (c:=u0)) (fun x hx => by
        have hi := (f_strictAntiOn u0_pos (u0_pos.trans hx.1) hx.1).le
        simpa only [f_u0] using hi)
    change I u0+(∫ x in u0..u, f x)=I u at hadd
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hle
    linarith
  · have hseg : IntervalIntegrable f volume u u0 :=
      (intervalIntegrable_f hu).symm.trans (intervalIntegrable_f u0_pos.le)
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_f hu) hseg
    have hle := intervalIntegral.integral_mono_on_of_le_Ioo hright
      (intervalIntegrable_const (c:=u0)) hseg (fun x hx => by
        have hi := (f_strictAntiOn (hu.trans_lt hx.1) u0_pos hx.2).le
        simpa only [f_u0] using hi)
    change I u+(∫ x in u..u0, f x)=I u0 at hadd
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hle
    nlinarith

theorem Phi_le_gaussian {u : ℝ} (hu : 0≤ u) : Phi u≤ A-(u-u0)^2 := by
  have hi := I_le_tangent hu
  rw [I_u0] at hi
  unfold Phi u0 at *
  nlinarith

theorem Phi_lt_A {u : ℝ} (hu : 0≤ u) (hne : u≠u0) : Phi u<A := by
  have hb := Phi_le_gaussian hu
  have hp : 0<(u-u0)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

end LineSize.Profile

/-! Mean and variance identities from integration by parts with proved
endpoint limits. All identities concern the literal integral definitions. -/
namespace LineSize.Profile

open Real Set Filter MeasureTheory
open scoped Topology

noncomputable def meanIntegral (u : ℝ) : ℝ := ∫ x in 0..u, meanKernel x

@[simp] theorem meanIntegral_zero : meanIntegral 0=0 := by simp [meanIntegral]

theorem hasDerivAt_meanIntegral {u : ℝ} (hu : 0<u) :
    HasDerivAt meanIntegral (meanKernel u) u := by
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_meanKernel hu.le)
    measurable_meanKernel.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_meanKernel hu)

theorem tendsto_meanIntegral_zero : Tendsto meanIntegral (𝓝[>] 0) (𝓝 0) := by
  have hc := intervalIntegral.continuousWithinAt_primitive
    (f:=meanKernel) (a:=0) (b₁:=0) (b₂:=1) (b₀:=0) (μ:=volume)
    (by simp) (by simpa using intervalIntegrable_meanKernel (u:=1) (by norm_num))
  change Tendsto meanIntegral (𝓝[Icc 0 1] 0) (𝓝 (meanIntegral 0)) at hc
  rw [nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ)<1),meanIntegral_zero] at hc
  exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

theorem hasDerivAt_M {u : ℝ} (hu : 0<u) :
    HasDerivAt M (2*u+meanKernel u) u := by
  convert ((hasDerivAt_id u).pow 2).add (hasDerivAt_meanIntegral hu) using 1 <;> try rfl
  simp

theorem deriv_M {u : ℝ} (hu : 0<u) : deriv M u=2*u+meanKernel u :=
  (hasDerivAt_M hu).deriv

theorem hasDerivAt_I_sub_mul_f {u : ℝ} (hu : 0<u) :
    HasDerivAt (fun x : ℝ => I x-x*f x) (meanKernel u) u := by
  convert (hasDerivAt_I hu).sub ((hasDerivAt_id u).mul (hasDerivAt_f hu)) using 1 <;> try rfl
  simp only [meanKernel,id_eq]
  ring

theorem meanIntegral_eq_I_sub_mul_f {u : ℝ} (hu : 0<u) :
    meanIntegral u=I u-u*f u := by
  have hzero : Tendsto (fun x : ℝ => I x-x*f x) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_zero] using tendsto_I_zero.sub tendsto_mul_f_zero
  have hupper := (hasDerivAt_I_sub_mul_f hu).continuousAt.tendsto.mono_left
    (show 𝓝[<] u≤𝓝 u from nhdsWithin_le_nhds)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu
    (fun x hx => hasDerivAt_I_sub_mul_f hx.1)
    (intervalIntegrable_meanKernel hu.le) hzero hupper
  simpa only [sub_zero,meanIntegral] using hi

theorem M_eq_Phi_sub_mul_deriv {u : ℝ} (hu : 0≤ u) : M u=Phi u-u*deriv Phi u := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp
  · rw [deriv_Phi hu]
    change u^2+meanIntegral u=Phi u-u*PhiPrime u
    rw [meanIntegral_eq_I_sub_mul_f hu]
    unfold Phi PhiPrime
    ring

theorem M_u0 : M u0=A := by
  rw [M_eq_Phi_sub_mul_deriv u0_pos.le,Phi_u0,deriv_Phi u0_pos,PhiPrime_u0]
  ring

theorem deriv_M_u0 : deriv M u0=3*u0 := by
  rw [deriv_M u0_pos,meanKernel,exp_u0]
  ring

theorem hasDerivAt_mul_meanKernel {u : ℝ} (hu : 0<u) :
    HasDerivAt (fun x : ℝ => x*meanKernel x)
      (2*meanKernel u-varianceKernel u) u := by
  have hd := ne_of_gt (exp_sub_one_pos hu)
  have hh := ((hasDerivAt_id u).pow 2).div
    ((Real.hasDerivAt_exp u).sub_const 1) hd
  convert hh using 1 <;> try rfl
  · funext x
    change x*(x/(Real.exp x-1))=x^2/(Real.exp x-1)
    ring
  · simp only [Nat.cast_ofNat,mul_one,id_eq,Pi.pow_apply]
    unfold meanKernel varianceKernel
    field_simp; ring

theorem tendsto_mul_meanKernel_zero :
    Tendsto (fun x : ℝ => x*meanKernel x) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    continuousWithinAt_id
  apply squeeze_zero' _ _ hid
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_nonneg hx.le (meanKernel_nonneg hx.le)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (meanKernel_le_one hx.le) hx.le

theorem hasDerivAt_variancePrimitive {u : ℝ} (hu : 0<u) :
    HasDerivAt (fun x : ℝ => 2*meanIntegral x-x*meanKernel x) (varianceKernel u) u := by
  convert ((hasDerivAt_meanIntegral hu).const_mul 2).sub
    (hasDerivAt_mul_meanKernel hu) using 1 <;> first | rfl | ring

theorem V_eq_two_meanIntegral_sub {u : ℝ} (hu : 0<u) :
    V u=2*meanIntegral u-u*meanKernel u := by
  have hzero : Tendsto (fun x : ℝ => 2*meanIntegral x-x*meanKernel x)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,sub_zero] using
      (tendsto_meanIntegral_zero.const_mul 2).sub tendsto_mul_meanKernel_zero
  have hupper := (hasDerivAt_variancePrimitive hu).continuousAt.tendsto.mono_left
    (show 𝓝[<] u≤𝓝 u from nhdsWithin_le_nhds)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hu
    (fun x hx => hasDerivAt_variancePrimitive hx.1)
    (intervalIntegrable_varianceKernel hu.le) hzero hupper
  simpa only [sub_zero,V] using hi

theorem V_eq_two_M_sub_mul_deriv {u : ℝ} (hu : 0≤ u) : V u=2*M u-u*deriv M u := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · simp
  · rw [V_eq_two_meanIntegral_sub hu,deriv_M hu]
    change 2*meanIntegral u-u*meanKernel u=
      2*(u^2+meanIntegral u)-u*(2*u+meanKernel u)
    ring

theorem V_u0 : V u0=2*A-3*u0^2 := by
  rw [V_eq_two_M_sub_mul_deriv u0_pos.le,M_u0,deriv_M_u0]
  ring

noncomputable def V0 : ℝ := V u0

theorem V0_eq : V0=2*A-3*u0^2 := V_u0

theorem V0_pos : 0<V0 := V_pos u0_pos

theorem variance_constant_pos : 0<2*A-3*u0^2 := by
  rw [← V_u0]
  exact V_pos u0_pos

theorem saddle_variance_identity : h*V u0+(deriv M u0)^2=2*A*h := by
  rw [h_eq_three,V_u0,deriv_M_u0]
  ring

theorem mixed_variance_identity : V u0+(deriv M u0)^2/h=2*A := by
  rw [h_eq_three,V_u0,deriv_M_u0]
  ring

end LineSize.Profile

/-! Saddle value, curvature, mean, and variance identities. -/
namespace LineSize.Profile

/-- Exact saddle value, unique critical point, curvature, and the mean and
variance constants for the literal functions in the line-size argument. -/
theorem saddle_profile_exact :
    Phi u0=A ∧ (∀ u : ℝ, 0<u → (deriv Phi u=0 ↔ u=u0)) ∧ h=3 ∧
      M u0=A ∧ deriv M u0=3*u0 ∧ V u0=2*A-3*u0^2 ∧ 0<V u0 :=
  ⟨Phi_u0,fun _ hu => critical_iff hu,h_eq_three,M_u0,deriv_M_u0,V_u0,V_pos u0_pos⟩


end LineSize.Profile
end

noncomputable section
/-! Smooth extensions of the two geometric moment kernels. The literal
quotients in the profile have value zero at the origin; these extensions have
the correct continuous value one and the same interval integrals. -/
namespace LineSize.EulerKernel

open Real Set MeasureTheory Finset

def meanSmooth (x : ℝ) : ℝ := exp (-x) / meanExp x
def varianceSmooth (x : ℝ) : ℝ := exp (-x) / (meanExp x) ^ 2

@[simp] theorem meanSmooth_zero : meanSmooth 0 = 1 := by simp [meanSmooth]
@[simp] theorem varianceSmooth_zero : varianceSmooth 0 = 1 := by simp [varianceSmooth]

theorem meanSmooth_pos (x : ℝ) : 0 < meanSmooth x :=
  div_pos (Real.exp_pos _) (meanExp_pos x)

theorem varianceSmooth_pos (x : ℝ) : 0 < varianceSmooth x :=
  div_pos (Real.exp_pos _) (sq_pos_of_pos (meanExp_pos x))

theorem meanSmooth_contDiff (n : ℕ) : ContDiff ℝ n meanSmooth := by
  have he : ContDiff ℝ n (fun x : ℝ => exp (-x)) := contDiff_id.neg.exp
  exact he.div (meanExp_contDiff n) (fun x => (meanExp_pos x).ne')

theorem varianceSmooth_contDiff (n : ℕ) : ContDiff ℝ n varianceSmooth := by
  have he : ContDiff ℝ n (fun x : ℝ => exp (-x)) := contDiff_id.neg.exp
  exact he.div ((meanExp_contDiff n).pow 2) (fun x => pow_ne_zero _ (meanExp_pos x).ne')

theorem meanSmooth_eq {x : ℝ} (hx : 0 < x) : meanSmooth x = Profile.meanKernel x := by
  have he : exp x ≠ 0 := (Real.exp_pos x).ne'
  have hd : exp x - 1 ≠ 0 := (Profile.exp_sub_one_pos hx).ne'
  unfold meanSmooth Profile.meanKernel
  rw [meanExp_of_ne hx.ne', Real.exp_neg]
  field_simp

theorem varianceSmooth_eq {x : ℝ} (hx : 0 < x) :
    varianceSmooth x = Profile.varianceKernel x := by
  have he : exp x ≠ 0 := (Real.exp_pos x).ne'
  have hd : exp x - 1 ≠ 0 := (Profile.exp_sub_one_pos hx).ne'
  unfold varianceSmooth Profile.varianceKernel
  rw [meanExp_of_ne hx.ne', Real.exp_neg]
  field_simp

theorem integral_meanSmooth {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in 0..u, meanSmooth x) = ∫ x in 0..u, Profile.meanKernel x := by
  apply intervalIntegral.integral_congr_Ioo_of_le hu
  intro x hx
  exact meanSmooth_eq hx.1

theorem integral_varianceSmooth {u : ℝ} (hu : 0 ≤ u) :
    (∫ x in 0..u, varianceSmooth x) = Profile.V u := by
  apply intervalIntegral.integral_congr_Ioo_of_le hu
  intro x hx
  exact varianceSmooth_eq hx.1

def weightedMean (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range r, ((j : ℝ) + 1) / (exp (((j : ℝ) + 1) * t) - 1)

def weightedVariance (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range r, (((j : ℝ) + 1) ^ 2 * exp (((j : ℝ) + 1) * t)) /
    (exp (((j : ℝ) + 1) * t) - 1) ^ 2

theorem scaled_weightedMean (r : ℕ) {t : ℝ} (ht : 0 < t) :
    t * weightedMean r t = ∑ j ∈ range r, meanSmooth (((j : ℝ) + 1) * t) := by
  unfold weightedMean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [meanSmooth_eq (by positivity)]
  unfold Profile.meanKernel
  ring

theorem scaled_weightedVariance (r : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * weightedVariance r t =
      ∑ j ∈ range r, varianceSmooth (((j : ℝ) + 1) * t) := by
  unfold weightedVariance
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [varianceSmooth_eq (by positivity)]
  unfold Profile.varianceKernel
  ring

end LineSize.EulerKernel
end

noncomputable section
/-! Uniform finite Euler-product correction, with the literal product and
the exact factorial and smooth-integration remainders. -/
namespace LineSize.EulerKernel

open Real Set Filter MeasureTheory Finset
open scoped Topology

theorem regularIntegral_eq {u : ℝ} (hu : 0 < u) :
    regularIntegral u = u * log u - u + Profile.I u := by
  calc
    regularIntegral u = ∫ x in 0..u, log x + Profile.f x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hu.le
      intro x hx
      rw [smoothLog_eq hx.1]
      simp only [Profile.f, sub_eq_add_neg]
    _ = (∫ x in 0..u, log x) + (∫ x in 0..u, Profile.f x) :=
      intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log' (Profile.intervalIntegrable_f hu.le)
    _ = u * log u - u + Profile.I u := by
      rw [integral_log_from_zero]
      rfl

theorem logEuler_eq_regularSum {r : ℕ} {t : ℝ} (ht : 0 < t) :
    RectangleEuler.logEuler r t =
      regularSum r t - (log (r.factorial : ℝ) + (r : ℝ) * log t) := by
  have hterm (j : ℕ) :
      -log (1 - exp (-((j : ℝ) + 1) * t)) =
        smoothLog (((j : ℝ) + 1) * t) - log (((j : ℝ) + 1) * t) := by
    rw [smoothLog_eq (by positivity)]
    simp only [neg_mul]
    ring
  simp only [RectangleEuler.logEuler, hterm, sum_sub_distrib, sum_log_steps ht, regularSum]

def regularError (r : ℕ) (t : ℝ) : ℝ :=
  regularSum r t -
    (regularIntegral ((r : ℝ) * t) / t + smoothLog ((r : ℝ) * t) / 2)

def logMain (r : ℕ) (t : ℝ) : ℝ :=
  Profile.I ((r : ℝ) * t) / t +
    (log t - log (2 * Real.pi) - log (1 - exp (-((r : ℝ) * t)))) / 2

theorem logEuler_correction_exact {r : ℕ} {t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    RectangleEuler.logEuler r t = logMain r t + regularError r t - stirlingError r := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hu : 0 < (r : ℝ) * t := mul_pos hrpos ht
  rw [logEuler_eq_regularSum ht, log_factorial_stirling_exact hr]
  unfold logMain regularError
  rw [regularIntegral_eq hu, smoothLog_eq hu, Real.log_mul hrpos.ne' ht.ne']
  field_simp
  ring

theorem logEuler_correction_uniform {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < r → 0 < t →
      a ≤ (r : ℝ) * t → (r : ℝ) * t ≤ b →
      |RectangleEuler.logEuler r t - logMain r t| ≤ C * t := by
  obtain ⟨B, hB, hbound⟩ := regularSum_error_uniform hb
  refine ⟨B + 1 / (12 * a), by positivity, ?_⟩
  intro r t hr ht ha' hb'
  have hs : |stirlingError r| ≤ 1 / (12 * (r : ℝ)) := by
    rw [abs_of_nonneg (stirlingError_nonneg hr)]
    exact stirlingError_le hr
  have hrecip : 1 / (12 * (r : ℝ)) ≤ 1 / (12 * a) * t := by
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    rw [div_mul_eq_mul_div, one_mul]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  rw [logEuler_correction_exact hr ht]
  have heq : logMain r t + regularError r t - stirlingError r - logMain r t =
      regularError r t - stirlingError r := by ring
  rw [heq]
  calc
    _ ≤ |regularError r t| + |stirlingError r| := abs_sub _ _
    _ ≤ B * t + 1 / (12 * (r : ℝ)) := add_le_add (hbound r t hr ht hb') hs
    _ ≤ B * t + 1 / (12 * a) * t := add_le_add le_rfl hrecip
    _ = (B + 1 / (12 * a)) * t := by ring

def finiteProduct (r : ℕ) (t : ℝ) : ℝ :=
  ∏ j ∈ range r, (1 - exp (-((j : ℝ) + 1) * t))⁻¹

theorem finiteProduct_pos (r : ℕ) {t : ℝ} (ht : 0 < t) : 0 < finiteProduct r t := by
  apply Finset.prod_pos
  intro j hj
  apply inv_pos.mpr
  have h := Profile.one_sub_exp_neg_pos (show 0 < ((j : ℝ) + 1) * t by positivity)
  simpa only [neg_mul] using h

theorem exp_logEuler (r : ℕ) {t : ℝ} (ht : 0 < t) :
    exp (RectangleEuler.logEuler r t) = finiteProduct r t := by
  unfold RectangleEuler.logEuler finiteProduct
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j hj
  have hp : 0 < 1 - exp (-((j : ℝ) + 1) * t) := by
    simpa only [neg_mul] using
      Profile.one_sub_exp_neg_pos (show 0 < ((j : ℝ) + 1) * t by positivity)
  rw [Real.exp_neg, Real.exp_log hp]

theorem exp_logMain {r : ℕ} {t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    exp (logMain r t) = exp (Profile.I ((r : ℝ) * t) / t) *
      sqrt (t / (2 * Real.pi * (1 - exp (-((r : ℝ) * t))))) := by
  have hu : 0 < (r : ℝ) * t := mul_pos (Nat.cast_pos.mpr hr) ht
  have hp := Profile.one_sub_exp_neg_pos hu
  have hden : 0 < 2 * Real.pi * (1 - exp (-((r : ℝ) * t))) := by positivity
  have hquot : 0 < t / (2 * Real.pi * (1 - exp (-((r : ℝ) * t)))) := div_pos ht hden
  have hlog : (log t - log (2 * Real.pi) - log (1 - exp (-((r : ℝ) * t)))) / 2 =
      log (sqrt (t / (2 * Real.pi * (1 - exp (-((r : ℝ) * t)))))) := by
    rw [Real.log_sqrt hquot.le, Real.log_div ht.ne' hden.ne',
      Real.log_mul (by positivity : (2 : ℝ) * Real.pi ≠ 0) hp.ne']
    ring
  rw [logMain, Real.exp_add, hlog, Real.exp_log (Real.sqrt_pos.mpr hquot)]

theorem finiteProduct_correction_exact {r : ℕ} {t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    finiteProduct r t = exp (Profile.I ((r : ℝ) * t) / t) *
      sqrt (t / (2 * Real.pi * (1 - exp (-((r : ℝ) * t))))) *
        exp (regularError r t - stirlingError r) := by
  rw [← exp_logEuler r ht, logEuler_correction_exact hr ht,
    show logMain r t + regularError r t - stirlingError r =
      logMain r t + (regularError r t - stirlingError r) by ring,
    Real.exp_add, exp_logMain hr ht]

end LineSize.EulerKernel
end

noncomputable section
/-! Disjoint core codes. The bit records whether the boundary size occurs
in the tail; its unit is removed from the last gap. -/
namespace LineSize.TupleEncoding

open Finset

def codeTail (r b : ℕ) (T : Finset ℕ) : Finset ℕ := if b=1 then insert r T else T

def decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) : Finset ℕ :=
  TupleBuild.assemble r (CoreGaps.bumpLast r b (CoreGaps.extend r z)) (codeTail r b T)

theorem boundary_not_mem (r : ℕ) (T : Finset ℕ) (hT : T ⊆ Ico 3 r) : r ∉ T := by
  intro hr
  have hlt := (mem_Ico.mp (hT hr)).2
  omega

theorem codeTail_le (r b : ℕ) (T : Finset ℕ) (hT : T ⊆ Ico 3 r)
    (s : ℕ) (hs : s ∈ codeTail r b T) : s ≤ r := by
  by_cases hb : b=1
  · rw [codeTail,if_pos hb] at hs
    rcases mem_insert.mp hs with heq | hs
    · subst s
      exact le_rfl
    · exact (mem_Ico.mp (hT hs)).2.le
  · rw [codeTail,if_neg hb] at hs
    exact (mem_Ico.mp (hT hs)).2.le

theorem codeTail_ge_three (r b : ℕ) (T : Finset ℕ) (hr : 3 ≤ r) (hT : T ⊆ Ico 3 r)
    (s : ℕ) (hs : s ∈ codeTail r b T) : 3 ≤ s := by
  by_cases hb : b=1
  · rw [codeTail,if_pos hb] at hs
    rcases mem_insert.mp hs with heq | hs
    · subst s
      exact hr
    · exact (mem_Ico.mp (hT hs)).1
  · rw [codeTail,if_neg hb] at hs
    exact (mem_Ico.mp (hT hs)).1

theorem erase_codeTail (r b : ℕ) (T : Finset ℕ) (hT : T ⊆ Ico 3 r) :
    (codeTail r b T).erase r=T := by
  by_cases hb : b=1 <;> simp [codeTail,hb,boundary_not_mem r T hT]

theorem code_separated (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    TupleBuild.Separated r (CoreGaps.bumpLast r b (CoreGaps.extend r z)) (codeTail r b T) := by
  intro i hi s hs
  have hcore := TupleBuild.coreAt_bump_lower r b (CoreGaps.extend r z) i hi
  by_cases hb : b=1
  · have htail := codeTail_le r b T hT s hs
    omega
  · rw [codeTail,if_neg hb] at hs
    have htail := (mem_Ico.mp (hT hs)).2
    omega

theorem coreLength_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    tupleCoreLength (decode r b T z)=r :=
  TupleBuild.tupleCoreLength_assemble _ _ _ (code_separated r b T z hT) (codeTail_le r b T hT)

theorem tail_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    tupleTail (decode r b T z)=codeTail r b T :=
  TupleBuild.tupleTail_assemble _ _ _ (code_separated r b T z hT) (codeTail_le r b T hT)

theorem bit_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ)
    (hb : b ≤ 1) (hT : T ⊆ Ico 3 r) : tupleTailBit (decode r b T z)=b := by
  rw [tupleTailBit,coreLength_decode r b T z hT,tail_decode r b T z hT]
  by_cases hb1 : b=1
  · rw [codeTail,if_pos hb1,if_pos (mem_insert_self r T)]
    exact hb1.symm
  · rw [codeTail,if_neg hb1,if_neg (boundary_not_mem r T hT)]
    omega

theorem smallTail_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    tupleSmallTail (decode r b T z)=T := by
  rw [tupleSmallTail,coreLength_decode r b T z hT,tail_decode r b T z hT,erase_codeTail r b T hT]

theorem cost_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    tupleCost (decode r b T z)=r^2+r*b+∑ j : Fin r, (j.val+1)*z j := by
  have hcost := TupleBuild.tupleCost_assemble r (CoreGaps.bumpLast r b (CoreGaps.extend r z))
    (codeTail r b T) (code_separated r b T z hT) (codeTail_le r b T hT)
  rw [CoreGaps.weighted_bump,weighted_extend] at hcost
  change tupleCost (TupleBuild.assemble r (CoreGaps.bumpLast r b (CoreGaps.extend r z))
    (codeTail r b T))=r^2+r*b+∑ j : Fin r, (j.val+1)*z j
  omega

theorem large_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ)
    (hr : 3 ≤ r) (hT : T ⊆ Ico 3 r) : ∀ s ∈ decode r b T z, 3 ≤ s := by
  intro s hs
  change s ∈ (TupleBuild.coreList r (CoreGaps.bumpLast r b (CoreGaps.extend r z))++
    tupleValues (codeTail r b T)).toFinset at hs
  rcases List.mem_append.mp (List.mem_toFinset.mp hs) with hcore | htail
  · obtain ⟨i,hi,rfl⟩ := (TupleBuild.mem_coreList _ _ s).mp hcore
    have hbound := TupleBuild.coreAt_bump_lower r b (CoreGaps.extend r z) i hi
    omega
  · exact codeTail_ge_three r b T hr hT s ((mem_tupleValues _ _).mp htail)

theorem prefix_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ)
    (hT : T ⊆ Ico 3 r) (i : ℕ) (hi : i < r) :
    tupleAt (decode r b T z) i=TupleBuild.coreAt r (CoreGaps.bumpLast r b (CoreGaps.extend r z)) i :=
  TupleBuild.tupleAt_assemble_prefix _ _ _ (code_separated r b T z hT) i hi

theorem gaps_congr (r : ℕ) (y v : ℕ → ℕ) (h : ∀ i < r, y i=v i)
    (i : ℕ) (hi : i < r) : CoreGaps.gaps r y i=CoreGaps.gaps r v i := by
  by_cases hn : i+1 < r
  · simp only [CoreGaps.gaps,if_pos hn,h i hi,h (i+1) hn]
  · simp only [CoreGaps.gaps,if_neg hn,if_pos hi,h i hi]

theorem gapAt_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ)
    (hT : T ⊆ Ico 3 r) (i : ℕ) (hi : i < r) :
    tupleGapAt (decode r b T z) i=CoreGaps.bumpLast r b (CoreGaps.extend r z) i := by
  rw [tupleGapAt,coreLength_decode r b T z hT]
  have hpref : ∀ j < r, tupleAt (decode r b T z) j-j=
      CoreGaps.fromGaps r (CoreGaps.bumpLast r b (CoreGaps.extend r z)) j := by
    intro j hj
    rw [prefix_decode r b T z hT j hj,TupleBuild.coreAt,Nat.add_sub_cancel]
  exact (gaps_congr r _ _ hpref i hi).trans (CoreGaps.gaps_fromGaps r _ i hi)

theorem gapFun_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ) (hT : T ⊆ Ico 3 r) :
    tupleGapAt (decode r b T z)=CoreGaps.bumpLast r b (CoreGaps.extend r z) := by
  funext i
  by_cases hi : i < r
  · exact gapAt_decode r b T z hT i hi
  · have hge : tupleCoreLength (decode r b T z) ≤ i := by
      rw [coreLength_decode r b T z hT]
      omega
    rw [tupleGapAt_eq_zero_of_ge _ i hge,CoreGaps.bumpLast,
      if_neg (show ¬i+1=r by omega),CoreGaps.extend_ge r z i (by omega)]

theorem reducedExtension_decode (r b : ℕ) (T : Finset ℕ) (z : Fin r → ℕ)
    (hb : b ≤ 1) (hT : T ⊆ Ico 3 r) :
    CoreGaps.extend (tupleCoreLength (decode r b T z)) (tupleReducedGaps (decode r b T z))=
      CoreGaps.extend r z := by
  rw [tupleReducedGaps_extend,coreLength_decode r b T z hT,bit_decode r b T z hb hT,
    gapFun_decode r b T z hT,CoreGaps.lower_bump]

theorem decode_injective_fixed (r b c : ℕ) (T U : Finset ℕ) (z w : Fin r → ℕ)
    (hb : b ≤ 1) (hc : c ≤ 1) (hT : T ⊆ Ico 3 r) (hU : U ⊆ Ico 3 r)
    (heq : decode r b T z=decode r c U w) : b=c ∧ T=U ∧ z=w := by
  have hbit := congrArg tupleTailBit heq
  rw [bit_decode r b T z hb hT,bit_decode r c U w hc hU] at hbit
  have htail := congrArg tupleSmallTail heq
  rw [smallTail_decode r b T z hT,smallTail_decode r c U w hU] at htail
  have hgap := congrArg (fun S => CoreGaps.extend (tupleCoreLength S) (tupleReducedGaps S)) heq
  rw [reducedExtension_decode r b T z hb hT,reducedExtension_decode r c U w hc hU] at hgap
  have hz := congrArg (CoreGaps.restrict r) hgap
  simp only [CoreGaps.restrict_extend] at hz
  exact ⟨hbit,htail,hz⟩

theorem decode_actual (S : Finset ℕ) (hr : 0 < tupleCoreLength S) :
    decode (tupleCoreLength S) (tupleTailBit S) (tupleSmallTail S) (tupleReducedGaps S)=S :=
  TupleBuild.assemble_reduced_actual S hr

def TailChoice (r : ℕ) := {T : Finset ℕ // T ⊆ Ico 3 r}

def Code (r : ℕ) := Fin 2 × TailChoice r × (Fin r → ℕ)

def CoreTuple (r : ℕ) := {S : Finset ℕ // (∀ s ∈ S, 3 ≤ s) ∧ tupleCoreLength S=r}

def decodeCode (r : ℕ) (hr : 3 ≤ r) (c : Code r) : CoreTuple r :=
  ⟨decode r c.1.val c.2.1.val c.2.2,
    large_decode r c.1.val c.2.1.val c.2.2 hr c.2.1.property,
    coreLength_decode r c.1.val c.2.1.val c.2.2 c.2.1.property⟩

theorem decodeCode_injective (r : ℕ) (hr : 3 ≤ r) : Function.Injective (decodeCode r hr) := by
  rintro ⟨b,T,z⟩ ⟨c,U,w⟩ heq
  have hsets : decode r b.val T.val z=decode r c.val U.val w := congrArg Subtype.val heq
  obtain ⟨hbit,htail,hgap⟩ := decode_injective_fixed r b.val c.val T.val U.val z w
    (by have := b.isLt; omega) (by have := c.isLt; omega) T.property U.property hsets
  exact Prod.ext (Fin.ext hbit) (Prod.ext (Subtype.ext htail) hgap)

theorem decodeCode_surjective (r : ℕ) (hr : 3 ≤ r) : Function.Surjective (decodeCode r hr) := by
  rintro ⟨S,hlarge,hcore⟩
  subst r
  let b : Fin 2 := ⟨tupleTailBit S,by have := tupleTailBit_le_one S; omega⟩
  let T : TailChoice (tupleCoreLength S) := ⟨tupleSmallTail S,tupleSmallTail_subset S hlarge⟩
  refine ⟨(b,T,tupleReducedGaps S),?_⟩
  apply Subtype.ext
  exact decode_actual S (by omega)

/-- Every fixed core length at least three has a unique boundary bit,
small-tail subset, and unrestricted nonnegative gap vector. -/
def coreCodeEquiv (r : ℕ) (hr : 3 ≤ r) : Code r ≃ CoreTuple r :=
  Equiv.ofBijective (decodeCode r hr) ⟨decodeCode_injective r hr,decodeCode_surjective r hr⟩

theorem coreCodeEquiv_cost (r : ℕ) (hr : 3 ≤ r) (c : Code r) :
    tupleCost (coreCodeEquiv r hr c).val=
      r^2+r*c.1.val+∑ j : Fin r, (j.val+1)*c.2.2 j :=
  cost_decode r c.1.val c.2.1.val c.2.2 c.2.1.property

end LineSize.TupleEncoding
end

noncomputable section
/-! Finite real-plane carrier arrangements in general position, with no
unintended three-point line among their pair intersections. -/
namespace LineSize

structure Arrangement where
  carriers : Finset Carrier
  points : Finset Point
  slopes : ∀ c ∈ carriers, ∀ d ∈ carriers, c ≠ d → c.slope ≠ d.slope
  intersection_mem : ∀ c ∈ carriers, ∀ d ∈ carriers, c ≠ d → meet c d ∈ points
  point_source : ∀ p ∈ points, ∃ c ∈ carriers, ∃ d ∈ carriers, c ≠ d ∧ p = meet c d
  no_triple : ∀ c ∈ carriers, ∀ d ∈ carriers, ∀ e ∈ carriers,
    c ≠ d → c ≠ e → d ≠ e →
    ∀ p : Point, OnCarrier c p → OnCarrier d p → ¬OnCarrier e p
  no_extra : NoExtraLine carriers points

def Arrangement.empty : Arrangement where
  carriers := ∅
  points := ∅
  slopes := by simp
  intersection_mem := by simp
  point_source := by simp
  no_triple := by simp
  no_extra := by simp [NoExtraLine]

def Arrangement.add (A : Arrangement) (D : Carrier)
    (hslope : ∀ c ∈ A.carriers, D.slope ≠ c.slope)
    (havoid : ∀ p ∈ A.points, ¬OnCarrier D p)
    (hsafe : ∀ c ∈ A.carriers, ∀ p ∈ A.points, ∀ q ∈ A.points,
      carrierLine c ≠ line[ℝ, p, q] → meet D c ∉ line[ℝ, p, q]) : Arrangement := by
  classical
  have hD : D ∉ A.carriers := by
    intro hmem
    exact hslope D hmem rfl
  have hbad : ∀ c ∈ A.carriers, ∀ d ∈ A.carriers, c ≠ d →
      ∀ p : Point, OnCarrier D p → OnCarrier c p → OnCarrier d p → False := by
    intro c hc d hd hcd p hpD hpc hpd
    have hp := meet_unique c d (A.slopes c hc d hd hcd) p hpc hpd
    rw [hp] at hpD
    exact havoid _ (A.intersection_mem c hc d hd hcd) hpD
  refine {
    carriers := insert D A.carriers
    points := A.points ∪ A.carriers.image (meet D)
    slopes := ?_
    intersection_mem := ?_
    point_source := ?_
    no_triple := ?_
    no_extra := noExtraLine_insert A.carriers A.points D A.no_extra havoid hsafe }
  · intro c hc d hd hcd
    rcases Finset.mem_insert.mp hc with hcD | hcOld
    · subst c
      have hdOld := (Finset.mem_insert.mp hd).resolve_left hcd.symm
      exact hslope d hdOld
    · rcases Finset.mem_insert.mp hd with hdD | hdOld
      · subst d
        exact (hslope c hcOld).symm
      · exact A.slopes c hcOld d hdOld hcd
  · intro c hc d hd hcd
    rcases Finset.mem_insert.mp hc with hcD | hcOld
    · subst c
      have hdOld := (Finset.mem_insert.mp hd).resolve_left hcd.symm
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨d,hdOld,rfl⟩)
    · rcases Finset.mem_insert.mp hd with hdD | hdOld
      · subst d
        rw [meet_comm c D (hslope c hcOld).symm]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,hcOld,rfl⟩)
      · exact Finset.mem_union_left _ (A.intersection_mem c hcOld d hdOld hcd)
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨c,hc,d,hd,hcd,he⟩ := A.point_source p hp
      exact ⟨c,Finset.mem_insert_of_mem hc,d,Finset.mem_insert_of_mem hd,hcd,he⟩
    · obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      refine ⟨D,Finset.mem_insert_self _ _,c,Finset.mem_insert_of_mem hc,?_,rfl⟩
      intro he
      exact hD (he.symm ▸ hc)
  · intro c hc d hd e he hcd hce hde p hpc hpd hpe
    rcases Finset.mem_insert.mp hc with hcD | hcOld
    · subst c
      have hdOld := (Finset.mem_insert.mp hd).resolve_left hcd.symm
      have heOld := (Finset.mem_insert.mp he).resolve_left hce.symm
      exact hbad d hdOld e heOld hde p hpc hpd hpe
    · rcases Finset.mem_insert.mp hd with hdD | hdOld
      · subst d
        have heOld := (Finset.mem_insert.mp he).resolve_left hde.symm
        exact hbad c hcOld e heOld hce p hpd hpc hpe
      · rcases Finset.mem_insert.mp he with heD | heOld
        · subst e
          exact hbad c hcOld d hdOld hcd p hpe hpc hpd
        · exact A.no_triple c hcOld d hdOld e heOld hcd hce hde p hpc hpd hpe

@[simp] theorem Arrangement.add_carriers (A : Arrangement) (D : Carrier)
    (hslope : ∀ c ∈ A.carriers, D.slope ≠ c.slope)
    (havoid : ∀ p ∈ A.points, ¬OnCarrier D p)
    (hsafe : ∀ c ∈ A.carriers, ∀ p ∈ A.points, ∀ q ∈ A.points,
      carrierLine c ≠ line[ℝ, p, q] → meet D c ∉ line[ℝ, p, q]) :
    (A.add D hslope havoid hsafe).carriers = insert D A.carriers := rfl

theorem exists_arrangement (n : ℕ) : ∃ A : Arrangement, A.carriers.card = n := by
  induction n with
  | zero => exact ⟨Arrangement.empty,rfl⟩
  | succ n ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨D,hslope,havoid,hsafe⟩ :=
      exists_carrier_with_safe_crossings A.carriers A.points
    have hD : D ∉ A.carriers := by
      intro hd
      exact hslope D hd rfl
    refine ⟨A.add D hslope havoid hsafe,?_⟩
    rw [Arrangement.add_carriers,Finset.card_insert_of_notMem hD,hA]

end LineSize
end

noncomputable section
/-! Generic points fill a selected carrier without changing other carrier
counts or creating an unintended line with three points. -/
namespace LineSize

def carrierPoints (P : Finset Point) (D : Carrier) : Finset Point := by
  classical
  exact P.filter (OnCarrier D)

@[simp] theorem mem_carrierPoints (P : Finset Point) (D : Carrier) (p : Point) :
    p ∈ carrierPoints P D ↔ p ∈ P ∧ OnCarrier D p := by
  classical
  simp [carrierPoints]

theorem carrierPoints_card_insert_on (P : Finset Point) (D : Carrier) (x : Point)
    (hx : x ∉ P) (hon : OnCarrier D x) :
    (carrierPoints (insert x P) D).card = (carrierPoints P D).card+1 := by
  classical
  have hn : x ∉ carrierPoints P D := fun h => hx ((mem_carrierPoints P D x).mp h).1
  have he : carrierPoints (insert x P) D = insert x (carrierPoints P D) := by
    simp [carrierPoints,Finset.filter_insert,hon]
  rw [he,Finset.card_insert_of_notMem hn]

theorem carrierPoints_insert_off (P : Finset Point) (D : Carrier) (x : Point)
    (hoff : ¬OnCarrier D x) :
    carrierPoints (insert x P) D = carrierPoints P D := by
  classical
  simp [carrierPoints,Finset.filter_insert,hoff]

theorem noExtraLine_insert_point (C : Finset Carrier) (P : Finset Point) (x : Point)
    (hP : NoExtraLine C P)
    (hsafe : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → x ∈ line[ℝ,p,q] →
      ∃ c ∈ C, line[ℝ,p,q] = carrierLine c) :
    NoExtraLine C (insert x P) := by
  classical
  have oneNew : ∀ a b p q : Point, p ∈ P → q ∈ P → p ≠ q →
      p ∈ line[ℝ,a,b] → q ∈ line[ℝ,a,b] → x ∈ line[ℝ,a,b] →
      ∃ c ∈ C, line[ℝ,a,b] = carrierLine c := by
    intro a b p q hp hq hpq hpL hqL hxL
    have hL : line[ℝ,a,b] = line[ℝ,p,q] :=
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    obtain ⟨c,hc,he⟩ := hsafe p hp q hq hpq (hL ▸ hxL)
    exact ⟨c,hc,hL.trans he⟩
  intro a b p q r hp hq hr hpq hpr hqr hpL hqL hrL
  rcases Finset.mem_insert.mp hp with hpx | hpOld
  · subst p
    rcases Finset.mem_insert.mp hq with hqx | hqOld
    · exact (hpq hqx.symm).elim
    · rcases Finset.mem_insert.mp hr with hrx | hrOld
      · exact (hpr hrx.symm).elim
      · exact oneNew a b q r hqOld hrOld hqr hqL hrL hpL
  · rcases Finset.mem_insert.mp hq with hqx | hqOld
    · subst q
      rcases Finset.mem_insert.mp hr with hrx | hrOld
      · exact (hqr hrx.symm).elim
      · exact oneNew a b p r hpOld hrOld hpr hpL hrL hqL
    · rcases Finset.mem_insert.mp hr with hrx | hrOld
      · subst r
        exact oneNew a b p q hpOld hqOld hpq hpL hqL hrL
      · exact hP a b p q r hpOld hqOld hrOld hpq hpr hqr hpL hqL hrL

theorem exists_fill_point (C : Finset Carrier) (P : Finset Point) (D : Carrier)
    (hD : D ∈ C)
    (hslope : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → c.slope ≠ d.slope)
    (hP : NoExtraLine C P) :
    ∃ x : Point, OnCarrier D x ∧ x ∉ P ∧
      (∀ c ∈ C, c ≠ D → ¬OnCarrier c x) ∧ NoExtraLine C (insert x P) := by
  classical
  let F := P ∪ forbiddenCrossings P (graphPoint D 0) (graphPoint D 1) ∪
    (C.erase D).image (meet D)
  obtain ⟨x,hxD,hxF⟩ := exists_point_avoiding D F
  have hxP : x ∉ P := by
    intro hp
    exact hxF (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hxother : ∀ c ∈ C, c ≠ D → ¬OnCarrier c x := by
    intro c hc hcD hxc
    have he := meet_unique D c (hslope D hD c hc hcD.symm) x hxD hxc
    apply hxF
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨c,Finset.mem_erase.mpr ⟨hcD,hc⟩,he.symm⟩)
  refine ⟨x,hxD,hxP,hxother,noExtraLine_insert_point C P x hP ?_⟩
  intro p hp q hq hpq hxL
  by_cases he : carrierLine D = line[ℝ,p,q]
  · exact ⟨D,hD,he.symm⟩
  · apply False.elim
    apply hxF
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact secant_forbidden P (graphPoint D 0) (graphPoint D 1) p q x hp hq he
      ((mem_carrierLine D x).mpr hxD) hxL

theorem fill_carrier (C : Finset Carrier) (P : Finset Point) (D : Carrier)
    (hD : D ∈ C)
    (hslope : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → c.slope ≠ d.slope)
    (hP : NoExtraLine C P) (m : ℕ) :
    ∃ Q : Finset Point, P ⊆ Q ∧ Q.card = P.card+m ∧ NoExtraLine C Q ∧
      ∀ c ∈ C, (carrierPoints Q c).card =
        (carrierPoints P c).card + if c=D then m else 0 := by
  classical
  induction m with
  | zero =>
    refine ⟨P,Finset.Subset.refl _,by simp,hP,?_⟩
    intro c hc
    simp
  | succ m ih =>
    obtain ⟨Q,hPQ,hcard,hQ,hcounts⟩ := ih
    obtain ⟨x,hxD,hxQ,hxother,hnew⟩ := exists_fill_point C Q D hD hslope hQ
    refine ⟨insert x Q,?_,?_,hnew,?_⟩
    · exact hPQ.trans (Finset.subset_insert _ _)
    · rw [Finset.card_insert_of_notMem hxQ,hcard]
      omega
    · intro c hc
      by_cases he : c=D
      · subst c
        rw [carrierPoints_card_insert_on Q D x hxQ hxD,hcounts D hD]
        simp only [ite_true]
        omega
      · rw [carrierPoints_insert_off Q c x (hxother c hc he),hcounts c hc]
        simp [he]

end LineSize
end

noncomputable section
/-! Exact scalar identities for the saddle choice `sqrt(A/n)`.
These lemmas contain no assumptions about the line-size count. -/
namespace LineSize.CoefficientAsymptotic

open Real Filter
open scoped Topology

def scale (n : ℕ) : ℝ := Real.sqrt (Profile.A/(n : ℝ))

def normalizer (n : ℕ) : ℝ :=
  Real.sqrt (scale n)*Real.exp ((n : ℝ)*scale n+Profile.A/scale n)

def fourthRoot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

def normalizedConstant : ℝ := 3/(16*Real.sqrt Real.pi*Real.sqrt (6*Profile.A))

def sharpConstant : ℝ := 3/(16*Real.sqrt (6*Real.pi)*fourthRoot Profile.A)

def rate (n : ℕ) : ℝ :=
  Real.exp (2*Real.sqrt (Profile.A*(n : ℝ)))/fourthRoot (n : ℝ)

def sharpModel (n : ℕ) : ℝ := sharpConstant*rate n

theorem scale_nonneg (n : ℕ) : 0 ≤ scale n := Real.sqrt_nonneg _

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n :=
  Real.sqrt_pos.mpr (div_pos Profile.A_pos (Nat.cast_pos.mpr hn))

theorem scale_sq (n : ℕ) : (scale n)^2=Profile.A/(n : ℝ) :=
  Real.sq_sqrt (div_nonneg Profile.A_pos.le (Nat.cast_nonneg n))

theorem index_eq {n : ℕ} (hn : 0 < n) : (n : ℝ)=Profile.A/(scale n)^2 := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [scale_sq]
  field_simp [hnR,Profile.A_pos.ne']

theorem scale_tendsto_zero : Tendsto scale atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => Real.sqrt (Profile.A/(n : ℝ))) atTop (𝓝 0)
  simpa only [Real.sqrt_zero,Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_div_atTop_nhds_zero_nat Profile.A)

theorem sqrt_scale_tendsto_zero : Tendsto (fun n => Real.sqrt (scale n)) atTop (𝓝 0) := by
  simpa only [Real.sqrt_zero,Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp scale_tendsto_zero

theorem scale_eventually_pos : ∀ᶠ n : ℕ in atTop, 0 < scale n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact scale_pos hn

theorem scale_eventually_le_one : ∀ᶠ n : ℕ in atTop, scale n ≤ 1 :=
  (scale_tendsto_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
    (fun _ hn => hn.le)

theorem mul_scale_eq_sqrt {n : ℕ} (hn : 0 < n) :
    (n : ℝ)*scale n=Real.sqrt (Profile.A*(n : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  apply (sq_eq_sq₀ (mul_nonneg (Nat.cast_nonneg n) (scale_nonneg n))
    (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg Profile.A_pos.le (Nat.cast_nonneg n)),mul_pow,scale_sq]
  field_simp [hnR]

theorem exponent_eq {n : ℕ} (hn : 0 < n) :
    (n : ℝ)*scale n+Profile.A/scale n=2*Real.sqrt (Profile.A*(n : ℝ)) := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have ha : Profile.A=(n : ℝ)*(scale n)^2 := by
    rw [scale_sq]
    field_simp [hnR]
  have hquot : Profile.A/scale n=(n : ℝ)*scale n := by
    apply (div_eq_iff (scale_pos hn).ne').mpr
    calc
      Profile.A=(n : ℝ)*(scale n)^2 := ha
      _ = ((n : ℝ)*scale n)*scale n := by ring
  rw [hquot,mul_scale_eq_sqrt hn]
  ring

theorem fourthRoot_pos {x : ℝ} (hx : 0 < x) : 0 < fourthRoot x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

theorem fourthRoot_eq_rpow {x : ℝ} (hx : 0 ≤ x) : fourthRoot x=x^(1/4 : ℝ) := by
  rw [fourthRoot,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hx]
  norm_num

theorem sqrt_scale_mul_fourthRoot {n : ℕ} (hn : 0 < n) :
    Real.sqrt (scale n)*fourthRoot (n : ℝ)=fourthRoot Profile.A := by
  have hsn : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have hprod : scale n*Real.sqrt (n : ℝ)=Real.sqrt Profile.A := by
    rw [scale,Real.sqrt_div Profile.A_pos.le,div_mul_cancel₀ _ hsn]
  change Real.sqrt (scale n)*Real.sqrt (Real.sqrt (n : ℝ))=Real.sqrt (Real.sqrt Profile.A)
  rw [← Real.sqrt_mul (scale_nonneg n),hprod]

theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

theorem normalizer_pos {n : ℕ} (hn : 0 < n) : 0 < normalizer n :=
  mul_pos (Real.sqrt_pos.mpr (scale_pos hn)) (Real.exp_pos _)

theorem normalizer_mul_fourthRoot {n : ℕ} (hn : 0 < n) :
    normalizer n*fourthRoot (n : ℝ)=
      fourthRoot Profile.A*Real.exp (2*Real.sqrt (Profile.A*(n : ℝ))) := by
  rw [normalizer,exponent_eq hn]
  calc
    _ = (Real.sqrt (scale n)*fourthRoot (n : ℝ))*
        Real.exp (2*Real.sqrt (Profile.A*(n : ℝ))) := by ring
    _ = _ := by rw [sqrt_scale_mul_fourthRoot hn]

theorem rate_pos {n : ℕ} (hn : 0 < n) : 0 < rate n :=
  div_pos (Real.exp_pos _) (fourthRoot_pos (Nat.cast_pos.mpr hn))

theorem normalizer_div_rate {n : ℕ} (hn : 0 < n) :
    normalizer n/rate n=fourthRoot Profile.A := by
  apply (div_eq_iff (rate_pos hn).ne').mpr
  rw [rate,← mul_div_assoc]
  exact (eq_div_iff (fourthRoot_pos (Nat.cast_pos.mpr hn)).ne').mpr
    (normalizer_mul_fourthRoot hn)

theorem sharpConstant_pos : 0 < sharpConstant := by
  have hroot := fourthRoot_pos Profile.A_pos
  unfold sharpConstant
  positivity

theorem sharpConstant_eq_rpow :
    sharpConstant=3/(16*Real.sqrt (6*Real.pi)*Profile.A^(1/4 : ℝ)) := by
  rw [sharpConstant,fourthRoot_eq_rpow Profile.A_pos.le]

theorem normalizedConstant_mul_fourthRoot :
    normalizedConstant*fourthRoot Profile.A=sharpConstant := by
  have hroot : fourthRoot Profile.A ≠ 0 := (fourthRoot_pos Profile.A_pos).ne'
  have h6 : Real.sqrt 6 ≠ 0 := by positivity
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq : Real.sqrt Profile.A=(fourthRoot Profile.A)^2 :=
    (Real.sq_sqrt (Real.sqrt_nonneg Profile.A)).symm
  unfold normalizedConstant sharpConstant
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) Profile.A,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6) Real.pi,hsq]
  field_simp [hroot,h6,hpi]

theorem sharpModel_eq_rpow (n : ℕ) :
    sharpModel n=(3/(16*Real.sqrt (6*Real.pi)*Profile.A^(1/4 : ℝ)))*
      (n : ℝ)^(-(1/4 : ℝ))*Real.exp (2*Real.sqrt (Profile.A*(n : ℝ))) := by
  rw [sharpModel,sharpConstant_eq_rpow,rate,fourthRoot_eq_rpow (Nat.cast_nonneg n),
    Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
  ring

theorem half_normalizer_bound {n : ℕ} (hn : 0 < n) :
    (1/2 : ℝ)/normalizer n ≤ Real.sqrt (scale n)/(2*Profile.A) := by
  have ht := scale_pos hn
  have hnt : 0 ≤ (n : ℝ)*scale n := mul_nonneg (Nat.cast_nonneg n) ht.le
  have he : Profile.A/scale n ≤ Real.exp ((n : ℝ)*scale n+Profile.A/scale n) := by
    have h := Real.add_one_le_exp ((n : ℝ)*scale n+Profile.A/scale n)
    linarith
  have hb : Profile.A ≤ scale n*Real.exp ((n : ℝ)*scale n+Profile.A/scale n) := by
    simpa only [mul_comm] using (div_le_iff₀ ht).mp he
  apply (div_le_div_iff₀ (normalizer_pos hn) (mul_pos (by norm_num : (0 : ℝ) < 2) Profile.A_pos)).mpr
  calc
    (1/2 : ℝ)*(2*Profile.A)=Profile.A := by ring
    _ ≤ scale n*Real.exp ((n : ℝ)*scale n+Profile.A/scale n) := hb
    _ = Real.sqrt (scale n)*normalizer n := by
      rw [normalizer,← mul_assoc,← pow_two,Real.sq_sqrt ht.le]

theorem half_normalizer_tendsto_zero :
    Tendsto (fun n : ℕ => (1/2 : ℝ)/normalizer n) atTop (𝓝 0) := by
  have hupper : Tendsto (fun n : ℕ => Real.sqrt (scale n)/(2*Profile.A)) atTop (𝓝 0) := by
    simpa only [zero_div] using sqrt_scale_tendsto_zero.div_const (2*Profile.A)
  apply squeeze_zero'
    (Filter.Eventually.of_forall (fun n => div_nonneg (by norm_num) (normalizer_nonneg n)))
    ((eventually_gt_atTop (0 : ℕ)).mono (fun _ hn => half_normalizer_bound hn)) hupper

theorem t_div_one_sub_exp_neg_tendsto {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htne : ∀ᶠ k in l, t k ≠ 0) :
    Tendsto (fun k => t k/(1-Real.exp (-t k))) l (𝓝 1) := by
  have hm : Tendsto (fun k => EulerKernel.meanExp (t k)) l (𝓝 1) := by
    simpa only [EulerKernel.meanExp_zero,Function.comp_def] using
      (EulerKernel.meanExp_analyticAt 0).continuousAt.tendsto.comp ht
  have hi : Tendsto (fun k => (EulerKernel.meanExp (t k))⁻¹) l (𝓝 1) := by
    simpa only [inv_one] using hm.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  apply hi.congr'
  filter_upwards [htne] with k hk
  rw [EulerKernel.meanExp_of_ne hk,inv_div]

theorem scale_prefactor_tendsto_one :
    Tendsto (fun n : ℕ => scale n/(1-Real.exp (-scale n))) atTop (𝓝 1) :=
  t_div_one_sub_exp_neg_tendsto scale_tendsto_zero
    (scale_eventually_pos.mono (fun _ hn => hn.ne'))

end LineSize.CoefficientAsymptotic
end

noncomputable section
/-!
# The saddle's double-Gaussian normalization

The variance identity determines the integral of the double Gaussian.
-/


open MeasureTheory

namespace LineSize.GaussianIntegral

def saddleKernel (p : ℝ × ℝ) : ℂ :=
  kernel (3/2) (Profile.V0/2) (3*Profile.u0) p

theorem saddle_determinant :
    4*(3/2 : ℝ)*(Profile.V0/2)+(3*Profile.u0)^2 = 6*Profile.A := by
  rw [Profile.V0_eq]
  ring

theorem integrable_saddleKernel : Integrable saddleKernel (volume.prod volume) :=
  integrable_kernel (by norm_num : (0 : ℝ) < 3/2)
    (half_pos Profile.V0_pos) (3*Profile.u0)

theorem iterated_saddleKernel :
    (∫ y : ℝ, ∫ x : ℝ, saddleKernel (y,x)) =
      ((2*Real.pi/Real.sqrt (6*Profile.A) : ℝ) : ℂ) := by
  have h := iterated_integral (by norm_num : (0 : ℝ) < 3/2)
    (half_pos Profile.V0_pos) (3*Profile.u0)
  rw [saddle_determinant] at h
  exact h

theorem integral_saddleKernel :
    (∫ p : ℝ × ℝ, saddleKernel p ∂(volume.prod volume)) =
      ((2*Real.pi/Real.sqrt (6*Profile.A) : ℝ) : ℂ) := by
  rw [integral_prod _ integrable_saddleKernel]
  exact iterated_saddleKernel

theorem saddle_normalization_pos : 0 < 2*Real.pi/Real.sqrt (6*Profile.A) := by
  apply div_pos (by positivity)
  exact Real.sqrt_pos.2 (mul_pos (by norm_num) Profile.A_pos)

theorem saddle_iterated_integral_literal :
    (∫ y : ℝ, ∫ x : ℝ,
      Complex.exp (((-(3/2 : ℝ)*x^2-(Profile.V0/2)*y^2 : ℝ) : ℂ) +
        Complex.I * ((3*Profile.u0*y*x : ℝ) : ℂ))) =
      ((2*Real.pi/Real.sqrt (6*Profile.A) : ℝ) : ℂ) := by
  simpa only [saddleKernel, kernel] using iterated_saddleKernel

end LineSize.GaussianIntegral
end

noncomputable section
/-! Local saddle limits for the actual profile. The scaled arguments may
vary along an arbitrary filter, so the results apply to moving lattice cells. -/
namespace LineSize.Saddle

open Real Set Filter MeasureTheory
open LineSize.Profile
open scoped Topology ContDiff

theorem f_contDiffOn : ContDiffOn ℝ ∞ Profile.f (Ioi 0) := by
  have h : ContDiffOn ℝ ∞ (fun x : ℝ => 1 - exp (-x)) (Ioi 0) := by fun_prop
  exact (h.log (fun x hx => (one_sub_exp_neg_pos hx).ne')).neg

theorem I_contDiffOn : ContDiffOn ℝ ∞ Profile.I (Ioi 0) := by
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).mpr
  refine ⟨fun x hx => (hasDerivAt_I hx).differentiableAt.differentiableWithinAt, ?_⟩
  exact f_contDiffOn.congr (fun x hx => (hasDerivAt_I hx).deriv)

theorem Phi_contDiffOn : ContDiffOn ℝ ∞ Phi (Ioi 0) := by
  exact ((contDiffOn_id.mul contDiffOn_const).sub (contDiffOn_id.pow 2)).add I_contDiffOn

theorem iteratedDerivWithin_Phi_u0 (n : ℕ) :
    iteratedDerivWithin n Phi (Ioi 0) u0 = iteratedDeriv n Phi u0 := by
  have hc : ContDiffAt ℝ n Phi u0 :=
    ((Phi_contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (n : ℕ∞) ≤ ⊤))) u0 u0_pos).contDiffAt (Ioi_mem_nhds u0_pos)
  exact iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioi.uniqueDiffOn hc u0_pos

theorem Phi_taylor_two (x : ℝ) :
    taylorWithinEval Phi 2 (Ioi 0) u0 x = A - (3 / 2 : ℝ) * (x - u0) ^ 2 := by
  have hd1 : deriv Phi u0 = 0 := by rw [deriv_Phi u0_pos, PhiPrime_u0]
  have hd2 : deriv (deriv Phi) u0 = -3 := by
    have h := h_eq_three
    unfold Profile.h at h
    linarith
  rw [taylorWithinEval_succ Phi 1, taylorWithinEval_succ Phi 0, taylor_within_zero_eval]
  rw [iteratedDerivWithin_Phi_u0, iteratedDerivWithin_Phi_u0]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, smul_eq_mul,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, Phi_u0, hd1, hd2]
  ring

def phaseRemainder (u : ℝ) : ℝ :=
  (Phi u - A + (3 / 2 : ℝ) * (u - u0) ^ 2) / (u - u0) ^ 2

theorem phaseRemainder_tendsto : Tendsto phaseRemainder (𝓝 u0) (𝓝 0) := by
  have h := Real.taylor_tendsto (f := Phi) (n := 2) (convex_Ioi (0 : ℝ)) u0_pos
    (Phi_contDiffOn.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds u0_pos)] at h
  change Tendsto (fun u => (Phi u - A + (3 / 2 : ℝ) * (u - u0) ^ 2) /
    (u - u0) ^ 2) (𝓝 u0) (𝓝 0)
  apply h.congr'
  filter_upwards [] with u
  rw [Phi_taylor_two]
  ring

theorem phaseRemainder_identity (u : ℝ) :
    Phi u - A = phaseRemainder u * (u - u0) ^ 2 - (3 / 2 : ℝ) * (u - u0) ^ 2 := by
  by_cases hu : u = u0
  · subst u
    simp [Phi_u0]
  · unfold phaseRemainder
    rw [div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hu))]
    ring

theorem phase_scaled_identity {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (Phi (u0 + sqrt t * z) - A) / t =
      phaseRemainder (u0 + sqrt t * z) * z ^ 2 - (3 / 2 : ℝ) * z ^ 2 := by
  rw [phaseRemainder_identity]
  have hs : (u0 + sqrt t * z - u0) ^ 2 = t * z ^ 2 := by
    rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt ht.le]
  rw [hs]
  field_simp

theorem scaled_argument_tendsto {α : Type*} {l : Filter α} {t z : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hz : Tendsto z l (𝓝 z0)) :
    Tendsto (fun k => u0 + sqrt (t k) * z k) l (𝓝 u0) := by
  have hc : Tendsto (fun _ : α => u0) l (𝓝 u0) := tendsto_const_nhds
  have h := hc.add (((Real.continuous_sqrt.tendsto 0).comp ht).mul hz)
  simpa only [Real.sqrt_zero, zero_mul, add_zero, Function.comp_apply] using h

theorem phase_scaled_tendsto {α : Type*} {l : Filter α} {t z : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto z l (𝓝 z0)) :
    Tendsto (fun k => (Phi (u0 + sqrt (t k) * z k) - A) / t k)
      l (𝓝 (-(3 / 2 : ℝ) * z0 ^ 2)) := by
  have hu := scaled_argument_tendsto ht hz
  have he := phaseRemainder_tendsto.comp hu
  have hc : Tendsto (fun _ : α => (3 / 2 : ℝ)) l (𝓝 (3 / 2 : ℝ)) := tendsto_const_nhds
  have hlim := (he.mul (hz.pow 2)).sub (hc.mul (hz.pow 2))
  have hlim' : Tendsto
      (fun k => phaseRemainder (u0 + sqrt (t k) * z k) * z k ^ 2 -
        (3 / 2 : ℝ) * z k ^ 2) l (𝓝 (-(3 / 2 : ℝ) * z0 ^ 2)) := by
    simpa only [zero_mul, zero_sub, neg_mul, Function.comp_apply] using hlim
  apply hlim'.congr'
  filter_upwards [htpos] with k hk
  exact (phase_scaled_identity hk (z k)).symm

theorem meanSlope_tendsto : Tendsto (dslope M u0) (𝓝 u0) (𝓝 (3 * u0)) := by
  have hc := continuousAt_dslope_same.mpr (hasDerivAt_M u0_pos).differentiableAt
  simpa only [dslope_same, deriv_M_u0] using hc.tendsto

theorem mean_scaled_identity {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (M (u0 + sqrt t * z) - A) / sqrt t =
      z * dslope M u0 (u0 + sqrt t * z) := by
  have h := sub_smul_dslope M u0 (u0 + sqrt t * z)
  rw [smul_eq_mul, M_u0, add_sub_cancel_left] at h
  apply (div_eq_iff (Real.sqrt_pos.mpr ht).ne').mpr
  nlinarith [h]

theorem mean_scaled_tendsto {α : Type*} {l : Filter α} {t z : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto z l (𝓝 z0)) :
    Tendsto (fun k => (M (u0 + sqrt (t k) * z k) - A) / sqrt (t k))
      l (𝓝 (z0 * (3 * u0))) := by
  have hs := meanSlope_tendsto.comp (scaled_argument_tendsto ht hz)
  apply (hz.mul hs).congr'
  filter_upwards [htpos] with k hk
  exact (mean_scaled_identity hk (z k)).symm

theorem hasDerivAt_V {u : ℝ} (hu : 0 < u) : HasDerivAt V (varianceKernel u) u := by
  exact intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_varianceKernel hu.le)
    measurable_varianceKernel.stronglyMeasurable.stronglyMeasurableAtFilter
    (continuousAt_varianceKernel hu)

theorem variance_scaled_tendsto {α : Type*} {l : Filter α} {t z : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hz : Tendsto z l (𝓝 z0)) :
    Tendsto (fun k => V (u0 + sqrt (t k) * z k)) l (𝓝 V0) :=
  (hasDerivAt_V u0_pos).continuousAt.tendsto.comp (scaled_argument_tendsto ht hz)

end LineSize.Saddle
end

noncomputable section
/-! Uniform Riemann errors for the literal geometric mean and variance.
The smooth values at zero are used only to justify quadrature; all sampled
arguments are strictly positive and agree with the literal quotients. -/
namespace LineSize.EulerKernel

open Real Set MeasureTheory Finset
open scoped Interval

def rightSum (f : ℝ → ℝ) (r : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range r, f (((j : ℝ) + 1) * t)

theorem trapezoidal_rightSum (f : ℝ → ℝ) {r : ℕ} (hr : 0 < r) (t : ℝ) :
    trapezoidal_integral f r 0 ((r : ℝ) * t) =
      t * (rightSum f r t - (f ((r : ℝ) * t) - f 0) / 2) := by
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have harg (j : ℕ) :
      ((j : ℝ) + 1) * ((r : ℝ) * t) / (r : ℝ) = ((j : ℝ) + 1) * t := by
    field_simp [hr0]
  have hstep : ((r : ℝ) * t) / (r : ℝ) = t := by field_simp [hr0]
  have hsplit : rightSum f r t =
      (∑ j ∈ range (r - 1), f (((j : ℝ) + 1) * t)) + f ((r : ℝ) * t) := by
    unfold rightSum
    conv_lhs => rw [← Nat.sub_one_add_one_eq_of_pos hr]
    rw [sum_range_succ]
    congr 1
    congr 1
    simp only [Nat.cast_sub hr, Nat.cast_one, sub_add_cancel]
  simp only [trapezoidal_integral, sub_zero, zero_add, hstep, harg]
  rw [hsplit]
  ring

theorem rightSum_error_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {r : ℕ} {t D : ℝ} (hr : 0 < r) (ht : 0 < t) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ Icc 0 ((r : ℝ) * t), |iteratedDeriv 2 f x| ≤ D) :
    |t * rightSum f r t - ∫ x in 0..((r : ℝ) * t), f x| ≤
      (r : ℝ) * t ^ 3 * D / 12 + t * |f ((r : ℝ) * t) - f 0| / 2 := by
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hu : 0 < (r : ℝ) * t := mul_pos hrpos ht
  have hbound' : ∀ x,
      |iteratedDerivWithin 2 f (uIcc 0 ((r : ℝ) * t)) x| ≤ D := by
    rw [uIcc_of_le hu.le]
    intro x
    by_cases hx : x ∈ Icc 0 ((r : ℝ) * t)
    · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hu) hf.contDiffAt hx]
      exact hbound x hx
    · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
        (by rwa [closure_Icc]), abs_zero]
      exact hD
  have herr := trapezoidal_error_le_of_c2
    (f := f) (a := 0) (b := (r : ℝ) * t) hf.contDiffOn hbound' hr
  rw [trapezoidal_error, trapezoidal_rightSum f hr] at herr
  simp only [sub_zero, abs_of_pos hu] at herr
  have hright : ((r : ℝ) * t) ^ 3 * D / (12 * (r : ℝ) ^ 2) =
      (r : ℝ) * t ^ 3 * D / 12 := by
    field_simp
  rw [hright] at herr
  have hid : t * rightSum f r t - (∫ x in 0..((r : ℝ) * t), f x) =
      (t * (rightSum f r t - (f ((r : ℝ) * t) - f 0) / 2) -
        (∫ x in 0..((r : ℝ) * t), f x)) +
      t * (f ((r : ℝ) * t) - f 0) / 2 := by ring
  rw [hid]
  calc
    _ ≤ |t * (rightSum f r t - (f ((r : ℝ) * t) - f 0) / 2) -
        (∫ x in 0..((r : ℝ) * t), f x)| +
        |t * (f ((r : ℝ) * t) - f 0) / 2| := abs_add_le _ _
    _ ≤ (r : ℝ) * t ^ 3 * D / 12 + t * |f ((r : ℝ) * t) - f 0| / 2 := by
      rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add herr le_rfl

theorem rightSum_error_uniform {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < t → t ≤ 1 → (r : ℝ) * t ≤ b →
      |t * rightSum f r t - ∫ x in 0..((r : ℝ) * t), f x| ≤ C * t := by
  obtain ⟨B, hBbound⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨D, hDbound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ContDiff.continuous_iteratedDeriv' 2 hf).continuousOn
  have hzero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hBbound 0 hzero)
  have hD : 0 ≤ D := (norm_nonneg _).trans (hDbound 0 hzero)
  refine ⟨b * D / 12 + B + 1, by positivity, ?_⟩
  intro r t ht ht1 hu
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa [rightSum] using
      (show (0 : ℝ) ≤ (b * D / 12 + B + 1) * t by positivity)
  have hrt : 0 ≤ (r : ℝ) * t := by positivity
  have hend : |f ((r : ℝ) * t) - f 0| ≤ 2 * B := by
    have h1 : |f ((r : ℝ) * t)| ≤ B := by
      simpa only [Real.norm_eq_abs] using hBbound ((r : ℝ) * t) ⟨hrt, hu⟩
    have h0 : |f 0| ≤ B := by simpa only [Real.norm_eq_abs] using hBbound 0 hzero
    exact (abs_sub _ _).trans (by linarith)
  have herr := rightSum_error_bound hf hr ht hD (fun x hx => by
    simpa only [Real.norm_eq_abs] using hDbound x ⟨hx.1, hx.2.trans hu⟩)
  have hquadratic : t ^ 2 ≤ t := by nlinarith
  calc
    _ ≤ (r : ℝ) * t ^ 3 * D / 12 + t * |f ((r : ℝ) * t) - f 0| / 2 := herr
    _ = ((r : ℝ) * t) * t ^ 2 * D / 12 + t * |f ((r : ℝ) * t) - f 0| / 2 := by ring
    _ ≤ b * t * D / 12 + t * (2 * B) / 2 := by gcongr
    _ ≤ (b * D / 12 + B + 1) * t := by nlinarith

theorem weightedMean_error_uniform {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < t → t ≤ 1 → (r : ℝ) * t ≤ b →
      |t ^ 2 * weightedMean r t -
        (∫ x in 0..((r : ℝ) * t), Profile.meanKernel x)| ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := rightSum_error_uniform (meanSmooth_contDiff 2) hb
  refine ⟨C, hC, ?_⟩
  intro r t ht ht1 hu
  have h := hbound r t ht ht1 hu
  rw [integral_meanSmooth (by positivity)] at h
  have hid : t ^ 2 * weightedMean r t = t * rightSum meanSmooth r t := by
    rw [pow_two, mul_assoc, scaled_weightedMean r ht]
    rfl
  rw [hid]
  exact h

theorem weightedVariance_error_uniform {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < t → t ≤ 1 → (r : ℝ) * t ≤ b →
      |t ^ 3 * weightedVariance r t - Profile.V ((r : ℝ) * t)| ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := rightSum_error_uniform (varianceSmooth_contDiff 2) hb
  refine ⟨C, hC, ?_⟩
  intro r t ht ht1 hu
  have h := hbound r t ht ht1 hu
  rw [integral_varianceSmooth (by positivity)] at h
  have hid : t ^ 3 * weightedVariance r t = t * rightSum varianceSmooth r t := by
    calc
      _ = t * (t ^ 2 * weightedVariance r t) := by ring
      _ = t * rightSum varianceSmooth r t := by rw [scaled_weightedVariance r ht]; rfl
  rw [hid]
  exact h

end LineSize.EulerKernel
end

noncomputable section
/-! The literal finite product of geometric characteristic factors.
The logarithmic representation uses the principal logarithm of each
nonzero factor separately, so no assertion about a logarithm of a product
or its branch is required. -/
namespace LineSize.Geometric

open Real Finset

def parameter (j : ℕ) (t : ℝ) : ℝ := exp (-t * ((j : ℝ) + 1))

theorem parameter_pos (j : ℕ) (t : ℝ) : 0 < parameter j t := Real.exp_pos _

theorem parameter_lt_one (j : ℕ) {t : ℝ} (ht : 0 < t) : parameter j t < 1 := by
  unfold parameter
  rw [Real.exp_lt_one_iff]
  have hj : 0 < (j : ℝ) + 1 := by positivity
  nlinarith

theorem parameter_mean (j : ℕ) {t : ℝ} (ht : 0 < t) :
    parameter j t / (1 - parameter j t) =
      1 / (exp (((j : ℝ) + 1) * t) - 1) := by
  have hx : 0 < ((j : ℝ) + 1) * t := by positivity
  have he : exp (((j : ℝ) + 1) * t) ≠ 0 := (Real.exp_pos _).ne'
  have hd : exp (((j : ℝ) + 1) * t) - 1 ≠ 0 :=
    (Profile.exp_sub_one_pos hx).ne'
  unfold parameter
  rw [show -t * ((j : ℝ) + 1) = -(((j : ℝ) + 1) * t) by ring, Real.exp_neg]
  field_simp

theorem parameter_variance (j : ℕ) {t : ℝ} (ht : 0 < t) :
    parameter j t / (1 - parameter j t) ^ 2 =
      exp (((j : ℝ) + 1) * t) / (exp (((j : ℝ) + 1) * t) - 1) ^ 2 := by
  have hx : 0 < ((j : ℝ) + 1) * t := by positivity
  have he : exp (((j : ℝ) + 1) * t) ≠ 0 := (Real.exp_pos _).ne'
  have hd : exp (((j : ℝ) + 1) * t) - 1 ≠ 0 :=
    (Profile.exp_sub_one_pos hx).ne'
  unfold parameter
  rw [show -t * ((j : ℝ) + 1) = -(((j : ℝ) + 1) * t) by ring, Real.exp_neg]
  field_simp

theorem parameter_mean_le (j : ℕ) {t : ℝ} (ht : 0 < t) :
    parameter j t / (1 - parameter j t) ≤ 1 / (((j : ℝ) + 1) * t) := by
  rw [parameter_mean j ht]
  apply one_div_le_one_div_of_le (by positivity)
  have h := Real.add_one_le_exp (((j : ℝ) + 1) * t)
  linarith

theorem parameter_perturbation_le (j : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    ‖perturbation (parameter j t) (((j : ℝ) + 1) * theta)‖ ≤ |theta| / t := by
  have hj : 0 < (j : ℝ) + 1 := by positivity
  calc
    _ ≤ (parameter j t / (1 - parameter j t)) * |((j : ℝ) + 1) * theta| :=
      perturbation_norm (parameter_pos j t).le (parameter_lt_one j ht) _
    _ ≤ (1 / (((j : ℝ) + 1) * t)) * |((j : ℝ) + 1) * theta| :=
      mul_le_mul_of_nonneg_right (parameter_mean_le j ht) (abs_nonneg _)
    _ = |theta| / t := by
      rw [abs_mul, abs_of_pos hj]
      field_simp

def characteristic (r : ℕ) (t theta : ℝ) : ℂ :=
  ∏ j ∈ range r, scalarFactor (parameter j t) (((j : ℝ) + 1) * theta)

def logarithm (r : ℕ) (t theta : ℝ) : ℂ :=
  ∑ j ∈ range r, Complex.log (scalarFactor (parameter j t) (((j : ℝ) + 1) * theta))

theorem characteristic_ne_zero (r : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    characteristic r t theta ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _hj
  exact scalarFactor_ne_zero (parameter_pos j t).le (parameter_lt_one j ht) _

theorem exp_logarithm (r : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    Complex.exp (logarithm r t theta) = characteristic r t theta := by
  unfold logarithm characteristic
  rw [Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _hj
  exact Complex.exp_log (scalarFactor_ne_zero (parameter_pos j t).le
    (parameter_lt_one j ht) _)

theorem characteristic_norm (r : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    ‖characteristic r t theta‖ =
      ∏ j ∈ range r, Fourier.geometricMajorant
        (exp (-t * ((j : ℝ) + 1))) (((j : ℝ) + 1) * theta) := by
  unfold characteristic
  rw [norm_prod]
  apply Finset.prod_congr rfl
  intro j _hj
  exact scalarFactor_norm_majorant (parameter_pos j t).le (parameter_lt_one j ht) _

theorem characteristic_norm_le_one (r : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    ‖characteristic r t theta‖ ≤ 1 := by
  rw [characteristic_norm r ht]
  apply Finset.prod_le_one
  · intro j _hj
    exact (Fourier.geometricMajorant_pos (Real.exp_pos _).le).le
  · intro j _hj
    exact Fourier.geometricMajorant_le_one (Real.exp_pos _).le

theorem characteristic_continuous (r : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (characteristic r t) := by
  unfold characteristic
  apply continuous_finsetProd
  intro j _hj
  exact (scalarFactor_continuous (parameter_pos j t).le (parameter_lt_one j ht)).comp
    (continuous_const.mul continuous_id)

end LineSize.Geometric
end

noncomputable section
/-! Bounds for the literal positive core weights. The finite Euler sum is
compared with its own truncated integral, preserving the global saddle
profile needed outside a fixed compact interval. -/
namespace LineSize.EulerKernel

open Real Set MeasureTheory Finset

/- adapted from `right_riemann_le_lintegral` in oeis-a000041.R1.H2.R1.H2.lean -/
private lemma right_riemann_le_lintegral {f : ℝ → ℝ} (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hf_nn : ∀ x > 0, 0 ≤ f x) {t : ℝ} (ht : 0 < t) (M : ℕ) :
    ENNReal.ofReal (t * ∑ m ∈ Finset.range M, f (((m + 1 : ℕ) : ℝ) * t)) ≤
      ∫⁻ x in Set.Ioc (0 : ℝ) ((M : ℝ) * t), ENNReal.ofReal (f x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add,
      ENNReal.ofReal_add (mul_nonneg ht.le (Finset.sum_nonneg fun m _ => hf_nn _ (by positivity)))
        (mul_nonneg ht.le (hf_nn _ (by positivity)))]
    have hsplit : Set.Ioc (0 : ℝ) (((M + 1 : ℕ) : ℝ) * t) =
        Set.Ioc (0 : ℝ) ((M : ℝ) * t) ∪ Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t) := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union]
      have hle : (M : ℝ) * t ≤ ((M + 1 : ℕ) : ℝ) * t := by
        apply mul_le_mul_of_nonneg_right _ ht.le; exact_mod_cast Nat.le_succ M
      constructor
      · intro ⟨h0, h1⟩
        by_cases hx : x ≤ (M : ℝ) * t
        · exact Or.inl ⟨h0, hx⟩
        · exact Or.inr ⟨lt_of_not_ge hx, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
        · exact ⟨h0, h1.trans hle⟩
        · exact ⟨lt_of_le_of_lt (by positivity) h0, h1⟩
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((M : ℝ) * t)) (Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t)) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge hx1.2 hx2.1
    rw [hsplit, MeasureTheory.lintegral_union measurableSet_Ioc hdisj]
    refine add_le_add ih ?_
    have hconst : ENNReal.ofReal (t * f (((M + 1 : ℕ) : ℝ) * t)) =
        ∫⁻ _ in Set.Ioc ((M : ℝ) * t) (((M + 1 : ℕ) : ℝ) * t), ENNReal.ofReal (f (((M + 1 : ℕ) : ℝ) * t)) := by
      rw [MeasureTheory.setLIntegral_const, Real.volume_Ioc]
      rw [show ((M + 1 : ℕ) : ℝ) * t - (M : ℝ) * t = t by push_cast; ring]
      rw [← ENNReal.ofReal_mul (hf_nn _ (by positivity)), mul_comm]
    rw [hconst]
    refine MeasureTheory.lintegral_mono_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    have hxpos : 0 < x := lt_of_le_of_lt (by positivity) hx.1
    exact ENNReal.ofReal_le_ofReal (hf_anti hxpos (Set.mem_Ioi.mpr (by positivity)) hx.2)

private theorem scaled_right_riemann {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0))
    (hf_nonneg : ∀ x > 0, 0 ≤ f x) (r : ℕ) {t : ℝ} (ht : 0 < t)
    (hi : IntervalIntegrable f volume 0 ((r : ℝ) * t)) :
    ∑ j ∈ range r, f (((j + 1 : ℕ) : ℝ) * t) ≤
      (∫ x in 0..(r : ℝ) * t, f x) / t := by
  have hr : 0 ≤ (r : ℝ) * t := by positivity
  have h_nonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 ((r : ℝ) * t))] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun x hx => hf_nonneg x hx.1
  have h := right_riemann_le_lintegral hf hf_nonneg ht r
  rw [← ofReal_integral_eq_lintegral_ofReal hi.1 h_nonneg] at h
  rw [le_div_iff₀ ht, intervalIntegral.integral_of_le hr, mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h_nonneg)).mp h

theorem logEuler_le_integral (r : ℕ) {t : ℝ} (ht : 0 < t) :
    RectangleEuler.logEuler r t ≤ Profile.I ((r : ℝ) * t) / t := by
  have h := scaled_right_riemann Profile.f_strictAntiOn.antitoneOn
    (fun _ hx => (Profile.f_pos hx).le) r ht (Profile.intervalIntegrable_f (by positivity))
  simpa only [RectangleEuler.logEuler, Profile.f, Profile.I, Nat.cast_succ, neg_mul] using h

def coreWeight (r : ℕ) (β t : ℝ) : ℝ :=
  exp ((r : ℝ) * log 2 - t * ((r : ℝ) ^ 2 + β * (r : ℝ))) * finiteProduct r t

theorem coreWeight_pos (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < coreWeight r β t := mul_pos (Real.exp_pos _) (finiteProduct_pos r ht)

theorem coreWeight_eq_exp (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    coreWeight r β t = exp ((r : ℝ) * log 2 -
      t * ((r : ℝ) ^ 2 + β * (r : ℝ)) + RectangleEuler.logEuler r t) := by
  rw [coreWeight, ← exp_logEuler r ht, ← Real.exp_add]

theorem coreWeight_le_phase (r : ℕ) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) :
    coreWeight r β t ≤ exp (Profile.Phi ((r : ℝ) * t) / t) := by
  rw [coreWeight_eq_exp r β ht]
  apply Real.exp_le_exp.mpr
  have h := logEuler_le_integral r ht
  have hid : Profile.Phi ((r : ℝ) * t) / t =
      (r : ℝ) * log 2 - t * (r : ℝ) ^ 2 + Profile.I ((r : ℝ) * t) / t := by
    unfold Profile.Phi
    field_simp
  rw [hid]
  have hnonneg : 0 ≤ t * β * (r : ℝ) := by positivity
  nlinarith

theorem coreWeight_le_gaussian (r : ℕ) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) :
    coreWeight r β t ≤
      exp ((Profile.A - ((r : ℝ) * t - Profile.u0) ^ 2) / t) := by
  apply (coreWeight_le_phase r hβ ht).trans
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (Profile.Phi_le_gaussian (by positivity)) ht.le

theorem coreWeight_correction_exact {r : ℕ} {β t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    coreWeight r β t =
      exp (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) *
        sqrt (t / (2 * Real.pi * (1 - exp (-((r : ℝ) * t))))) *
        exp (regularError r t - stirlingError r) := by
  rw [coreWeight, finiteProduct_correction_exact hr ht]
  have hexp : (r : ℝ) * log 2 - t * ((r : ℝ) ^ 2 + β * (r : ℝ)) +
      Profile.I ((r : ℝ) * t) / t =
      Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t) := by
    unfold Profile.Phi
    field_simp
    ring
  rw [← hexp, Real.exp_add]
  ring

end LineSize.EulerKernel
end

noncomputable section
/-! The empty tuple and the two exceptional core lengths have independent
codes. Their base costs are zero, three, and six. -/
namespace LineSize.TupleEncoding

open Finset

def zeroCode (_u : Unit) : CoreTuple 0 :=
  ⟨∅,by simp,(tupleCoreLength_zero_iff ∅ (by simp)).mpr rfl⟩

theorem zeroCode_injective : Function.Injective zeroCode := by
  intro a b _
  exact Subsingleton.elim a b

theorem zeroCode_surjective : Function.Surjective zeroCode := by
  rintro ⟨S,hlarge,hcore⟩
  refine ⟨(),?_⟩
  apply Subtype.ext
  exact ((tupleCoreLength_zero_iff S hlarge).mp hcore).symm

def zeroCodeEquiv : Unit ≃ CoreTuple 0 :=
  Equiv.ofBijective zeroCode ⟨zeroCode_injective,zeroCode_surjective⟩

theorem zeroCodeEquiv_cost (u : Unit) : tupleCost (zeroCodeEquiv u).val=0 :=
  tupleCost_empty

theorem singleton_coreLength (s : ℕ) (hs : 0 < s) : tupleCoreLength {s}=1 := by
  apply tupleCoreLength_eq
  refine ⟨by simp,?_,?_⟩
  · intro i hi
    have hi0 : i=0 := by omega
    subst i
    simpa [tupleAt,tupleValues] using hs
  · intro i hi hik
    simp only [card_singleton] at hik
    omega

def oneCode (z : ℕ) : CoreTuple 1 :=
  ⟨{3+z},by simp,singleton_coreLength (3+z) (by omega)⟩

theorem oneCode_cost (z : ℕ) : tupleCost (oneCode z).val=3+z :=
  tupleCost_singleton (3+z)

theorem oneCode_injective : Function.Injective oneCode := by
  intro z w heq
  have hcost := congrArg (fun S : CoreTuple 1 => tupleCost S.val) heq
  rw [oneCode_cost,oneCode_cost] at hcost
  omega

theorem oneCode_surjective : Function.Surjective oneCode := by
  rintro ⟨S,hlarge,hcore⟩
  have hcard : S.card=1 := by
    rw [tuple_card_eq_small_core S hlarge (by omega),hcore]
  obtain ⟨s,rfl⟩ := card_eq_one.mp hcard
  have hs := hlarge s (mem_singleton_self s)
  refine ⟨s-3,?_⟩
  apply Subtype.ext
  change {3+(s-3)}={s}
  congr 1
  omega

def oneCodeEquiv : ℕ ≃ CoreTuple 1 :=
  Equiv.ofBijective oneCode ⟨oneCode_injective,oneCode_surjective⟩

theorem oneCodeEquiv_cost (z : ℕ) : tupleCost (oneCodeEquiv z).val=3+z :=
  oneCode_cost z

theorem twoList_sorted (u v : ℕ) : ([4+u+v,3+v] : List ℕ).SortedGT := by
  rw [List.sortedGT_iff_pairwise, List.pairwise_cons]
  refine ⟨?_, by simp⟩
  intro s hs
  have heq : s = 3 + v := List.mem_singleton.mp hs
  omega

def twoSet (u v : ℕ) : Finset ℕ := ([4+u+v,3+v] : List ℕ).toFinset

theorem twoSet_card (u v : ℕ) : (twoSet u v).card=2 := by
  rw [twoSet,List.toFinset_card_of_nodup (twoList_sorted u v).nodup]
  rfl

theorem twoSet_at_zero (u v : ℕ) : tupleAt (twoSet u v) 0=4+u+v := by
  rw [twoSet,tupleAt_eq_getD_of_sortedGT _ (twoList_sorted u v)]
  rfl

theorem twoSet_at_one (u v : ℕ) : tupleAt (twoSet u v) 1=3+v := by
  rw [twoSet,tupleAt_eq_getD_of_sortedGT _ (twoList_sorted u v)]
  rfl

theorem twoSet_large (u v : ℕ) : ∀ s ∈ twoSet u v, 3 ≤ s := by
  intro s hs
  simp only [twoSet,List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false] at hs
  omega

theorem twoSet_coreLength (u v : ℕ) : tupleCoreLength (twoSet u v)=2 := by
  apply tupleCoreLength_eq
  refine ⟨by rw [twoSet_card],?_,?_⟩
  · intro i hi
    have hi01 : i=0 ∨ i=1 := by omega
    rcases hi01 with rfl | rfl
    · rw [twoSet_at_zero]
      omega
    · rw [twoSet_at_one]
      omega
  · intro i hi hik
    rw [twoSet_card] at hik
    omega

theorem twoSet_cost (u v : ℕ) : tupleCost (twoSet u v)=6+u+2*v := by
  unfold tupleCost
  rw [twoSet_card]
  simp only [pointCost,sum_range_succ,sum_range_zero,Nat.zero_add,Nat.sub_zero,
    twoSet_at_zero,twoSet_at_one]
  omega

def twoCode (p : ℕ × ℕ) : CoreTuple 2 :=
  ⟨twoSet p.1 p.2,twoSet_large p.1 p.2,twoSet_coreLength p.1 p.2⟩

theorem twoCode_cost (p : ℕ × ℕ) : tupleCost (twoCode p).val=6+p.1+2*p.2 :=
  twoSet_cost p.1 p.2

theorem twoCode_injective : Function.Injective twoCode := by
  intro p q heq
  have hzero := congrArg (fun S : CoreTuple 2 => tupleAt S.val 0) heq
  have hone := congrArg (fun S : CoreTuple 2 => tupleAt S.val 1) heq
  change tupleAt (twoSet p.1 p.2) 0=tupleAt (twoSet q.1 q.2) 0 at hzero
  change tupleAt (twoSet p.1 p.2) 1=tupleAt (twoSet q.1 q.2) 1 at hone
  rw [twoSet_at_zero,twoSet_at_zero] at hzero
  rw [twoSet_at_one,twoSet_at_one] at hone
  exact Prod.ext (by omega) (by omega)

theorem twoCode_surjective : Function.Surjective twoCode := by
  rintro ⟨S,hlarge,hcore⟩
  have hcard : S.card=2 := by
    rw [tuple_card_eq_small_core S hlarge (by omega),hcore]
  have hdrop := tupleAt_decreasing S 0 1 (by omega) (by omega)
  have hlast := tupleAt_ge_three S hlarge 1 (by omega)
  have hfirst : 4+(tupleAt S 0-tupleAt S 1-1)+(tupleAt S 1-3)=tupleAt S 0 := by
    omega
  have hsecond : 3+(tupleAt S 1-3)=tupleAt S 1 := by omega
  refine ⟨(tupleAt S 0-tupleAt S 1-1,tupleAt S 1-3),?_⟩
  apply Subtype.ext
  change ([4+(tupleAt S 0-tupleAt S 1-1)+(tupleAt S 1-3),
    3+(tupleAt S 1-3)] : List ℕ).toFinset=S
  rw [hfirst,hsecond]
  ext s
  simp only [List.mem_toFinset,List.mem_cons,List.mem_nil_iff,or_false]
  constructor
  · rintro (rfl | rfl)
    · exact tupleAt_mem S 0 (by omega)
    · exact tupleAt_mem S 1 (by omega)
  · intro hs
    obtain ⟨i,hi,heq⟩ := (mem_iff_tupleAt S s).mp hs
    have hi01 : i=0 ∨ i=1 := by omega
    rcases hi01 with rfl | rfl
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm

def twoCodeEquiv : (ℕ × ℕ) ≃ CoreTuple 2 :=
  Equiv.ofBijective twoCode ⟨twoCode_injective,twoCode_surjective⟩

theorem twoCodeEquiv_cost (p : ℕ × ℕ) : tupleCost (twoCodeEquiv p).val=6+p.1+2*p.2 :=
  twoCode_cost p

end LineSize.TupleEncoding
end

noncomputable section
/-! Canonical indexed pairs give distinct intersection points. A selected
intersection lies on exactly its two endpoint carriers. -/
namespace LineSize

def Arrangement.carrierAt (A : Arrangement) {n : ℕ} (hn : A.carriers.card = n)
    (i : ℕ) : Carrier :=
  if hi : i < n then
    ((A.carriers.equivFinOfCardEq hn).symm ⟨i,hi⟩ : Carrier)
  else ⟨0,0⟩

theorem Arrangement.carrierAt_mem (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i : ℕ) (hi : i < n) :
    A.carrierAt hn i ∈ A.carriers := by
  simp only [carrierAt,dif_pos hi]
  exact ((A.carriers.equivFinOfCardEq hn).symm ⟨i,hi⟩).property

theorem Arrangement.carrierAt_injective (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i j : ℕ) (hi : i < n) (hj : j < n)
    (he : A.carrierAt hn i = A.carrierAt hn j) : i = j := by
  have hs : (A.carriers.equivFinOfCardEq hn).symm ⟨i,hi⟩ =
      (A.carriers.equivFinOfCardEq hn).symm ⟨j,hj⟩ := by
    apply Subtype.ext
    simpa only [carrierAt,dif_pos hi,dif_pos hj] using he
  exact congrArg Fin.val ((A.carriers.equivFinOfCardEq hn).symm.injective hs)

theorem Arrangement.carrierAt_ne (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : A.carrierAt hn i ≠ A.carrierAt hn j := by
  intro he
  exact hij (A.carrierAt_injective hn i j hi hj he)

theorem Arrangement.carrierAt_slopes (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i j : ℕ) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) : (A.carrierAt hn i).slope ≠ (A.carrierAt hn j).slope :=
  A.slopes _ (A.carrierAt_mem hn i hi) _ (A.carrierAt_mem hn j hj)
    (A.carrierAt_ne hn i j hi hj hij)

theorem Arrangement.indexed_meet_on_iff (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i j m : ℕ)
    (hi : i < n) (hj : j < n) (hm : m < n) (hij : i ≠ j) :
    OnCarrier (A.carrierAt hn m) (meet (A.carrierAt hn i) (A.carrierAt hn j)) ↔
      m = i ∨ m = j := by
  constructor
  · intro hon
    by_contra h
    have hmi : m ≠ i := fun he => h (Or.inl he)
    have hmj : m ≠ j := fun he => h (Or.inr he)
    exact A.no_triple
      _ (A.carrierAt_mem hn i hi) _ (A.carrierAt_mem hn j hj)
      _ (A.carrierAt_mem hn m hm)
      (A.carrierAt_ne hn i j hi hj hij)
      (A.carrierAt_ne hn i m hi hm hmi.symm)
      (A.carrierAt_ne hn j m hj hm hmj.symm)
      _ (meet_on_left _ _)
      (meet_on_right _ _ (A.carrierAt_slopes hn i j hi hj hij)) hon
  · intro h
    rcases h with hmi | hmj
    · subst m
      exact meet_on_left _ _
    · subst m
      exact meet_on_right _ _ (A.carrierAt_slopes hn i j hi hj hij)

theorem Arrangement.indexed_meet_eq_iff (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (i j k l : ℕ)
    (hij : i < j) (hj : j < n) (hkl : k < l) (hl : l < n) :
    meet (A.carrierAt hn i) (A.carrierAt hn j) =
      meet (A.carrierAt hn k) (A.carrierAt hn l) ↔ i = k ∧ j = l := by
  constructor
  · intro he
    have hi : i < n := by omega
    have hk : k < n := by omega
    have hiOn : OnCarrier (A.carrierAt hn i)
        (meet (A.carrierAt hn k) (A.carrierAt hn l)) := by
      rw [← he]
      exact meet_on_left _ _
    have hjOn : OnCarrier (A.carrierAt hn j)
        (meet (A.carrierAt hn k) (A.carrierAt hn l)) := by
      rw [← he]
      exact meet_on_right _ _ (A.carrierAt_slopes hn i j hi hj hij.ne)
    have hiPair := (A.indexed_meet_on_iff hn k l i hk hl hi hkl.ne).mp hiOn
    have hjPair := (A.indexed_meet_on_iff hn k l j hk hl hj hkl.ne).mp hjOn
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

def Arrangement.pointsOfEdges (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (E : Finset (ℕ × ℕ)) : Finset Point :=
  E.image (fun e => meet (A.carrierAt hn e.1) (A.carrierAt hn e.2))

theorem Arrangement.card_pointsOfEdges (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    (A.pointsOfEdges hn E).card = E.card := by
  unfold pointsOfEdges
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  have h := (A.indexed_meet_eq_iff hn e.1 e.2 f.1 f.2
    (hE e he).1 (hE e he).2 (hE f hf).1 (hE f hf).2).mp hef
  exact Prod.ext h.1 h.2

theorem Arrangement.pointsOfEdges_subset (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    A.pointsOfEdges hn E ⊆ A.points := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  have hi : e.1 < n := by have := hE e he; omega
  exact A.intersection_mem _ (A.carrierAt_mem hn e.1 hi)
    _ (A.carrierAt_mem hn e.2 (hE e he).2)
    (A.carrierAt_ne hn e.1 e.2 hi (hE e he).2 (hE e he).1.ne)

theorem noExtraLine_mono (C : Finset Carrier) (P Q : Finset Point)
    (hP : NoExtraLine C P) (hsub : Q ⊆ P) : NoExtraLine C Q := by
  intro a b p q r hp hq hr
  exact hP a b p q r (hsub hp) (hsub hq) (hsub hr)

theorem Arrangement.pointsOfEdges_noExtra (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card = n) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) :
    NoExtraLine A.carriers (A.pointsOfEdges hn E) :=
  noExtraLine_mono _ _ _ A.no_extra (A.pointsOfEdges_subset hn E hE)

end LineSize
end

noncomputable section
/-! Arbitrarily many generic points can be added off every carrier while
preserving all carrier sizes and excluding unintended three-point lines. -/
namespace LineSize

theorem exists_padding_point (C : Finset Carrier) (P : Finset Point)
    (hP : NoExtraLine C P) :
    ∃ x : Point, x ∉ P ∧ (∀ c ∈ C, ¬OnCarrier c x) ∧
      NoExtraLine C (insert x P) := by
  classical
  obtain ⟨D,hslope,havoid⟩ := exists_transversal_avoiding C P
  let F := P ∪ forbiddenCrossings P (graphPoint D 0) (graphPoint D 1) ∪
    C.image (meet D)
  obtain ⟨x,hxD,hxF⟩ := exists_point_avoiding D F
  have hxP : x ∉ P := by
    intro hp
    exact hxF (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
  have hxother : ∀ c ∈ C, ¬OnCarrier c x := by
    intro c hc hxc
    have he := meet_unique D c (hslope c hc) x hxD hxc
    exact hxF (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c,hc,he.symm⟩))
  refine ⟨x,hxP,hxother,noExtraLine_insert_point C P x hP ?_⟩
  intro p hp q hq hpq hxL
  have hne : carrierLine D ≠ line[ℝ,p,q] := by
    intro he
    apply havoid p hp
    apply (mem_carrierLine D p).mp
    rw [he]
    exact left_mem_affineSpan_pair _ _ _
  apply False.elim
  apply hxF
  apply Finset.mem_union_left
  apply Finset.mem_union_right
  exact secant_forbidden P (graphPoint D 0) (graphPoint D 1) p q x hp hq hne
    ((mem_carrierLine D x).mpr hxD) hxL

theorem pad_points (C : Finset Carrier) (P : Finset Point)
    (hP : NoExtraLine C P) (m : ℕ) :
    ∃ Q : Finset Point, P ⊆ Q ∧ Q.card = P.card+m ∧ NoExtraLine C Q ∧
      ∀ c ∈ C, carrierPoints Q c = carrierPoints P c := by
  classical
  induction m with
  | zero => exact ⟨P,Finset.Subset.refl _,by simp,hP,fun _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨Q,hPQ,hcard,hQ,hcounts⟩ := ih
    obtain ⟨x,hxQ,hxother,hnew⟩ := exists_padding_point C Q hQ
    refine ⟨insert x Q,hPQ.trans (Finset.subset_insert _ _),?_,hnew,?_⟩
    · rw [Finset.card_insert_of_notMem hxQ,hcard]
      omega
    · intro c hc
      rw [carrierPoints_insert_off Q c x (hxother c hc),hcounts c hc]

theorem pad_to_card (C : Finset Carrier) (P : Finset Point)
    (hP : NoExtraLine C P) (n : ℕ) (hn : P.card ≤ n) :
    ∃ Q : Finset Point, P ⊆ Q ∧ Q.card=n ∧ NoExtraLine C Q ∧
      ∀ c ∈ C, carrierPoints Q c = carrierPoints P c := by
  obtain ⟨Q,hPQ,hcard,hQ,hcounts⟩ := pad_points C P hP (n-P.card)
  exact ⟨Q,hPQ,by omega,hQ,hcounts⟩

end LineSize
end

noncomputable section
/-! A uniform cubic error for the logarithm of the finite geometric
product. The bound is derived from each literal factor and is valid on
the full compact range `r*t ≤ b`; no central limit theorem is assumed. -/
namespace LineSize.Geometric

open Real Finset

def termQuadratic (j : ℕ) (t theta : ℝ) : ℂ :=
  linear (theta * (((j : ℝ) + 1) / (exp (((j : ℝ) + 1) * t) - 1))) -
    ((theta ^ 2 * ((((j : ℝ) + 1) ^ 2 * exp (((j : ℝ) + 1) * t)) /
      (exp (((j : ℝ) + 1) * t) - 1) ^ 2) / 2 : ℝ) : ℂ)

def quadratic (r : ℕ) (t theta : ℝ) : ℂ :=
  linear (theta * EulerKernel.weightedMean r t) -
    ((theta ^ 2 * EulerKernel.weightedVariance r t / 2 : ℝ) : ℂ)

theorem sum_termQuadratic (r : ℕ) (t theta : ℝ) :
    (∑ j ∈ range r, termQuadratic j t theta) = quadratic r t theta := by
  unfold termQuadratic quadratic linear EulerKernel.weightedMean EulerKernel.weightedVariance
  simp only [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]

def cubicConstant (b : ℝ) : ℝ := exp 1 * b ^ 2 + b + 2 / 3

theorem cubicConstant_pos {b : ℝ} (hb : 0 < b) : 0 < cubicConstant b := by
  unfold cubicConstant
  positivity

theorem scalar_quadratic_identity (j : ℕ) {t : ℝ} (ht : 0 < t) (theta : ℝ) :
    ((parameter j t / (1 - parameter j t) : ℝ) : ℂ) * linear (((j : ℝ) + 1) * theta) -
      ((parameter j t / (1 - parameter j t) ^ 2 *
        (((j : ℝ) + 1) * theta) ^ 2 / 2 : ℝ) : ℂ) = termQuadratic j t theta := by
  rw [parameter_mean j ht, parameter_variance j ht]
  unfold termQuadratic linear
  push_cast
  ring

theorem term_logarithm_error {b t theta : ℝ} {r j : ℕ}
    (hb : 0 < b) (ht : 0 < t) (hr : (r : ℝ) * t ≤ b) (hj : j ∈ range r)
    (htheta : |theta| ≤ t / 2) (hbtheta : b * |theta| ≤ t) :
    ‖Complex.log (scalarFactor (parameter j t) (((j : ℝ) + 1) * theta)) -
      termQuadratic j t theta‖ ≤ cubicConstant b * |theta| ^ 3 / t ^ 3 := by
  have hs : 0 < (j : ℝ) + 1 := by positivity
  have hsr : (j : ℝ) + 1 ≤ (r : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)
  have hst : ((j : ℝ) + 1) * t ≤ b :=
    (mul_le_mul_of_nonneg_right hsr ht.le).trans hr
  have hx : |((j : ℝ) + 1) * theta| ≤ 1 := by
    rw [abs_mul, abs_of_pos hs]
    have h := mul_le_mul_of_nonneg_right hst (abs_nonneg theta)
    nlinarith
  have hw : ‖perturbation (parameter j t) (((j : ℝ) + 1) * theta)‖ ≤ 1 / 2 :=
    (parameter_perturbation_le j ht theta).trans ((div_le_iff₀ ht).mpr (by linarith))
  have hscalar := scalarFactor_log_quadratic_error (parameter_pos j t).le
    (parameter_lt_one j ht) hx hw
  rw [scalar_quadratic_identity j ht theta] at hscalar
  have ha0 : 0 ≤ parameter j t / (1 - parameter j t) :=
    div_nonneg (parameter_pos j t).le (sub_pos.mpr (parameter_lt_one j ht)).le
  have ha := parameter_mean_le j ht
  have ha2 := pow_le_pow_left₀ ha0 ha 2
  have ha3 := pow_le_pow_left₀ ha0 ha 3
  have hcoefficient := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left ha (Real.exp_pos 1).le) ha2)
    (mul_le_mul_of_nonneg_left ha3 (by norm_num : (0 : ℝ) ≤ 2 / 3))
  have hs2 := pow_le_pow_left₀ (mul_pos hs ht).le hst 2
  have hcompact := add_le_add_right
    (add_le_add (mul_le_mul_of_nonneg_left hs2 (Real.exp_pos 1).le) hst) (2 / 3 : ℝ)
  calc
    _ ≤ (exp 1 * (parameter j t / (1 - parameter j t)) +
        (parameter j t / (1 - parameter j t)) ^ 2 +
        (2 / 3 : ℝ) * (parameter j t / (1 - parameter j t)) ^ 3) *
        |((j : ℝ) + 1) * theta| ^ 3 := hscalar
    _ ≤ (exp 1 * (1 / (((j : ℝ) + 1) * t)) +
        (1 / (((j : ℝ) + 1) * t)) ^ 2 +
        (2 / 3 : ℝ) * (1 / (((j : ℝ) + 1) * t)) ^ 3) *
        |((j : ℝ) + 1) * theta| ^ 3 :=
      mul_le_mul_of_nonneg_right hcoefficient (by positivity)
    _ = (exp 1 * (((j : ℝ) + 1) * t) ^ 2 +
        ((j : ℝ) + 1) * t + 2 / 3) * |theta| ^ 3 / t ^ 3 := by
      rw [abs_mul, abs_of_pos hs]
      field_simp
    _ ≤ cubicConstant b * |theta| ^ 3 / t ^ 3 := by
      unfold cubicConstant
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by simpa only [add_comm] using hcompact) (by positivity)) (by positivity)

theorem logarithm_quadratic_error {b t theta : ℝ} (r : ℕ)
    (hb : 0 < b) (ht : 0 < t) (hr : (r : ℝ) * t ≤ b)
    (htheta : |theta| ≤ t / 2) (hbtheta : b * |theta| ≤ t) :
    ‖logarithm r t theta - quadratic r t theta‖ ≤
      b * cubicConstant b * |theta| ^ 3 / t ^ 4 := by
  have hid : logarithm r t theta - quadratic r t theta =
      ∑ j ∈ range r,
        (Complex.log (scalarFactor (parameter j t) (((j : ℝ) + 1) * theta)) -
          termQuadratic j t theta) := by
    rw [Finset.sum_sub_distrib, sum_termQuadratic]
    rfl
  rw [hid]
  calc
    _ ≤ ∑ j ∈ range r,
        ‖Complex.log (scalarFactor (parameter j t) (((j : ℝ) + 1) * theta)) -
          termQuadratic j t theta‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range r, cubicConstant b * |theta| ^ 3 / t ^ 3 :=
      Finset.sum_le_sum (fun j hj => term_logarithm_error hb ht hr hj htheta hbtheta)
    _ = (r : ℝ) * (cubicConstant b * |theta| ^ 3 / t ^ 3) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((r : ℝ) * t) * cubicConstant b * |theta| ^ 3 / t ^ 4 := by
      field_simp
    _ ≤ b * cubicConstant b * |theta| ^ 3 / t ^ 4 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hr (cubicConstant_pos hb).le) (by positivity))
        (by positivity)

end LineSize.Geometric
end

noncomputable section
/-! Uniform bounds for the normalized positive core weights. The compact
estimate retains its square-root prefactor; the global estimate retains
the phase loss outside that compact interval. -/
namespace LineSize.EulerKernel

open Real Set

def productDenominator (u : ℝ) : ℝ := 2 * Real.pi * (1 - exp (-u))

theorem productDenominator_pos {u : ℝ} (hu : 0 < u) : 0 < productDenominator u := by
  unfold productDenominator
  exact mul_pos (by positivity) (Profile.one_sub_exp_neg_pos hu)

theorem productDenominator_mono : Monotone productDenominator := by
  intro u v huv
  unfold productDenominator
  have he : exp (-v) ≤ exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity)

theorem correctionError_uniform {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (t : ℝ), 0 < r → 0 < t →
      a ≤ (r : ℝ) * t → (r : ℝ) * t ≤ b →
      |regularError r t - stirlingError r| ≤ C * t := by
  obtain ⟨C, hC, hbound⟩ := logEuler_correction_uniform ha hb
  refine ⟨C, hC, ?_⟩
  intro r t hr ht ha' hb'
  have h := hbound r t hr ht ha' hb'
  rw [logEuler_correction_exact hr ht] at h
  have hid : logMain r t + regularError r t - stirlingError r - logMain r t =
      regularError r t - stirlingError r := by ring
  rwa [hid] at h

theorem coreWeight_le_compact {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r : ℕ) (β t : ℝ), 0 ≤ β → 0 < r → 0 < t → t ≤ 1 →
      a ≤ (r : ℝ) * t → (r : ℝ) * t ≤ b →
      coreWeight r β t ≤ K * sqrt t * exp (Profile.Phi ((r : ℝ) * t) / t) := by
  obtain ⟨C, hC, hbound⟩ := correctionError_uniform ha hb
  let K := exp C / sqrt (productDenominator a)
  have hda := productDenominator_pos ha
  refine ⟨K, div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hda), ?_⟩
  intro r β t hβ hr ht ht1 hau hub
  have hu : 0 < (r : ℝ) * t := mul_pos (Nat.cast_pos.mpr hr) ht
  have hdu := productDenominator_pos hu
  have hden := productDenominator_mono hau
  have hs : sqrt (t / productDenominator ((r : ℝ) * t)) ≤
      sqrt t / sqrt (productDenominator a) := by
    rw [← Real.sqrt_div ht.le]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left ht.le hda hden)
  have he : regularError r t - stirlingError r ≤ C :=
    ((le_abs_self _).trans (hbound r t hr ht hau hub)).trans (by nlinarith)
  have hp : exp (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) ≤
      exp (Profile.Phi ((r : ℝ) * t) / t) := by
    apply Real.exp_le_exp.mpr
    have hnonneg : 0 ≤ β * ((r : ℝ) * t) := mul_nonneg hβ hu.le
    linarith
  rw [coreWeight_correction_exact hr ht]
  change exp (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) *
      sqrt (t / productDenominator ((r : ℝ) * t)) * exp (regularError r t - stirlingError r) ≤ _
  calc
    _ ≤ exp (Profile.Phi ((r : ℝ) * t) / t) *
        (sqrt t / sqrt (productDenominator a)) * exp C := by
      exact mul_le_mul
        (mul_le_mul hp hs (Real.sqrt_nonneg _) (Real.exp_pos _).le)
        (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = K * sqrt t * exp (Profile.Phi ((r : ℝ) * t) / t) := by dsimp [K]; ring

def normalizedWeight (r : ℕ) (β t : ℝ) : ℝ :=
  coreWeight r β t / (sqrt t * exp (Profile.A / t))

theorem normalizedWeight_pos (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < normalizedWeight r β t :=
  div_pos (coreWeight_pos r β ht) (mul_pos (Real.sqrt_pos.mpr ht) (Real.exp_pos _))

theorem normalizedWeight_le_global (r : ℕ) {β t : ℝ} (hβ : 0 ≤ β) (ht : 0 < t) :
    normalizedWeight r β t ≤
      (sqrt t)⁻¹ * exp (-((r : ℝ) * t - Profile.u0) ^ 2 / t) := by
  have hs : sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have he : exp (Profile.A / t) ≠ 0 := (Real.exp_pos _).ne'
  have h := div_le_div_of_nonneg_right (coreWeight_le_gaussian r hβ ht)
    (show 0 ≤ sqrt t * exp (Profile.A / t) by positivity)
  unfold normalizedWeight
  apply h.trans_eq
  rw [sub_div, Real.exp_sub]
  rw [show -((r : ℝ) * t - Profile.u0) ^ 2 / t =
    -(((r : ℝ) * t - Profile.u0) ^ 2 / t) by ring, Real.exp_neg]
  field_simp

theorem normalizedWeight_correction_exact {r : ℕ} {β t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    normalizedWeight r β t =
      exp ((Profile.Phi ((r : ℝ) * t) - Profile.A) / t - β * ((r : ℝ) * t)) /
        sqrt (productDenominator ((r : ℝ) * t)) *
          exp (regularError r t - stirlingError r) := by
  have hs : sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have he : exp (Profile.A / t) ≠ 0 := (Real.exp_pos _).ne'
  rw [normalizedWeight, coreWeight_correction_exact hr ht]
  change exp (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) *
    sqrt (t / productDenominator ((r : ℝ) * t)) * exp (regularError r t - stirlingError r) /
      (sqrt t * exp (Profile.A / t)) = _
  rw [Real.sqrt_div ht.le]
  have hexp : (Profile.Phi ((r : ℝ) * t) - Profile.A) / t - β * ((r : ℝ) * t) =
      (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) - Profile.A / t := by ring
  have hratio : exp ((Profile.Phi ((r : ℝ) * t) - Profile.A) / t - β * ((r : ℝ) * t)) =
      exp (Profile.Phi ((r : ℝ) * t) / t - β * ((r : ℝ) * t)) / exp (Profile.A / t) := by
    rw [hexp, Real.exp_sub]
  rw [hratio]
  field_simp

end LineSize.EulerKernel
end

noncomputable section
/-! Fixed-core coefficients. The geometric-series codes are put in an
explicit cost-preserving bijection with the actual finite size tuples. -/
namespace LineSize.Generating

open Finset PowerSeries TupleEncoding

def exactCoreSizes (r n : ℕ) : Finset (Finset ℕ) :=
  (exactSizes n).filter (fun S => tupleCoreLength S=r)

@[simp] theorem mem_exactCoreSizes (r n : ℕ) (S : Finset ℕ) :
    S ∈ exactCoreSizes r n ↔
      (∀ s ∈ S, 3 ≤ s) ∧ tupleCost S=n ∧ tupleCoreLength S=r := by
  simp only [exactCoreSizes,mem_filter,mem_exactSizes,and_assoc]

theorem exactCoreSizes_eq_empty_of_gt (r n : ℕ) (h : n < r) :
    exactCoreSizes r n=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨_hlarge,hcost,hcore⟩ := (mem_exactCoreSizes r n S).mp hS
  have hbound := tupleCoreLength_le_cost S
  omega

theorem exactCount_eq_sum_coreCounts (n : ℕ) :
    exactCount n=∑ r ∈ range (n+1), (exactCoreSizes r n).card := by
  have hmap : Set.MapsTo tupleCoreLength (↑(exactSizes n) : Set (Finset ℕ))
      (↑(range (n+1)) : Set ℕ) := by
    intro S hS
    have hcost := ((mem_exactSizes n S).mp hS).2
    have hbound := tupleCoreLength_le_cost S
    exact mem_range.mpr (by omega)
  exact card_eq_sum_card_fiberwise hmap

theorem card_exactCore_of_equiv {α : Type*} [Fintype α]
    (r n : ℕ) (base : α → ℕ) (e : (α × (Fin r → ℕ)) ≃ CoreTuple r)
    (hcost : ∀ c, tupleCost (e c).val=codeWeight r base c) :
    (exactCoreSizes r n).card=(exactCodes r base n).card := by
  classical
  symm
  apply card_bij (fun c _hc => (e c).val)
  · intro c hc
    apply (mem_exactCoreSizes r n (e c).val).mpr
    exact ⟨(e c).property.1,(hcost c).trans ((mem_exactCodes r base n c).mp hc),
      (e c).property.2⟩
  · intro c _hc d _hd heq
    exact e.injective (Subtype.ext heq)
  · intro S hS
    obtain ⟨hlarge,hweight,hcore⟩ := (mem_exactCoreSizes r n S).mp hS
    let t : CoreTuple r := ⟨S,hlarge,hcore⟩
    let c := e.symm t
    have he : e c=t := e.apply_symm_apply t
    have hc : c ∈ exactCodes r base n := by
      apply (mem_exactCodes r base n c).mpr
      rw [← hcost c,he]
      exact hweight
    exact ⟨c,hc,congrArg Subtype.val he⟩

def unitGapEquiv (r : ℕ) : (Unit × (Fin r → ℕ)) ≃ (Fin r → ℕ) where
  toFun := Prod.snd
  invFun := fun z => ((),z)
  left_inv := by rintro ⟨u,z⟩; cases u; rfl
  right_inv := fun _ => rfl

def zeroGapCode (_c : Unit × (Fin 0 → ℕ)) : CoreTuple 0 := zeroCode ()

def zeroGapEquiv : (Unit × (Fin 0 → ℕ)) ≃ CoreTuple 0 :=
  Equiv.ofBijective zeroGapCode ⟨
    fun a b _ => Subsingleton.elim a b,
    by
      intro S
      obtain ⟨u,hu⟩ := zeroCode_surjective S
      cases u
      exact ⟨((),Fin.elim0),hu⟩⟩

theorem zeroGapEquiv_cost (c : Unit × (Fin 0 → ℕ)) :
    tupleCost (zeroGapEquiv c).val=codeWeight 0 (fun _ : Unit => 0) c := by
  change tupleCost (zeroCode ()).val=0+gapWeight 0 c.2
  simp [zeroCode,gapWeight]

def oneGapEquiv : (Unit × (Fin 1 → ℕ)) ≃ CoreTuple 1 :=
  (unitGapEquiv 1).trans ((Equiv.funUnique (Fin 1) ℕ).trans oneCodeEquiv)

theorem oneGapEquiv_cost (c : Unit × (Fin 1 → ℕ)) :
    tupleCost (oneGapEquiv c).val=codeWeight 1 (fun _ : Unit => 3) c := by
  change tupleCost (oneCodeEquiv (c.2 0)).val=3+gapWeight 1 c.2
  rw [oneCodeEquiv_cost]
  simp only [gapWeight,Fin.sum_univ_one,Fin.val_zero,zero_add,one_mul]

def twoGapEquiv : (Unit × (Fin 2 → ℕ)) ≃ CoreTuple 2 :=
  (unitGapEquiv 2).trans ((finTwoArrowEquiv ℕ).trans twoCodeEquiv)

theorem twoGapEquiv_cost (c : Unit × (Fin 2 → ℕ)) :
    tupleCost (twoGapEquiv c).val=codeWeight 2 (fun _ : Unit => 6) c := by
  change tupleCost (twoCodeEquiv (c.2 0,c.2 1)).val=6+gapWeight 2 c.2
  rw [twoCodeEquiv_cost]
  simp only [gapWeight,Fin.sum_univ_two,Fin.val_zero,Fin.val_one,zero_add,one_mul]
  omega

instance tailChoiceFintype (r : ℕ) : Fintype (TailChoice r) :=
  Fintype.ofFinset (Ico 3 r).powerset (fun _ => mem_powerset)

theorem card_tailChoice (r : ℕ) : Fintype.card (TailChoice r)=2^(r-3) := by
  let : Fintype {T : Finset ℕ // T ⊆ Ico 3 r} := tailChoiceFintype r
  calc
    Fintype.card (TailChoice r)=((Ico 3 r).powerset).card :=
      Fintype.card_of_subtype (Ico 3 r).powerset (fun _ => mem_powerset)
    _ = 2^(r-3) := by rw [card_powerset,Nat.card_Ico]

def largeGapEquiv (r : ℕ) (hr : 3 ≤ r) :
    ((Fin 2 × TailChoice r) × (Fin r → ℕ)) ≃ CoreTuple r :=
  (Equiv.prodAssoc (Fin 2) (TailChoice r) (Fin r → ℕ)).trans (coreCodeEquiv r hr)

theorem largeGapEquiv_cost (r : ℕ) (hr : 3 ≤ r)
    (c : (Fin 2 × TailChoice r) × (Fin r → ℕ)) :
    tupleCost (largeGapEquiv r hr c).val=
      codeWeight r (fun a : Fin 2 × TailChoice r => r^2+r*a.1.val) c :=
  coreCodeEquiv_cost r hr (c.1.1,c.1.2,c.2)

def largeCoreTerm (r : ℕ) : PowerSeries ℚ :=
  (2^(r-3)) • ((PowerSeries.X : PowerSeries ℚ)^(r^2)*
    (1+(PowerSeries.X : PowerSeries ℚ)^r)*gapSeries r)

theorem largeCoreTerm_eq_codeSeries (r : ℕ) :
    largeCoreTerm r=codeSeries r (fun a : Fin 2 × TailChoice r => r^2+r*a.1.val) := by
  unfold codeSeries
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,card_tailChoice]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one,add_zero]
  rw [← smul_add]
  unfold largeCoreTerm
  congr 1
  rw [pow_add]
  ring

def coreTerm (r : ℕ) : PowerSeries ℚ :=
  if r=0 then 1 else if r=1 then (PowerSeries.X : PowerSeries ℚ)^3*gapSeries 1
  else if r=2 then (PowerSeries.X : PowerSeries ℚ)^6*gapSeries 2 else largeCoreTerm r

@[simp] theorem coreTerm_zero : coreTerm 0=(1 : PowerSeries ℚ) := by simp [coreTerm]
@[simp] theorem coreTerm_one : coreTerm 1=(PowerSeries.X : PowerSeries ℚ)^3*gapSeries 1 := by
  simp [coreTerm]
@[simp] theorem coreTerm_two : coreTerm 2=(PowerSeries.X : PowerSeries ℚ)^6*gapSeries 2 := by
  simp [coreTerm]

theorem coreTerm_of_ge_three (r : ℕ) (hr : 3 ≤ r) : coreTerm r=largeCoreTerm r := by
  rw [coreTerm,if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem coeff_coreTerm (r n : ℕ) :
    coeff n (coreTerm r)=((exactCoreSizes r n).card : ℚ) := by
  rcases r with _ | _ | _ | r
  · have hseries : codeSeries 0 (fun _ : Unit => 0)=(1 : PowerSeries ℚ) := by
      simp [codeSeries,gapSeries]
    rw [coreTerm_zero,← hseries,coeff_codeSeries,
      card_exactCore_of_equiv 0 n (fun _ : Unit => 0) zeroGapEquiv zeroGapEquiv_cost]
  · have hseries : codeSeries 1 (fun _ : Unit => 3)=
        (PowerSeries.X : PowerSeries ℚ)^3*gapSeries 1 := by simp [codeSeries]
    rw [coreTerm_one,← hseries,coeff_codeSeries,
      card_exactCore_of_equiv 1 n (fun _ : Unit => 3) oneGapEquiv oneGapEquiv_cost]
  · have hseries : codeSeries 2 (fun _ : Unit => 6)=
        (PowerSeries.X : PowerSeries ℚ)^6*gapSeries 2 := by simp [codeSeries]
    rw [coreTerm_two,← hseries,coeff_codeSeries,
      card_exactCore_of_equiv 2 n (fun _ : Unit => 6) twoGapEquiv twoGapEquiv_cost]
  · rw [coreTerm_of_ge_three (r+3) (by omega),largeCoreTerm_eq_codeSeries,coeff_codeSeries,
      card_exactCore_of_equiv (r+3) n (fun a : Fin 2 × TailChoice (r+3) =>
        (r+3)^2+(r+3)*a.1.val) (largeGapEquiv (r+3) (by omega))
        (largeGapEquiv_cost (r+3) (by omega))]

end LineSize.Generating
end

noncomputable section
/-! The selected finite graph counts actual distinct intersections of the
generic real-plane carriers. Its vertex degrees are actual line occupancies. -/
namespace LineSize

theorem Arrangement.carrierPoints_pointsOfEdges (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card=n) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (i : ℕ) (hi : i < n) :
    carrierPoints (A.pointsOfEdges hn E) (A.carrierAt hn i) =
      A.pointsOfEdges hn (E.filter (fun e => e.1=i ∨ e.2=i)) := by
  classical
  ext p
  rw [mem_carrierPoints]
  constructor
  · rintro ⟨hp,hon⟩
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    have hindex := hE e he
    have hpair := (A.indexed_meet_on_iff hn e.1 e.2 i
      (by omega) hindex.2 hi hindex.1.ne).mp hon
    apply Finset.mem_image.mpr
    refine ⟨e,Finset.mem_filter.mpr ⟨he,?_⟩,rfl⟩
    rcases hpair with hfirst | hsecond
    · exact Or.inl hfirst.symm
    · exact Or.inr hsecond.symm
  · intro hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨he,hpair⟩ := Finset.mem_filter.mp he
    have hindex := hE e he
    refine ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,?_⟩
    apply (A.indexed_meet_on_iff hn e.1 e.2 i
      (by omega) hindex.2 hi hindex.1.ne).mpr
    rcases hpair with hfirst | hsecond
    · exact Or.inl hfirst.symm
    · exact Or.inr hsecond.symm

theorem Arrangement.card_carrierPoints_pointsOfEdges (A : Arrangement) {n : ℕ}
    (hn : A.carriers.card=n) (E : Finset (ℕ × ℕ))
    (hE : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < n) (i : ℕ) (hi : i < n) :
    (carrierPoints (A.pointsOfEdges hn E) (A.carrierAt hn i)).card =
      (E.filter (fun e => e.1=i ∨ e.2=i)).card := by
  classical
  rw [A.carrierPoints_pointsOfEdges hn E hE i hi]
  apply A.card_pointsOfEdges
  intro e he
  exact hE e (Finset.mem_filter.mp he).1

theorem Arrangement.selected_point_degree (A : Arrangement) (d : ℕ → ℕ)
    (k r : ℕ) (hk : A.carriers.card=k) (i : ℕ) (hi : i < k) :
    (carrierPoints (A.pointsOfEdges hk (SelectedGraph.edges d k r))
      (A.carrierAt hk i)).card = SelectedGraph.degree d k r i := by
  classical
  rw [SelectedGraph.degree_eq_incident_card]
  apply A.card_carrierPoints_pointsOfEdges
  · intro e he
    have h := (SelectedGraph.mem_edges d k r e.1 e.2).mp he
    exact ⟨h.1,h.2.1⟩
  · exact hi

theorem Arrangement.selected_points_exist (A : Arrangement) (d : ℕ → ℕ)
    (k r : ℕ) (hk : A.carriers.card=k) :
    ∃ P : Finset Point, NoExtraLine A.carriers P ∧
      P.card=(SelectedGraph.edges d k r).card ∧
      ∀ i < k, (carrierPoints P (A.carrierAt hk i)).card=SelectedGraph.degree d k r i := by
  have hE : ∀ e ∈ SelectedGraph.edges d k r, e.1 < e.2 ∧ e.2 < k := by
    intro e he
    have h := (SelectedGraph.mem_edges d k r e.1 e.2).mp he
    exact ⟨h.1,h.2.1⟩
  exact ⟨A.pointsOfEdges hk (SelectedGraph.edges d k r),
    A.pointsOfEdges_noExtra hk _ hE,A.card_pointsOfEdges hk _ hE,
    fun i hi => A.selected_point_degree d k r hk i hi⟩

end LineSize
end

noncomputable section
/-! Vanishing logarithmic error at the Fourier scale `t*sqrt(t)`.
The proof works along arbitrary filters and permits the product length
to vary, subject only to the stated eventual bound on `r*t`. -/
namespace LineSize.Geometric

open Real Filter
open scoped Topology

theorem rescaled_cubic_identity {t : ℝ} (ht : 0 < t) (y : ℝ) :
    |t * sqrt t * y| ^ 3 / t ^ 4 = sqrt t * |y| ^ 3 := by
  have hs : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hs3 : sqrt t ^ 3 = sqrt t * t := by
    calc
      sqrt t ^ 3 = sqrt t * (sqrt t) ^ 2 := by ring
      _ = sqrt t * t := by rw [Real.sq_sqrt ht.le]
  rw [abs_mul, abs_of_pos (mul_pos ht hs), mul_pow, mul_pow, hs3]
  field_simp

theorem logarithm_scaled_error_bound {b t y : ℝ} (r : ℕ)
    (hb : 0 < b) (ht : 0 < t) (hr : (r : ℝ) * t ≤ b)
    (hy : sqrt t * |y| ≤ 1 / 2) (hby : b * (sqrt t * |y|) ≤ 1) :
    ‖logarithm r t (t * sqrt t * y) - quadratic r t (t * sqrt t * y)‖ ≤
      b * cubicConstant b * sqrt t * |y| ^ 3 := by
  have hs : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have htheta : |t * sqrt t * y| ≤ t / 2 := by
    rw [abs_mul, abs_of_pos (mul_pos ht hs)]
    nlinarith [mul_le_mul_of_nonneg_left hy ht.le]
  have hbtheta : b * |t * sqrt t * y| ≤ t := by
    rw [abs_mul, abs_of_pos (mul_pos ht hs)]
    nlinarith [mul_le_mul_of_nonneg_left hby ht.le]
  have h := logarithm_quadratic_error r hb ht hr htheta hbtheta
  have hid : b * cubicConstant b * |t * sqrt t * y| ^ 3 / t ^ 4 =
      b * cubicConstant b * sqrt t * |y| ^ 3 := by
    calc
      _ = (b * cubicConstant b) * (|t * sqrt t * y| ^ 3 / t ^ 4) := by ring
      _ = _ := by rw [rescaled_cubic_identity ht]; ring
  rwa [hid] at h

theorem logarithm_scaled_error_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {b : ℝ}
    (hb : 0 < b) (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hr : ∀ᶠ k in l, (r k : ℝ) * t k ≤ b) (y : ℝ) :
    Tendsto (fun k => logarithm (r k) (t k) (t k * sqrt (t k) * y) -
      quadratic (r k) (t k) (t k * sqrt (t k) * y)) l (𝓝 0) := by
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  have hy : Tendsto (fun k => sqrt (t k) * |y|) l (𝓝 0) := by
    simpa only [zero_mul] using hsqrt.mul_const |y|
  have hc : Tendsto (fun _ : α => b) l (𝓝 b) := tendsto_const_nhds
  have hby : Tendsto (fun k => b * (sqrt (t k) * |y|)) l (𝓝 0) := by
    simpa only [mul_zero] using hc.mul hy
  have hsmall := hy.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hbsmall := hby.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hbound : ∀ᶠ k in l,
      ‖logarithm (r k) (t k) (t k * sqrt (t k) * y) -
        quadratic (r k) (t k) (t k * sqrt (t k) * y)‖ ≤
        b * cubicConstant b * sqrt (t k) * |y| ^ 3 := by
    filter_upwards [htpos, hr, hsmall, hbsmall] with k hk hkr hky hkby
    exact logarithm_scaled_error_bound (r k) hb hk hkr hky.le hkby.le
  have hC : Tendsto (fun _ : α => b * cubicConstant b) l (𝓝 (b * cubicConstant b)) :=
    tendsto_const_nhds
  have hlimit : Tendsto (fun k => b * cubicConstant b * sqrt (t k) * |y| ^ 3)
      l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hC.mul hsqrt).mul_const (|y| ^ 3)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall (fun k => norm_nonneg _)) hbound hlimit

end LineSize.Geometric
end

noncomputable section
/-! A global Gaussian bound for the actual normalized core weights.
The corrected product is used only near the saddle. Outside that compact
interval, the distance from the saddle absorbs the inverse square root. -/
namespace LineSize.EulerKernel

open Real

def coreCoordinate (r : ℕ) (t : ℝ) : ℝ :=
  ((r : ℝ) * t - Profile.u0) / sqrt t

theorem coreCoordinate_square (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (coreCoordinate r t) ^ 2 = ((r : ℝ) * t - Profile.u0) ^ 2 / t := by
  rw [coreCoordinate, div_pow, Real.sq_sqrt ht.le]

theorem coreCoordinate_identity (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (r : ℝ) * t = Profile.u0 + sqrt t * coreCoordinate r t := by
  have hs : sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  unfold coreCoordinate
  field_simp
  ring

theorem coreCoordinate_grid (r : ℕ) {t : ℝ} (ht : 0 < t) :
    -Profile.u0 / sqrt t + sqrt t * (r : ℝ) = coreCoordinate r t := by
  have hs : sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  apply (eq_div_iff hs).mpr
  change (-Profile.u0 / sqrt t + sqrt t * (r : ℝ)) * sqrt t =
    (r : ℝ) * t - Profile.u0
  calc
    _ = -Profile.u0 + (sqrt t) ^ 2 * (r : ℝ) := by field_simp
    _ = _ := by rw [Real.sq_sqrt ht.le]; ring

theorem normalizedWeight_global_gaussian (r : ℕ) {β t : ℝ}
    (hβ : 0 ≤ β) (ht : 0 < t) :
    normalizedWeight r β t ≤ (sqrt t)⁻¹ * exp (-(coreCoordinate r t) ^ 2) := by
  have h := normalizedWeight_le_global r hβ ht
  rw [coreCoordinate_square r ht]
  simpa only [neg_div] using h

theorem normalizedWeight_compact_gaussian {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r : ℕ) (β t : ℝ), 0 ≤ β → 0 < r → 0 < t → t ≤ 1 →
      a ≤ (r : ℝ) * t → (r : ℝ) * t ≤ b →
      normalizedWeight r β t ≤ K * exp (-(coreCoordinate r t) ^ 2) := by
  obtain ⟨K, hK, hbound⟩ := coreWeight_le_compact ha hb
  refine ⟨K, hK, ?_⟩
  intro r β t hβ hr ht ht1 hau hub
  have hs : sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have he : exp (Profile.A / t) ≠ 0 := (Real.exp_pos _).ne'
  have hd : 0 < sqrt t * exp (Profile.A / t) := by positivity
  have hphi : (Profile.Phi ((r : ℝ) * t) - Profile.A) / t ≤
      -(coreCoordinate r t) ^ 2 := by
    rw [coreCoordinate_square r ht]
    have h := Profile.Phi_le_gaussian (by positivity : 0 ≤ (r : ℝ) * t)
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  calc
    normalizedWeight r β t ≤
        (K * sqrt t * exp (Profile.Phi ((r : ℝ) * t) / t)) /
          (sqrt t * exp (Profile.A / t)) :=
      div_le_div_of_nonneg_right (hbound r β t hβ hr ht ht1 hau hub) hd.le
    _ = K * exp ((Profile.Phi ((r : ℝ) * t) - Profile.A) / t) := by
      rw [sub_div, Real.exp_sub]
      field_simp
    _ ≤ K * exp (-(coreCoordinate r t) ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hphi) hK.le

theorem normalizedWeight_gaussian_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (β t : ℝ), 0 ≤ β → 0 < t → t ≤ 1 →
      normalizedWeight r β t ≤
        C * (1 + |coreCoordinate r t|) * exp (-(coreCoordinate r t) ^ 2) := by
  have hu0 := Profile.u0_pos
  let δ : ℝ := Profile.u0 / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos Profile.u0_pos
  have hb : 0 < 3 * Profile.u0 / 2 := by positivity
  obtain ⟨K, hK, hcompact⟩ := normalizedWeight_compact_gaussian hδ hb
  let C := K + 1 / δ
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro r β t hβ ht ht1
  let z := coreCoordinate r t
  have hs : 0 < sqrt t := Real.sqrt_pos.mpr ht
  by_cases hu : δ ≤ (r : ℝ) * t ∧ (r : ℝ) * t ≤ 3 * Profile.u0 / 2
  · have hrR : (0 : ℝ) < r := by nlinarith [hu.1]
    have hr : 0 < r := by exact_mod_cast hrR
    have hcoeff : K ≤ C * (1 + |z|) := by
      have hdelta : 0 < 1 / δ := one_div_pos.mpr hδ
      dsimp [C]
      nlinarith [abs_nonneg z]
    exact (hcompact r β t hβ hr ht ht1 hu.1 hu.2).trans
      (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
  · have hgap : δ ≤ |(r : ℝ) * t - Profile.u0| := by
      by_cases hlo : (r : ℝ) * t < δ
      · apply (show δ ≤ -((r : ℝ) * t - Profile.u0) by dsimp [δ] at *; linarith).trans
        exact neg_le_abs _
      · have hhi : 3 * Profile.u0 / 2 < (r : ℝ) * t := by
          by_contra h
          exact hu ⟨le_of_not_gt hlo, le_of_not_gt h⟩
        apply (show δ ≤ (r : ℝ) * t - Profile.u0 by dsimp [δ]; linarith).trans
        exact le_abs_self _
    have hinv : (sqrt t)⁻¹ ≤ |z| / δ := by
      calc
        (sqrt t)⁻¹ = δ / (sqrt t * δ) := by field_simp
        _ ≤ |(r : ℝ) * t - Profile.u0| / (sqrt t * δ) :=
          div_le_div_of_nonneg_right hgap (by positivity)
        _ = |z| / δ := by
          dsimp [z, coreCoordinate]
          rw [abs_div, abs_of_pos hs]
          ring
    have hcoeff : |z| / δ ≤ C * (1 + |z|) := by
      have hdelta : 0 < δ⁻¹ := inv_pos.mpr hδ
      dsimp [C]
      simp only [div_eq_mul_inv, one_mul]
      nlinarith [mul_nonneg hK.le (abs_nonneg z)]
    exact (normalizedWeight_global_gaussian r hβ ht).trans
      (mul_le_mul_of_nonneg_right (hinv.trans hcoeff) (Real.exp_pos _).le)

end LineSize.EulerKernel
end

noncomputable section
/-! The exact formal generating function of the line-size tuple count.
The infinite core sum is defined coefficientwise; only finitely many core
lengths contribute to each coefficient. -/
namespace LineSize.Generating

open Finset PowerSeries

theorem coeff_coreTerm_eq_zero_of_gt (r n : ℕ) (h : n < r) :
    coeff n (coreTerm r)=0 := by
  rw [coeff_coreTerm,exactCoreSizes_eq_empty_of_gt r n h,card_empty,Nat.cast_zero]

theorem coeff_largeCoreTerm_eq_zero_of_gt (r n : ℕ) (hr : 3 ≤ r) (h : n < r) :
    coeff n (largeCoreTerm r)=0 := by
  rw [← coreTerm_of_ge_three r hr]
  exact coeff_coreTerm_eq_zero_of_gt r n h

/-- The coefficientwise sum over all core lengths at least three.
The omitted terms vanish by `coeff_largeCoreTerm_eq_zero_of_gt`. -/
def largeCoreSeries : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ∑ r ∈ Ico 3 (n+1), coeff n (largeCoreTerm r))

@[simp] theorem coeff_largeCoreSeries (n : ℕ) :
    coeff n largeCoreSeries=∑ r ∈ Ico 3 (n+1), coeff n (largeCoreTerm r) := by
  simp only [largeCoreSeries,PowerSeries.coeff_mk]

theorem coeff_tupleCostSeries_eq_core_sum (n : ℕ) :
    coeff n tupleCostSeries=∑ r ∈ range (n+1), coeff n (coreTerm r) := by
  rw [coeff_tupleCostSeries,exactCount_eq_sum_coreCounts,Nat.cast_sum]
  simp only [coeff_coreTerm]

theorem sum_range_eq_three_add_Ico (n : ℕ) (f : ℕ → ℚ)
    (h : ∀ r, n < r → f r=0) :
    (∑ r ∈ range (n+1), f r)=f 0+f 1+f 2+∑ r ∈ Ico 3 (n+1), f r := by
  by_cases hn : 2 ≤ n
  · have hsplit := sum_range_add_sum_Ico f (show 3 ≤ n+1 by omega)
    have hfirst : (∑ r ∈ range 3, f r)=f 0+f 1+f 2 := by
      simp only [sum_range_succ,sum_range_zero,zero_add]
    rw [hfirst] at hsplit
    exact hsplit.symm
  · have hsmall : n=0 ∨ n=1 := by omega
    rcases hsmall with rfl | rfl
    · simp [h 1 (by omega),h 2 (by omega)]
    · simp [sum_range_succ,h 2 (by omega)]

/-- The complete exact-cost generating function. The finite products
`gapSeries r` are the inverses of `∏_{j=1}^r (1-X^j)`. -/
theorem tupleCostSeries_eq :
    tupleCostSeries=1+(PowerSeries.X : PowerSeries ℚ)^3*gapSeries 1+
      (PowerSeries.X : PowerSeries ℚ)^6*gapSeries 2+largeCoreSeries := by
  ext n
  rw [coeff_tupleCostSeries_eq_core_sum,
    sum_range_eq_three_add_Ico n (fun r => coeff n (coreTerm r))
      (fun r hr => coeff_coreTerm_eq_zero_of_gt r n hr)]
  simp only [map_add,coreTerm_zero,coreTerm_one,coreTerm_two,coeff_largeCoreSeries]
  congr 1
  apply sum_congr rfl
  intro r hr
  rw [coreTerm_of_ge_three r (mem_Ico.mp hr).1]

/-- The cumulative count has the asserted generating function after
the factor `1-X` is removed. -/
theorem one_sub_X_mul_tupleCountSeries_eq :
    (1-(PowerSeries.X : PowerSeries ℚ))*tupleCountSeries=
      1+(PowerSeries.X : PowerSeries ℚ)^3*gapSeries 1+
        (PowerSeries.X : PowerSeries ℚ)^6*gapSeries 2+largeCoreSeries := by
  rw [one_sub_X_mul_tupleCountSeries,tupleCostSeries_eq]

theorem coeff_largeCoreTerm (r n : ℕ) :
    coeff n (largeCoreTerm r)=
      (2^(r-3)) • ((if r^2 ≤ n then (gapCount r (n-r^2) : ℚ) else 0)+
        (if r^2+r ≤ n then (gapCount r (n-(r^2+r)) : ℚ) else 0)) := by
  rw [largeCoreTerm,map_nsmul,mul_add,mul_one,add_mul,← pow_add,map_add,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul']
  simp only [coeff_gapSeries]

/-- An explicit finite coefficient formula for every exact tuple cost. -/
theorem exactCount_formula (n : ℕ) :
    (exactCount n : ℚ)=(if n=0 then 1 else 0)+
      (if 3 ≤ n then (gapCount 1 (n-3) : ℚ) else 0)+
      (if 6 ≤ n then (gapCount 2 (n-6) : ℚ) else 0)+
      ∑ r ∈ Ico 3 (n+1), (2^(r-3)) •
        ((if r^2 ≤ n then (gapCount r (n-r^2) : ℚ) else 0)+
          (if r^2+r ≤ n then (gapCount r (n-(r^2+r)) : ℚ) else 0)) := by
  rw [← coeff_tupleCostSeries,tupleCostSeries_eq]
  simp only [map_add,PowerSeries.coeff_one,PowerSeries.coeff_X_pow_mul',coeff_gapSeries,
    coeff_largeCoreSeries,coeff_largeCoreTerm]

theorem largeCoreTerm_mul_denominator (r : ℕ) :
    largeCoreTerm r*(∏ j : Fin r, (1-(PowerSeries.X : PowerSeries ℚ)^(j.val+1)))=
      (2^(r-3)) • ((PowerSeries.X : PowerSeries ℚ)^(r^2)*
        (1+(PowerSeries.X : PowerSeries ℚ)^r)) := by
  rw [largeCoreTerm,smul_mul_assoc,mul_assoc,gapSeries_mul_denominator,mul_one]

end LineSize.Generating
end

noncomputable section
/-! Filling the selected carrier arrangement realizes a decreasing sequence
at its exact incidence cost. Generic padding gives every larger point count. -/
namespace LineSize

theorem Arrangement.fill_prefix (A : Arrangement) (k r : ℕ)
    (hk : A.carriers.card=k) (hrk : r ≤ k)
    (P : Finset Point) (d g : ℕ → ℕ) (hP : NoExtraLine A.carriers P)
    (hbase : ∀ i < k, (carrierPoints P (A.carrierAt hk i)).card=g i)
    (hcapacity : ∀ i < r, g i ≤ d i) :
    ∃ Q : Finset Point, P ⊆ Q ∧
      Q.card=P.card+(∑ i ∈ Finset.range r, (d i-g i)) ∧
      NoExtraLine A.carriers Q ∧
      ∀ i < k, (carrierPoints Q (A.carrierAt hk i)).card =
        if i < r then d i else g i := by
  classical
  have hfill : ∀ m, m ≤ r →
      ∃ Q : Finset Point, P ⊆ Q ∧
        Q.card=P.card+(∑ i ∈ Finset.range m, (d i-g i)) ∧
        NoExtraLine A.carriers Q ∧
        ∀ i < k, (carrierPoints Q (A.carrierAt hk i)).card =
          if i < m then d i else g i := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨P,Finset.Subset.refl _,by simp,hP,?_⟩
      intro i hi
      simpa using hbase i hi
    | succ m ih =>
      intro hm
      obtain ⟨Q,hPQ,hQcard,hQ,hcounts⟩ := ih (by omega)
      have hmk : m < k := by omega
      have hmr : m < r := by omega
      obtain ⟨R,hQR,hRcard,hR,hnewcounts⟩ := fill_carrier A.carriers Q
        (A.carrierAt hk m) (A.carrierAt_mem hk m hmk) A.slopes hQ (d m-g m)
      refine ⟨R,hPQ.trans hQR,?_,hR,?_⟩
      · rw [hRcard,hQcard,Finset.sum_range_succ]
        omega
      · intro i hi
        rw [hnewcounts _ (A.carrierAt_mem hk i hi),hcounts i hi]
        by_cases him : i=m
        · subst i
          have hcap := hcapacity m hmr
          simp only [lt_self_iff_false,ite_false,ite_true,Nat.lt_succ_self]
          omega
        · have hne := A.carrierAt_ne hk i m hi hmk him
          by_cases hil : i < m
          · have his : i < m+1 := by omega
            simp [hne,hil,his]
          · have his : ¬i < m+1 := by omega
            simp [hne,hil,his]
  exact hfill r le_rfl

theorem exists_carrier_realization (d : ℕ → ℕ) (k : ℕ) (hd : Decreasing d k) :
    ∃ A : Arrangement, ∃ hk : A.carriers.card=k, ∃ P : Finset Point,
      NoExtraLine A.carriers P ∧ P.card=pointCost d k ∧
      ∀ i < k, (carrierPoints P (A.carrierAt hk i)).card=d i := by
  obtain ⟨r,hr⟩ := exists_core_length d k hd
  obtain ⟨A,hk⟩ := exists_arrangement k
  obtain ⟨P,hP,hPcard,hbase⟩ := A.selected_points_exist d k r hk
  obtain ⟨Q,hPQ,hQcard,hQ,hcounts⟩ := A.fill_prefix k r hk hr.1 P d
    (SelectedGraph.degree d k r) hP hbase
    (fun i hi => SelectedGraph.core_degree_le d k r hd hr i hi)
  refine ⟨A,hk,Q,hQ,?_,?_⟩
  · rw [hQcard,hPcard]
    exact SelectedGraph.cost_identity d k r hd hr
  · intro i hi
    by_cases hir : i < r
    · simpa only [if_pos hir] using hcounts i hi
    · rw [hcounts i hi,if_neg hir]
      exact SelectedGraph.tail_degree d k r hd hr i (by omega) hi

theorem exists_padded_carrier_realization (d : ℕ → ℕ) (k n : ℕ)
    (hd : Decreasing d k) (hcost : pointCost d k ≤ n) :
    ∃ A : Arrangement, ∃ hk : A.carriers.card=k, ∃ P : Finset Point,
      NoExtraLine A.carriers P ∧ P.card=n ∧
      ∀ i < k, (carrierPoints P (A.carrierAt hk i)).card=d i := by
  obtain ⟨A,hk,P,hP,hPcard,hcounts⟩ := exists_carrier_realization d k hd
  obtain ⟨Q,hPQ,hQcard,hQ,hpreserve⟩ :=
    pad_to_card A.carriers P hP n (by omega)
  refine ⟨A,hk,Q,hQ,hQcard,?_⟩
  intro i hi
  rw [hpreserve _ (A.carrierAt_mem hk i hi),hcounts i hi]

end LineSize
end

noncomputable section
/-! Limits of the literal finite geometric product, with an arbitrary real
centering. The hypotheses concern its actual first and second moments.
The logarithmic error and the extra geometric factor are proved here. -/
namespace LineSize.Geometric

open Real Filter
open scoped Topology

theorem linear_add (x y : ℝ) : linear (x + y) = linear x + linear y := by
  unfold linear
  push_cast
  ring

theorem linear_continuous : Continuous linear := by
  unfold linear
  fun_prop

theorem extra_perturbation_tendsto {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (y : ℝ) :
    Tendsto (fun k => perturbation (exp (-t k)) (t k * sqrt (t k) * y)) l (𝓝 0) := by
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  have hlim : Tendsto (fun k => sqrt (t k) * |y|) l (𝓝 0) := by
    simpa only [zero_mul] using hsqrt.mul_const |y|
  have hbound : ∀ᶠ k in l,
      ‖perturbation (exp (-t k)) (t k * sqrt (t k) * y)‖ ≤ sqrt (t k) * |y| := by
    filter_upwards [htpos] with k hk
    have h := parameter_perturbation_le 0 hk (t k * sqrt (t k) * y)
    have hs : 0 < sqrt (t k) := Real.sqrt_pos.mpr hk
    have hid : |t k * sqrt (t k) * y| / t k = sqrt (t k) * |y| := by
      rw [abs_mul, abs_of_pos (mul_pos hk hs)]
      field_simp
    simpa only [parameter, Nat.cast_zero, zero_add, mul_one, one_mul, hid] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Filter.Eventually.of_forall (fun k => norm_nonneg _)) hbound hlim

theorem extra_factor_tendsto {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (y : ℝ) :
    Tendsto (fun k => scalarFactor (exp (-t k)) (t k * sqrt (t k) * y)) l (𝓝 1) := by
  have hw := extra_perturbation_tendsto ht htpos y
  have h1 : Tendsto (fun _ : α => (1 : ℂ)) l (𝓝 1) := tendsto_const_nhds
  have hinv := (h1.sub hw).inv₀ (by norm_num : (1 : ℂ) - 0 ≠ 0)
  simp only [sub_zero, inv_one] at hinv
  apply hinv.congr'
  filter_upwards [htpos] with k hk
  have hq : exp (-t k) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  exact (scalarFactor_eq_inv_one_sub hq _).symm

theorem centered_quadratic_rescaled (r : ℕ) {t : ℝ} (ht : 0 < t) (s y : ℝ) :
    linear (s * (t * sqrt t * y)) + quadratic r t (t * sqrt t * y) =
      linear ((t * sqrt t * (s + EulerKernel.weightedMean r t)) * y) -
        (((t ^ 3 * EulerKernel.weightedVariance r t) * y ^ 2 / 2 : ℝ) : ℂ) := by
  have hsq : (t * sqrt t * y) ^ 2 = t ^ 3 * y ^ 2 := by
    calc
      _ = t ^ 2 * (sqrt t) ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt ht.le]; ring
  unfold quadratic
  rw [← add_sub_assoc, ← linear_add]
  have hm : s * (t * sqrt t * y) +
      (t * sqrt t * y) * EulerKernel.weightedMean r t =
      (t * sqrt t * (s + EulerKernel.weightedMean r t)) * y := by ring
  rw [hm, hsq]
  congr 2
  ring

theorem centered_product_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t s : α → ℝ} {b m v : ℝ}
    (hb : 0 < b) (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hr : ∀ᶠ k in l, (r k : ℝ) * t k ≤ b)
    (hm : Tendsto (fun k => t k * sqrt (t k) *
      (s k + EulerKernel.weightedMean (r k) (t k))) l (𝓝 m))
    (hv : Tendsto (fun k => t k ^ 3 * EulerKernel.weightedVariance (r k) (t k)) l (𝓝 v))
    (y : ℝ) :
    Tendsto (fun k => phase (s k * (t k * sqrt (t k) * y)) *
      characteristic (r k) (t k) (t k * sqrt (t k) * y) *
        scalarFactor (exp (-t k)) (t k * sqrt (t k) * y)) l
      (𝓝 (Complex.exp (linear (m * y) - ((v * y ^ 2 / 2 : ℝ) : ℂ)))) := by
  have hmean := (linear_continuous.tendsto (m * y)).comp (hm.mul_const y)
  have hvariance := (Complex.continuous_ofReal.tendsto (v * y ^ 2 / 2)).comp
    ((hv.mul_const (y ^ 2)).div_const 2)
  have hpoly := hmean.sub hvariance
  have herr := logarithm_scaled_error_tendsto hb ht htpos hr y
  have hsum := hpoly.add herr
  simp only [add_zero] at hsum
  have hlog : Tendsto (fun k =>
      linear (s k * (t k * sqrt (t k) * y)) +
        logarithm (r k) (t k) (t k * sqrt (t k) * y)) l
      (𝓝 (linear (m * y) - ((v * y ^ 2 / 2 : ℝ) : ℂ))) := by
    apply hsum.congr'
    filter_upwards [htpos] with k hk
    dsimp only [Function.comp_apply]
    rw [← centered_quadratic_rescaled (r k) hk (s k) y]
    ring
  have hexp := (Complex.continuous_exp.tendsto _).comp hlog
  have hresult := hexp.mul (extra_factor_tendsto ht htpos y)
  simp only [mul_one] at hresult
  apply hresult.congr'
  filter_upwards [htpos] with k hk
  dsimp only [Function.comp_apply]
  rw [Complex.exp_add, exp_logarithm (r k) hk, phase, linear]

end LineSize.Geometric
end

noncomputable section
/-! The pointwise Gaussian limit of the literal positive core weights.
The core index may move with the scale; its normalized coordinate is the
only location hypothesis. -/
namespace LineSize.EulerKernel

open Real Set Filter
open scoped Topology

theorem productDenominator_continuous : Continuous productDenominator := by
  unfold productDenominator
  fun_prop

@[simp] theorem productDenominator_u0 : productDenominator Profile.u0 = Real.pi := by
  rw [productDenominator, Profile.exp_neg_u0]
  ring

theorem core_scaled_argument_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => (r k : ℝ) * t k) l (𝓝 Profile.u0) := by
  apply (Saddle.scaled_argument_tendsto ht hz).congr'
  filter_upwards [htpos] with k hk
  exact (coreCoordinate_identity (r k) hk).symm

theorem core_eventually_compact {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    ∀ᶠ k in l, 0 < r k ∧ Profile.u0 / 2 ≤ (r k : ℝ) * t k ∧
      (r k : ℝ) * t k ≤ 3 * Profile.u0 / 2 := by
  have hu0 := Profile.u0_pos
  have hu := core_scaled_argument_tendsto ht htpos hz
  have hi : Ioo (Profile.u0 / 2) (3 * Profile.u0 / 2) ∈ 𝓝 Profile.u0 :=
    Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [htpos, hu.eventually hi] with k hk hki
  have hrR : (0 : ℝ) < r k := by nlinarith [hki.1]
  refine ⟨?_, hki.1.le, hki.2.le⟩
  exact_mod_cast hrR

theorem correctionError_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => regularError (r k) (t k) - stirlingError (r k)) l (𝓝 0) := by
  have hu0 := Profile.u0_pos
  obtain ⟨C, _, hbound⟩ := correctionError_uniform
    (show 0 < Profile.u0 / 2 by positivity) (show 0 < 3 * Profile.u0 / 2 by positivity)
  have hcompact := core_eventually_compact ht htpos hz
  have hmajorant : ∀ᶠ k in l,
      |regularError (r k) (t k) - stirlingError (r k)| ≤ C * t k := by
    filter_upwards [htpos, hcompact] with k hk hkc
    exact hbound (r k) (t k) hkc.1 hk hkc.2.1 hkc.2.2
  have hC : Tendsto (fun _ : α => C) l (𝓝 C) := tendsto_const_nhds
  have hlim : Tendsto (fun k => C * t k) l (𝓝 0) := by
    simpa only [mul_zero] using hC.mul ht
  have habs := squeeze_zero' (Filter.Eventually.of_forall (fun k =>
    abs_nonneg (regularError (r k) (t k) - stirlingError (r k)))) hmajorant hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

theorem core_phase_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => (Profile.Phi ((r k : ℝ) * t k) - Profile.A) / t k)
      l (𝓝 (-(3 / 2 : ℝ) * z0 ^ 2)) := by
  apply (Saddle.phase_scaled_tendsto ht htpos hz).congr'
  filter_upwards [htpos] with k hk
  rw [← coreCoordinate_identity (r k) hk]

theorem normalizedWeight_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ} (β : ℝ)
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => normalizedWeight (r k) β (t k)) l
      (𝓝 (exp (-β * Profile.u0) / sqrt Real.pi * exp (-(3 / 2 : ℝ) * z0 ^ 2))) := by
  have hu := core_scaled_argument_tendsto ht htpos hz
  have hphase := core_phase_tendsto ht htpos hz
  have hβ : Tendsto (fun _ : α => β) l (𝓝 β) := tendsto_const_nhds
  have hexponent := hphase.sub (hβ.mul hu)
  have hnum := (Real.continuous_exp.tendsto _).comp hexponent
  have hden : Tendsto (fun k => productDenominator ((r k : ℝ) * t k))
      l (𝓝 Real.pi) := by
    simpa only [Function.comp_def, productDenominator_u0] using
      productDenominator_continuous.continuousAt.tendsto.comp hu
  have hsqrt := (Real.continuous_sqrt.tendsto Real.pi).comp hden
  have herror := correctionError_tendsto ht htpos hz
  have he := (Real.continuous_exp.tendsto 0).comp herror
  have hlim := (hnum.div hsqrt (Real.sqrt_pos.mpr Real.pi_pos).ne').mul he
  have hvalue :
      exp (-(3 / 2 : ℝ) * z0 ^ 2 - β * Profile.u0) / sqrt Real.pi * exp 0 =
        exp (-β * Profile.u0) / sqrt Real.pi * exp (-(3 / 2 : ℝ) * z0 ^ 2) := by
    rw [Real.exp_zero, mul_one,
      show -(3 / 2 : ℝ) * z0 ^ 2 - β * Profile.u0 =
        -β * Profile.u0 + -(3 / 2 : ℝ) * z0 ^ 2 by ring, Real.exp_add]
    ring
  rw [hvalue] at hlim
  apply hlim.congr'
  filter_upwards [htpos, core_eventually_compact ht htpos hz] with k hk hkc
  exact (normalizedWeight_correction_exact hkc.1 hk).symm

end LineSize.EulerKernel
end

noncomputable section
/-! Exact realizability of the large line-size record of a finite set of
distinct points in the real plane. -/
namespace LineSize

theorem Arrangement.carrierAt_surjective (A : Arrangement) {k : ℕ}
    (hk : A.carriers.card=k) (c : Carrier) (hc : c ∈ A.carriers) :
    ∃ i < k, A.carrierAt hk i=c := by
  let j : Fin k := A.carriers.equivFinOfCardEq hk ⟨c,hc⟩
  refine ⟨j.val,j.isLt,?_⟩
  simp only [Arrangement.carrierAt,dif_pos j.isLt]
  change ((A.carriers.equivFinOfCardEq hk).symm j).val=c
  simp [j]

theorem linePoints_eq_carrierPoints (P : Finset Point) (D : Carrier)
    (a b : Point) (ha : OnCarrier D a) (hb : OnCarrier D b) (hab : a ≠ b) :
    linePoints P a b=carrierPoints P D := by
  ext p
  simp only [mem_linePoints,mem_carrierPoints,carrierLine_pair D a b ha hb hab,
    mem_carrierLine]

theorem hasLineSize_of_carrier_count (P : Finset Point) (D : Carrier) (s : ℕ)
    (hcount : (carrierPoints P D).card=s) (hs : 2 ≤ s) : HasLineSize P s := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp
    (show 1 < (carrierPoints P D).card by omega)
  obtain ⟨haP,haD⟩ := (mem_carrierPoints P D a).mp ha
  obtain ⟨hbP,hbD⟩ := (mem_carrierPoints P D b).mp hb
  refine ⟨a,haP,b,hbP,hab,?_⟩
  rw [linePoints_eq_carrierPoints P D a b haD hbD hab,hcount]

theorem carrier_of_large_line (C : Finset Carrier) (P : Finset Point)
    (hP : NoExtraLine C P) (s : ℕ) (hs : HasLineSize P s) (hlarge : 3 ≤ s) :
    ∃ c ∈ C, (carrierPoints P c).card=s := by
  obtain ⟨a,ha,b,hb,hab,hcard⟩ := hs
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card_iff.mp
    (show 2 < (linePoints P a b).card by omega)
  obtain ⟨hpP,hpL⟩ := (mem_linePoints P a b p).mp hp
  obtain ⟨hqP,hqL⟩ := (mem_linePoints P a b q).mp hq
  obtain ⟨hrP,hrL⟩ := (mem_linePoints P a b r).mp hr
  obtain ⟨c,hc,hL⟩ := hP a b p q r hpP hqP hrP hpq hpr hqr hpL hqL hrL
  have he : linePoints P a b=carrierPoints P c := by
    ext x
    simp only [mem_linePoints,mem_carrierPoints,hL,mem_carrierLine]
  exact ⟨c,hc,he ▸ hcard⟩

theorem large_record_of_carrier_realization (A : Arrangement) (k : ℕ)
    (hk : A.carriers.card=k) (P : Finset Point) (d : ℕ → ℕ)
    (hP : NoExtraLine A.carriers P)
    (hcount : ∀ i < k, (carrierPoints P (A.carrierAt hk i)).card=d i)
    (hlarge : ∀ i < k, 3 ≤ d i) :
    largeLineSizeRecord P=(Finset.range k).image d := by
  classical
  ext s
  rw [mem_largeLineSizeRecord,Finset.mem_image]
  constructor
  · rintro ⟨hs,hbig⟩
    obtain ⟨c,hc,hcs⟩ := carrier_of_large_line A.carriers P hP s hs hbig
    obtain ⟨i,hi,he⟩ := A.carrierAt_surjective hk c hc
    refine ⟨i,Finset.mem_range.mpr hi,?_⟩
    have h := hcount i hi
    rw [he,hcs] at h
    exact h.symm
  · rintro ⟨i,hi,rfl⟩
    have hik := Finset.mem_range.mp hi
    exact ⟨hasLineSize_of_carrier_count P _ (d i) (hcount i hik)
      (by have := hlarge i hik; omega),hlarge i hik⟩

theorem exists_large_record_iff (n : ℕ) (S : Finset ℕ) :
    (∃ P : Finset Point, P.card=n ∧ largeLineSizeRecord P=S) ↔
      (∀ s ∈ S, 3 ≤ s) ∧ tupleCost S ≤ n := by
  constructor
  · rintro ⟨P,hP,hrecord⟩
    have hlarge : ∀ s ∈ S, 3 ≤ s := by
      intro s hs
      rw [← hrecord] at hs
      exact ((mem_largeLineSizeRecord P s).mp hs).2
    refine ⟨hlarge,?_⟩
    rw [tupleCost,← hP]
    apply realizable_cost_le P (tupleAt S) S.card
    · intro i hi
      have hs : tupleAt S i ∈ largeLineSizeRecord P := by
        rw [hrecord]
        exact tupleAt_mem S i hi
      exact ((mem_largeLineSizeRecord P _).mp hs).1
    · intro i j hij hj
      exact (tupleAt_decreasing S i j hij hj).ne'
  · rintro ⟨hlarge,hcost⟩
    obtain ⟨A,hk,P,hP,hcard,hcounts⟩ := exists_padded_carrier_realization
      (tupleAt S) S.card n (tupleAt_decreasing S) hcost
    refine ⟨P,hcard,?_⟩
    rw [large_record_of_carrier_realization A S.card hk P (tupleAt S) hP hcounts
      (tupleAt_ge_three S hlarge),tupleAt_image_range]

theorem feasibleSizes_iff_realizable (n : ℕ) (S : Finset ℕ) :
    S ∈ feasibleSizes n ↔
      ∃ P : Finset Point, P.card=n ∧ largeLineSizeRecord P=S := by
  rw [mem_feasibleSizes,exists_large_record_iff]

end LineSize
end

noncomputable section
/-! Limits of the actual finite geometric moments along a moving core index.
The Euler--Riemann errors are uniform only on a fixed compact interval for
`r * t`; convergence of the core coordinate supplies that interval. -/
namespace LineSize.EulerKernel

open Real Set Filter MeasureTheory
open scoped Topology

private theorem tendsto_zero_of_eventually_abs_le {α : Type*} {l : Filter α}
    {e s : α → ℝ} (hs : Tendsto s l (𝓝 0))
    (hbound : ∀ᶠ k in l, |e k| ≤ s k) : Tendsto e l (𝓝 0) := by
  have habs := squeeze_zero'
    (Filter.Eventually.of_forall (fun k => abs_nonneg (e k))) hbound hs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs] using habs

theorem weightedVariance_scaled_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => t k ^ 3 * weightedVariance (r k) (t k)) l (𝓝 Profile.V0) := by
  have hu0 := Profile.u0_pos
  obtain ⟨C, _, hbound⟩ := weightedVariance_error_uniform
    (show 0 < 3 * Profile.u0 / 2 by positivity)
  have hcompact := core_eventually_compact ht htpos hz
  have ht1 : ∀ᶠ k in l, t k ≤ 1 :=
    (ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun _ hk => hk.le)
  have hmajorant : ∀ᶠ k in l,
      |t k ^ 3 * weightedVariance (r k) (t k) - Profile.V ((r k : ℝ) * t k)|
        ≤ C * t k := by
    filter_upwards [htpos, ht1, hcompact] with k hk hk1 hkc
    exact hbound (r k) (t k) hk hk1 hkc.2.2
  have hC : Tendsto (fun _ : α => C) l (𝓝 C) := tendsto_const_nhds
  have he := tendsto_zero_of_eventually_abs_le
    (by simpa only [mul_zero] using hC.mul ht) hmajorant
  have hV : Tendsto (fun k => Profile.V ((r k : ℝ) * t k)) l (𝓝 Profile.V0) :=
    (Saddle.hasDerivAt_V Profile.u0_pos).continuousAt.tendsto.comp
      (core_scaled_argument_tendsto ht htpos hz)
  simpa only [sub_add_cancel, zero_add] using he.add hV

theorem weightedMean_scaled_error_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k =>
      (t k ^ 2 * weightedMean (r k) (t k) -
        (∫ x in 0..((r k : ℝ) * t k), Profile.meanKernel x)) / sqrt (t k))
      l (𝓝 0) := by
  have hu0 := Profile.u0_pos
  obtain ⟨C, _, hbound⟩ := weightedMean_error_uniform
    (show 0 < 3 * Profile.u0 / 2 by positivity)
  have hcompact := core_eventually_compact ht htpos hz
  have ht1 : ∀ᶠ k in l, t k ≤ 1 :=
    (ht.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun _ hk => hk.le)
  have hmajorant : ∀ᶠ k in l,
      |(t k ^ 2 * weightedMean (r k) (t k) -
        (∫ x in 0..((r k : ℝ) * t k), Profile.meanKernel x)) / sqrt (t k)|
        ≤ C * sqrt (t k) := by
    filter_upwards [htpos, ht1, hcompact] with k hk hk1 hkc
    have hs : 0 < sqrt (t k) := Real.sqrt_pos.mpr hk
    rw [abs_div, abs_of_pos hs]
    calc
      _ ≤ (C * t k) / sqrt (t k) :=
        div_le_div_of_nonneg_right (hbound (r k) (t k) hk hk1 hkc.2.2) hs.le
      _ = C * sqrt (t k) := by rw [mul_div_assoc, Real.div_sqrt]
  have hC : Tendsto (fun _ : α => C) l (𝓝 C) := tendsto_const_nhds
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  exact tendsto_zero_of_eventually_abs_le
    (by simpa only [mul_zero] using hC.mul hsqrt) hmajorant

private theorem centered_mean_algebra (R W J A β s t : ℝ)
    (hs : s ≠ 0) (hst : s ^ 2 = t) :
    t * s * (R ^ 2 + β * R + W - A / t ^ 2) =
      ((R * t) ^ 2 + J - A) / s + β * (R * t) * s + (t ^ 2 * W - J) / s := by
  subst t
  field_simp
  ring

theorem centeredMean_scaled_identity (r : ℕ) {t : ℝ} (ht : 0 < t) (β : ℝ) :
    t * sqrt t * ((r : ℝ) ^ 2 + β * (r : ℝ) + weightedMean r t - Profile.A / t ^ 2) =
      (Profile.M ((r : ℝ) * t) - Profile.A) / sqrt t +
        β * ((r : ℝ) * t) * sqrt t +
        (t ^ 2 * weightedMean r t -
          (∫ x in 0..((r : ℝ) * t), Profile.meanKernel x)) / sqrt t := by
  exact centered_mean_algebra (r : ℝ) (weightedMean r t)
    (∫ x in 0..((r : ℝ) * t), Profile.meanKernel x) Profile.A β (sqrt t) t
    (Real.sqrt_pos.mpr ht).ne' (Real.sq_sqrt ht.le)

theorem centeredMean_scaled_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ} (β : ℝ)
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => coreCoordinate (r k) (t k)) l (𝓝 z0)) :
    Tendsto (fun k => t k * sqrt (t k) *
      ((r k : ℝ) ^ 2 + β * (r k : ℝ) + weightedMean (r k) (t k) - Profile.A / t k ^ 2))
      l (𝓝 (z0 * (3 * Profile.u0))) := by
  have hm : Tendsto
      (fun k => (Profile.M ((r k : ℝ) * t k) - Profile.A) / sqrt (t k))
      l (𝓝 (z0 * (3 * Profile.u0))) := by
    apply (Saddle.mean_scaled_tendsto ht htpos hz).congr'
    filter_upwards [htpos] with k hk
    rw [← coreCoordinate_identity (r k) hk]
  have hβ : Tendsto (fun _ : α => β) l (𝓝 β) := tendsto_const_nhds
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  have hlinear : Tendsto (fun k => β * ((r k : ℝ) * t k) * sqrt (t k))
      l (𝓝 0) := by
    simpa only [mul_zero] using
      (hβ.mul (core_scaled_argument_tendsto ht htpos hz)).mul hsqrt
  have he := weightedMean_scaled_error_tendsto ht htpos hz
  have hlim := (hm.add hlinear).add he
  simp only [add_zero] at hlim
  apply hlim.congr'
  filter_upwards [htpos] with k hk
  exact (centeredMean_scaled_identity (r k) hk β).symm

end LineSize.EulerKernel
end

noncomputable section
/-! At fixed point count the large record determines the full line-size
record. Consequently the actual geometric count is exactly the tuple count. -/
namespace LineSize

theorem hasLineSize_card_of_collinear (P : Finset Point)
    (hP : Collinear ℝ (P : Set Point)) (hcard : 2 ≤ P.card) :
    HasLineSize P P.card := by
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (show 1 < P.card by omega)
  exact ⟨a,ha,b,hb,hab,congrArg Finset.card
    (linePoints_eq_self_of_collinear P hP a b ha hb hab)⟩

theorem collinear_of_hasLineSize_card (P : Finset Point)
    (hs : HasLineSize P P.card) : Collinear ℝ (P : Set Point) := by
  classical
  obtain ⟨a,ha,b,hb,hab,hcard⟩ := hs
  have hpoints : linePoints P a b=P :=
    Finset.eq_of_subset_of_card_le (linePoints_subset P a b) hcard.ge
  apply (collinear_iff_of_mem (k := ℝ) (show a ∈ (P : Set Point) from ha)).mpr
  refine ⟨(b -ᵥ a : Point),?_⟩
  intro q hq
  have hline : q ∈ line[ℝ,a,b] :=
    ((mem_linePoints P a b q).mp (hpoints.symm ▸ hq)).2
  obtain ⟨t,ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hline
  exact ⟨t,by simpa only [AffineMap.lineMap_apply] using ht.symm⟩

theorem lineSizeRecord_eq_singleton_of_collinear (P : Finset Point)
    (hP : Collinear ℝ (P : Set Point)) (hcard : 2 ≤ P.card) :
    lineSizeRecord P={P.card} := by
  ext s
  rw [mem_lineSizeRecord,Finset.mem_singleton]
  constructor
  · exact hasLineSize_eq_card_of_collinear P hP
  · rintro rfl
    exact hasLineSize_card_of_collinear P hP hcard

theorem full_record_eq_of_no_two (P Q : Finset Point)
    (hcard : 2 ≤ P.card) (hcards : P.card=Q.card)
    (hlarge : largeLineSizeRecord P=largeLineSizeRecord Q)
    (hno : ¬HasLineSize P 2) : lineSizeRecord P=lineSizeRecord Q := by
  have hPcol : Collinear ℝ (P : Set Point) := by
    by_contra hn
    exact hno (ordinary_line_exists P hn)
  have hPfull := hasLineSize_card_of_collinear P hPcol hcard
  have hbig : 3 ≤ P.card := by
    by_contra hn
    have he : P.card=2 := by omega
    exact hno (he ▸ hPfull)
  have hQfull : HasLineSize Q P.card := by
    apply ((mem_largeLineSizeRecord Q P.card).mp ?_).1
    rw [← hlarge]
    exact (mem_largeLineSizeRecord P P.card).mpr ⟨hPfull,hbig⟩
  have hQcol : Collinear ℝ (Q : Set Point) :=
    collinear_of_hasLineSize_card Q (hcards ▸ hQfull)
  rw [lineSizeRecord_eq_singleton_of_collinear P hPcol hcard,
    lineSizeRecord_eq_singleton_of_collinear Q hQcol (by omega),hcards]

theorem lineSizeRecord_eq_of_large_eq (P Q : Finset Point)
    (hcards : P.card=Q.card)
    (hlarge : largeLineSizeRecord P=largeLineSizeRecord Q) :
    lineSizeRecord P=lineSizeRecord Q := by
  by_cases hsmall : P.card ≤ 1
  · rw [lineSizeRecord_eq_empty_of_card_le_one P hsmall,
      lineSizeRecord_eq_empty_of_card_le_one Q (by omega)]
  · have hcard : 2 ≤ P.card := by omega
    by_cases hPtwo : HasLineSize P 2
    · by_cases hQtwo : HasLineSize Q 2
      · rw [lineSizeRecord_eq_insert_two P hPtwo,
          lineSizeRecord_eq_insert_two Q hQtwo,hlarge]
      · exact (full_record_eq_of_no_two Q P (by omega) hcards.symm
          hlarge.symm hQtwo).symm
    · exact full_record_eq_of_no_two P Q hcard hcards hlarge hPtwo

def recordLargePart (record : Finset ℕ) : Finset ℕ := record.filter (3 ≤ ·)

@[simp] theorem recordLargePart_lineSizeRecord (P : Finset Point) :
    recordLargePart (lineSizeRecord P)=largeLineSizeRecord P := rfl

theorem recordLargePart_injOn_attainable (n : ℕ) :
    Set.InjOn recordLargePart (attainableRecords n : Set (Finset ℕ)) := by
  intro R hR S hS hRS
  obtain ⟨P,hP,hPR⟩ := (mem_attainableRecords n R).mp hR
  obtain ⟨Q,hQ,hQS⟩ := (mem_attainableRecords n S).mp hS
  have hlarge : largeLineSizeRecord P=largeLineSizeRecord Q := by
    rw [← recordLargePart_lineSizeRecord,← recordLargePart_lineSizeRecord,hPR,hQS]
    exact hRS
  exact hPR.symm.trans ((lineSizeRecord_eq_of_large_eq P Q (by omega) hlarge).trans hQS)

theorem attainable_large_records (n : ℕ) :
    (attainableRecords n).image recordLargePart=feasibleSizes n := by
  ext S
  rw [Finset.mem_image,feasibleSizes_iff_realizable]
  constructor
  · rintro ⟨R,hR,hRS⟩
    obtain ⟨P,hP,hPR⟩ := (mem_attainableRecords n R).mp hR
    refine ⟨P,hP,?_⟩
    rw [← recordLargePart_lineSizeRecord,hPR,hRS]
  · rintro ⟨P,hP,hPS⟩
    exact ⟨lineSizeRecord P,(mem_attainableRecords n _).mpr ⟨P,hP,rfl⟩,hPS⟩

theorem lineSizeCount_eq_tupleCount (n : ℕ) : lineSizeCount n=tupleCount n := by
  unfold lineSizeCount tupleCount
  rw [← attainable_large_records]
  exact (Finset.card_image_of_injOn (recordLargePart_injOn_attainable n)).symm

end LineSize
end

noncomputable section
/-! The actual normalized coefficient integrand. Its norm bound and moving
core limit are consequences of the finite product and moment estimates;
neither is an assumed local limit theorem. -/
namespace LineSize.Geometric

open Real Filter MeasureTheory
open scoped Topology

def centeredCharacteristic (r : ℕ) (β t y : ℝ) : ℂ :=
  phase (((r : ℝ) ^ 2 + β * (r : ℝ) - Profile.A / t ^ 2) * (t * sqrt t * y)) *
    characteristic r t (t * sqrt t * y) * scalarFactor (exp (-t)) (t * sqrt t * y)

def normalizedCoefficient (r : ℕ) (β t y : ℝ) : ℂ :=
  (EulerKernel.normalizedWeight r β t : ℂ) * centeredCharacteristic r β t y

def gaussianCoefficient (β : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((exp (-β * Profile.u0) / sqrt Real.pi : ℝ) : ℂ) * GaussianIntegral.saddleKernel p

theorem centeredCharacteristic_norm_le (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖centeredCharacteristic r β t y‖ ≤ Lattice.scaledMajorant r t y := by
  have hq : exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  rw [centeredCharacteristic, norm_mul, norm_mul, phase_norm, one_mul,
    characteristic_norm r ht]
  change Lattice.scaledMajorant r t y * ‖scalarFactor (exp (-t)) (t * sqrt t * y)‖ ≤ _
  exact mul_le_of_le_one_right (Lattice.scaledMajorant_nonneg r t y)
    (scalarFactor_norm_le_one (Real.exp_pos _).le hq _)

theorem normalizedCoefficient_norm_le (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ‖normalizedCoefficient r β t y‖ ≤
      EulerKernel.normalizedWeight r β t * Lattice.scaledMajorant r t y := by
  rw [normalizedCoefficient, norm_mul,
    Complex.norm_of_nonneg (EulerKernel.normalizedWeight_pos r β ht).le]
  exact mul_le_mul_of_nonneg_left (centeredCharacteristic_norm_le r β ht y)
    (EulerKernel.normalizedWeight_pos r β ht).le

theorem normalizedCoefficient_gaussian_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (β t y : ℝ), 0 ≤ β → 0 < t → t ≤ 1 →
      ‖normalizedCoefficient r β t y‖ ≤
        C * (1 + |EulerKernel.coreCoordinate r t|) *
          exp (-(EulerKernel.coreCoordinate r t) ^ 2) * Lattice.scaledMajorant r t y := by
  obtain ⟨C, hC, hbound⟩ := EulerKernel.normalizedWeight_gaussian_bound
  refine ⟨C, hC, ?_⟩
  intro r β t y hβ ht ht1
  exact (normalizedCoefficient_norm_le r β ht y).trans
    (mul_le_mul_of_nonneg_right (hbound r β t hβ ht ht1) (Lattice.scaledMajorant_nonneg r t y))

theorem centeredCharacteristic_continuous (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous (centeredCharacteristic r β t) := by
  have hq : exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have htheta : Continuous (fun y : ℝ => t * sqrt t * y) := by fun_prop
  have hc := (characteristic_continuous r ht).comp htheta
  have he := (scalarFactor_continuous (Real.exp_pos (-t)).le hq).comp htheta
  have hp : Continuous (fun y : ℝ =>
      phase (((r : ℝ) ^ 2 + β * (r : ℝ) - Profile.A / t ^ 2) * (t * sqrt t * y))) := by
    unfold phase
    fun_prop
  exact (hp.mul hc).mul he

theorem normalizedCoefficient_continuous (r : ℕ) (β : ℝ) {t : ℝ} (ht : 0 < t) :
    Continuous (normalizedCoefficient r β t) :=
  continuous_const.mul (centeredCharacteristic_continuous r β ht)

theorem centeredCharacteristic_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ} (β : ℝ)
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => EulerKernel.coreCoordinate (r k) (t k)) l (𝓝 z0)) (y : ℝ) :
    Tendsto (fun k => centeredCharacteristic (r k) β (t k) y) l
      (𝓝 (Complex.exp (linear ((z0 * (3 * Profile.u0)) * y) -
        ((Profile.V0 * y ^ 2 / 2 : ℝ) : ℂ)))) := by
  have hu0 := Profile.u0_pos
  have hr : ∀ᶠ k in l, (r k : ℝ) * t k ≤ 3 * Profile.u0 / 2 :=
    (EulerKernel.core_eventually_compact ht htpos hz).mono (fun _ h => h.2.2)
  have hm : Tendsto (fun k => t k * sqrt (t k) *
      (((r k : ℝ) ^ 2 + β * (r k : ℝ) - Profile.A / t k ^ 2) +
        EulerKernel.weightedMean (r k) (t k))) l (𝓝 (z0 * (3 * Profile.u0))) := by
    apply (EulerKernel.centeredMean_scaled_tendsto β ht htpos hz).congr'
    exact Filter.Eventually.of_forall (fun k => by ring)
  exact centered_product_tendsto (show 0 < 3 * Profile.u0 / 2 by positivity)
    ht htpos hr hm (EulerKernel.weightedVariance_scaled_tendsto ht htpos hz) y

theorem gaussianCoefficient_factor (β y x : ℝ) :
    (((exp (-β * Profile.u0) / sqrt Real.pi * exp (-(3 / 2 : ℝ) * x ^ 2)) : ℝ) : ℂ) *
      Complex.exp (linear ((x * (3 * Profile.u0)) * y) -
        ((Profile.V0 * y ^ 2 / 2 : ℝ) : ℂ)) = gaussianCoefficient β (y, x) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  unfold gaussianCoefficient GaussianIntegral.saddleKernel GaussianIntegral.kernel linear
  congr 2
  push_cast
  ring

theorem normalizedCoefficient_tendsto {α : Type*} {l : Filter α}
    {r : α → ℕ} {t : α → ℝ} {z0 : ℝ} (β : ℝ)
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k)
    (hz : Tendsto (fun k => EulerKernel.coreCoordinate (r k) (t k)) l (𝓝 z0)) (y : ℝ) :
    Tendsto (fun k => normalizedCoefficient (r k) β (t k) y)
      l (𝓝 (gaussianCoefficient β (y, z0))) := by
  have hw := (Complex.continuous_ofReal.tendsto _).comp
    (EulerKernel.normalizedWeight_tendsto β ht htpos hz)
  have hc := centeredCharacteristic_tendsto β ht htpos hz y
  have h := hw.mul hc
  rw [gaussianCoefficient_factor] at h
  simpa only [Function.comp_apply, normalizedCoefficient] using h

theorem integrable_gaussianCoefficient (β : ℝ) :
    Integrable (gaussianCoefficient β) (volume.prod volume) :=
  GaussianIntegral.integrable_saddleKernel.const_mul _

theorem integral_gaussianCoefficient (β : ℝ) :
    (∫ p : ℝ × ℝ, gaussianCoefficient β p ∂(volume.prod volume)) =
      ((exp (-β * Profile.u0) / sqrt Real.pi *
        (2 * Real.pi / sqrt (6 * Profile.A)) : ℝ) : ℂ) := by
  unfold gaussianCoefficient
  rw [integral_const_mul, GaussianIntegral.integral_saddleKernel, Complex.ofReal_mul]

end LineSize.Geometric
end

noncomputable section
/-! The two cumulative core branches with weight `2^r`.
The original domain is `r ≥ 3`, with a global factor `1/8`.
Extending to `r = 0,1,2` introduces an explicit correction series. -/
namespace LineSize.Generating.Branches

open Finset PowerSeries

def cumulativeCore (r : ℕ) : PowerSeries ℚ := geometric 1*coreTerm r

def smallCore : PowerSeries ℚ := cumulativeCore 0+cumulativeCore 1+cumulativeCore 2

def branchSeries (r : ℕ) (beta : Fin 2) : PowerSeries ℚ :=
  (2^r) • ((PowerSeries.X : PowerSeries ℚ)^(r^2+r*beta.val)*(geometric 1*gapSeries r))

def lowExtension : PowerSeries ℚ := ∑ r ∈ range 3, ∑ beta : Fin 2, branchSeries r beta

def extensionCorrection : PowerSeries ℚ :=
  (4 : ℕ) • geometric 1+2-(4 : ℕ) • (PowerSeries.X : PowerSeries ℚ)^2

def weightedCoefficient (n : ℕ) : ℚ :=
  ∑ r ∈ range (n+1), ∑ beta : Fin 2, coeff n (branchSeries r beta)

theorem countSeries_geometric_identity : tupleCountSeries=geometric 1*tupleCostSeries := by
  have hinv : geometric 1*(1-(PowerSeries.X : PowerSeries ℚ))=1 := by
    simpa only [pow_one] using geometric_mul_one_sub 1 (by omega)
  calc
    tupleCountSeries=1*tupleCountSeries := (one_mul _).symm
    _ = (geometric 1*(1-(PowerSeries.X : PowerSeries ℚ)))*tupleCountSeries := by rw [hinv]
    _ = geometric 1*tupleCostSeries := by rw [mul_assoc,one_sub_X_mul_tupleCountSeries]

theorem coeff_cumulativeCore_eq_zero (r n : ℕ) (hn : n < r) :
    coeff n (cumulativeCore r)=0 := by
  rw [cumulativeCore,PowerSeries.coeff_mul]
  apply sum_eq_zero
  intro p hp
  have hsum := mem_antidiagonal.mp hp
  rw [coeff_coreTerm_eq_zero_of_gt r p.2 (by omega),mul_zero]

theorem agree_core_sum (n : ℕ) :
    AgreeTo n tupleCostSeries (∑ r ∈ range (n+1), coreTerm r) := by
  intro m hm
  rw [coeff_tupleCostSeries_eq_core_sum,map_sum]
  apply sum_subset (range_mono (by omega))
  intro r _hr hnot
  have hnot' : ¬r < m+1 := by simpa only [mem_range] using hnot
  exact coeff_coreTerm_eq_zero_of_gt r m (by omega)

theorem coeff_count_eq_sum_core (n : ℕ) :
    coeff n tupleCountSeries=∑ r ∈ range (n+1), coeff n (cumulativeCore r) := by
  have h := agreeTo_mul n (geometric 1) tupleCostSeries (geometric 1)
    (∑ r ∈ range (n+1), coreTerm r) (agreeTo_refl n _) (agree_core_sum n)
  rw [countSeries_geometric_identity,h n le_rfl,mul_sum,map_sum]
  rfl

theorem coeff_count_split (n : ℕ) :
    coeff n tupleCountSeries=coeff n smallCore+
      ∑ r ∈ Ico 3 (n+1), coeff n (cumulativeCore r) := by
  rw [coeff_count_eq_sum_core,
    sum_range_eq_three_add_Ico n (fun r => coeff n (cumulativeCore r))
      (fun r hr => coeff_cumulativeCore_eq_zero r n hr)]
  simp only [smallCore,map_add]

theorem sum_branchSeries (r : ℕ) :
    (∑ beta : Fin 2, branchSeries r beta)=
      (2^r) • ((PowerSeries.X : PowerSeries ℚ)^(r^2)*
        (1+(PowerSeries.X : PowerSeries ℚ)^r)*(geometric 1*gapSeries r)) := by
  simp only [Fin.sum_univ_two,branchSeries,Fin.val_zero,Fin.val_one,
    Nat.mul_zero,Nat.mul_one,add_zero]
  rw [← smul_add]
  congr 1
  rw [pow_add]
  ring

theorem eight_cumulativeCore (r : ℕ) (hr : 3 ≤ r) :
    (8 : ℕ) • cumulativeCore r=∑ beta : Fin 2, branchSeries r beta := by
  have hpow : 8*2^(r-3)=2^r := by
    calc
      8*2^(r-3)=2^3*2^(r-3) := rfl
      _ = 2^(3+(r-3)) := (pow_add 2 3 (r-3)).symm
      _ = 2^r := by congr 1; omega
  rw [cumulativeCore,coreTerm_of_ge_three r hr,largeCoreTerm,
    mul_smul_comm,smul_smul,hpow,sum_branchSeries]
  congr 1
  ring

theorem eight_coeff_cumulativeCore (r n : ℕ) (hr : 3 ≤ r) :
    (8 : ℚ)*coeff n (cumulativeCore r)=∑ beta : Fin 2, coeff n (branchSeries r beta) := by
  have h := congrArg (coeff n) (eight_cumulativeCore r hr)
  rw [map_nsmul,map_sum] at h
  simpa only [nsmul_eq_mul,Nat.cast_ofNat] using h

/-- The original domain remains explicit: these branches start at core length three. -/
theorem eight_coeff_count_split (n : ℕ) :
    (8 : ℚ)*coeff n tupleCountSeries=(8 : ℚ)*coeff n smallCore+
      ∑ r ∈ Ico 3 (n+1), ∑ beta : Fin 2, coeff n (branchSeries r beta) := by
  rw [coeff_count_split,mul_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro r hr
  exact eight_coeff_cumulativeCore r n (mem_Ico.mp hr).1

theorem coeff_branchSeries_eq_zero (r n : ℕ) (beta : Fin 2) (hn : n < r) :
    coeff n (branchSeries r beta)=0 := by
  have hr : 1 ≤ r := by omega
  have hr2 : r ≤ r^2 := by
    simpa only [mul_one,pow_two] using Nat.mul_le_mul_left r hr
  have hbase : ¬r^2+r*beta.val ≤ n := by omega
  rw [branchSeries,map_nsmul,PowerSeries.coeff_X_pow_mul',if_neg hbase,nsmul_zero]

theorem weightedCoefficient_split (n : ℕ) :
    weightedCoefficient n=coeff n lowExtension+
      ∑ r ∈ Ico 3 (n+1), ∑ beta : Fin 2, coeff n (branchSeries r beta) := by
  have hzero : ∀ r, n < r → (∑ beta : Fin 2, coeff n (branchSeries r beta))=0 := by
    intro r hr
    exact sum_eq_zero (fun beta _ => coeff_branchSeries_eq_zero r n beta hr)
  have hlow : coeff n lowExtension=
      (∑ beta : Fin 2, coeff n (branchSeries 0 beta))+
      (∑ beta : Fin 2, coeff n (branchSeries 1 beta))+
      (∑ beta : Fin 2, coeff n (branchSeries 2 beta)) := by
    simp only [lowExtension,map_add,map_sum,sum_range_succ,sum_range_zero,zero_add]
  rw [weightedCoefficient,sum_range_eq_three_add_Ico n
    (fun r => ∑ beta : Fin 2, coeff n (branchSeries r beta)) hzero,hlow]

theorem gapSeries_one_eq : gapSeries 1=geometric 1 := by simp [gapSeries]

theorem gapSeries_two_eq : gapSeries 2=geometric 1*geometric 2 := by
  simp [gapSeries,Fin.prod_univ_two]

theorem smallCore_eq :
    smallCore=geometric 1+(PowerSeries.X : PowerSeries ℚ)^3*(geometric 1)^2+
      (PowerSeries.X : PowerSeries ℚ)^6*(geometric 1)^2*geometric 2 := by
  simp only [smallCore,cumulativeCore,coreTerm_zero,coreTerm_one,coreTerm_two,mul_one,
    gapSeries_one_eq,gapSeries_two_eq]
  ring

theorem lowExtension_eq :
    lowExtension=2*geometric 1+
      2*(PowerSeries.X : PowerSeries ℚ)*(1+PowerSeries.X)*(geometric 1)^2+
      4*(PowerSeries.X : PowerSeries ℚ)^4*(1+PowerSeries.X^2)*(geometric 1)^2*geometric 2 := by
  have h0 : (∑ beta : Fin 2, branchSeries 0 beta)=2*geometric 1 := by
    rw [sum_branchSeries]
    norm_num [gapSeries,nsmul_eq_mul]
  have h1 : (∑ beta : Fin 2, branchSeries 1 beta)=
      2*(PowerSeries.X : PowerSeries ℚ)*(1+PowerSeries.X)*(geometric 1)^2 := by
    rw [sum_branchSeries]
    norm_num [gapSeries,nsmul_eq_mul]
    ring
  have h2 : (∑ beta : Fin 2, branchSeries 2 beta)=
      4*(PowerSeries.X : PowerSeries ℚ)^4*(1+PowerSeries.X^2)*(geometric 1)^2*geometric 2 := by
    rw [sum_branchSeries]
    norm_num [gapSeries,Fin.prod_univ_two,nsmul_eq_mul]
    ring
  unfold lowExtension
  rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero,zero_add,h0,h1,h2]

/-- The artificial low-core terms have a small, explicit algebraic correction. -/
theorem eight_smallCore : (8 : ℕ) • smallCore=lowExtension+extensionCorrection := by
  have h1 : (1-(PowerSeries.X : PowerSeries ℚ))*geometric 1=1 := by
    simpa only [pow_one,mul_comm] using geometric_mul_one_sub 1 (by omega)
  have h2 : (1-(PowerSeries.X : PowerSeries ℚ)^2)*geometric 2=1 := by
    simpa only [mul_comm] using geometric_mul_one_sub 2 (by omega)
  rw [smallCore_eq,lowExtension_eq,extensionCorrection]
  simp only [nsmul_eq_mul]
  linear_combination
    (((-2*(PowerSeries.X : PowerSeries ℚ)-4*PowerSeries.X^2+4*PowerSeries.X^3)*geometric 1+
      (2-4*PowerSeries.X^2)))*h1-
      (4*(PowerSeries.X : PowerSeries ℚ)^4*(geometric 1)^2)*h2

theorem coeff_extensionCorrection (n : ℕ) :
    coeff n extensionCorrection=4+(if n=0 then (2 : ℚ) else 0)-
      (if n=2 then (4 : ℚ) else 0) := by
  have htwo : (2 : PowerSeries ℚ)=(2 : ℕ) • (1 : PowerSeries ℚ) := by
    norm_num [nsmul_eq_mul]
  rw [extensionCorrection,htwo]
  simp only [map_sub,map_add,map_nsmul,coeff_geometric,one_dvd,ite_true,
    PowerSeries.coeff_one,PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

theorem eight_coeff_count_extension (n : ℕ) :
    (8 : ℚ)*coeff n tupleCountSeries=weightedCoefficient n+coeff n extensionCorrection := by
  have h := congrArg (coeff n) eight_smallCore
  simp only [map_nsmul,map_add] at h
  have hs : (8 : ℚ)*coeff n smallCore=coeff n lowExtension+coeff n extensionCorrection := by
    simpa only [nsmul_eq_mul,Nat.cast_ofNat] using h
  rw [eight_coeff_count_split,hs,weightedCoefficient_split]
  ring

theorem eight_lineSizeCount_split (n : ℕ) :
    (8 : ℚ)*(lineSizeCount n : ℚ)=(8 : ℚ)*coeff n smallCore+
      ∑ r ∈ Ico 3 (n+1), ∑ beta : Fin 2, coeff n (branchSeries r beta) := by
  simpa only [coeff_tupleCountSeries,lineSizeCount_eq_tupleCount] using eight_coeff_count_split n

theorem eight_lineSizeCount_extension (n : ℕ) :
    (8 : ℚ)*(lineSizeCount n : ℚ)=weightedCoefficient n+4+
      (if n=0 then (2 : ℚ) else 0)-(if n=2 then (4 : ℚ) else 0) := by
  have h := eight_coeff_count_extension n
  rw [coeff_tupleCountSeries,coeff_extensionCorrection] at h
  rw [lineSizeCount_eq_tupleCount]
  linarith

theorem lineSizeCount_extension_of_ge_three (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℚ)=weightedCoefficient n/8+1/2 := by
  have h := eight_lineSizeCount_extension n
  rw [if_neg (by omega),if_neg (by omega)] at h
  linarith

end LineSize.Generating.Branches
end

noncomputable section
/-! The actual natural-number floor grid for the saddle integral.
The origin escapes to minus infinity, and every fixed real core coordinate
is eventually inside the grid and approximated by its left endpoint. -/
namespace LineSize.Geometric

open Real Set Filter
open scoped Topology

def saddleOrigin (t : ℝ) : ℝ := -Profile.u0 / sqrt t

def saddleIndex (t x : ℝ) : ℕ := ⌊(x - saddleOrigin t) / sqrt t⌋₊

theorem saddleOrigin_tendsto_atBot {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) :
    Tendsto (fun k => saddleOrigin (t k)) l atBot := by
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  refine tendsto_atBot.mpr ?_
  intro b
  have hden : 0 < |b| + 1 := by positivity
  have hδ : 0 < Profile.u0 / (|b| + 1) := div_pos Profile.u0_pos hden
  filter_upwards [htpos, hsqrt.eventually (eventually_lt_nhds hδ)] with k hk hsmall
  have hs : 0 < sqrt (t k) := Real.sqrt_pos.mpr hk
  have hprod : sqrt (t k) * (|b| + 1) < Profile.u0 :=
    (lt_div_iff₀ hden).mp hsmall
  have hdiv : |b| + 1 < Profile.u0 / sqrt (t k) :=
    (lt_div_iff₀ hs).mpr (by nlinarith [hprod])
  dsimp [saddleOrigin]
  rw [neg_div]
  linarith [neg_abs_le b]

theorem saddleOrigin_eventually_le {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (x : ℝ) :
    ∀ᶠ k in l, saddleOrigin (t k) ≤ x :=
  (tendsto_atBot.1 (saddleOrigin_tendsto_atBot ht htpos)) x

theorem saddleIndex_coreCoordinate_eq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    EulerKernel.coreCoordinate (saddleIndex t x) t =
      Lattice.leftEndpoint (sqrt t) (saddleOrigin t) x := by
  simpa only [saddleIndex, saddleOrigin, Lattice.leftEndpoint] using
    (EulerKernel.coreCoordinate_grid (saddleIndex t x) ht).symm

theorem saddleIndex_coreCoordinate_tendsto {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (x : ℝ) :
    Tendsto (fun k => EulerKernel.coreCoordinate (saddleIndex (t k) x) (t k))
      l (𝓝 x) := by
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  have hh : ∀ᶠ k in l, 0 < sqrt (t k) := htpos.mono (fun _ hk => Real.sqrt_pos.mpr hk)
  have hgrid := Lattice.leftEndpoint_tendsto hh hsqrt
    (saddleOrigin_tendsto_atBot ht htpos) x
  apply hgrid.congr'
  filter_upwards [htpos] with k hk
  exact (saddleIndex_coreCoordinate_eq hk x).symm

theorem saddleIndex_eventually_positive {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (x : ℝ) :
    ∀ᶠ k in l, 0 < saddleIndex (t k) x :=
  (EulerKernel.core_eventually_compact ht htpos
    (saddleIndex_coreCoordinate_tendsto ht htpos x)).mono (fun _ hk => hk.1)

theorem saddle_fourier_support_eventually {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 0)) (y : ℝ) :
    ∀ᶠ k in l, |t k * sqrt (t k) * y| ≤ Real.pi := by
  have hsqrt : Tendsto (fun k => sqrt (t k)) l (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp ht
  have hy : Tendsto (fun _ : α => y) l (𝓝 y) := tendsto_const_nhds
  have hzero : Tendsto (fun k => t k * sqrt (t k) * y) l (𝓝 0) := by
    simpa only [zero_mul] using (ht.mul hsqrt).mul hy
  have hi : Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
  filter_upwards [hzero.eventually hi] with k hk
  exact (abs_lt.mpr hk).le

theorem normalizedCoefficient_on_grid_tendsto {α : Type*} {l : Filter α}
    {t : α → ℝ} (β : ℝ) (ht : Tendsto t l (𝓝 0))
    (htpos : ∀ᶠ k in l, 0 < t k) (y x : ℝ) :
    Tendsto (fun k => normalizedCoefficient (saddleIndex (t k) x) β (t k) y)
      l (𝓝 (gaussianCoefficient β (y, x))) :=
  normalizedCoefficient_tendsto β ht htpos
    (saddleIndex_coreCoordinate_tendsto ht htpos x) y

theorem jointStep_tendsto {α : Type*} {l : Filter α} {t : α → ℝ}
    (β : ℝ) (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) (p : ℝ × ℝ) :
    Tendsto (fun k => Lattice.jointStep (sqrt (t k)) (saddleOrigin (t k)) (t k)
      (fun r => normalizedCoefficient r β (t k)) p)
      l (𝓝 (gaussianCoefficient β p)) := by
  have hcoeff := normalizedCoefficient_on_grid_tendsto β ht htpos p.1 p.2
  apply hcoeff.congr'
  filter_upwards [saddleOrigin_eventually_le ht htpos p.2,
    saddle_fourier_support_eventually ht p.1] with k hgrid hsupport
  simp only [Lattice.jointStep, hsupport, ite_true, Lattice.step,
    not_lt.mpr hgrid, ite_false, saddleIndex]

end LineSize.Geometric
end

noncomputable section
/-! The literal `2^r` core branches and their coefficient integrals.
Every fixed branch is a finite product of convergent geometric series.
The sum of the branch integrals has finite support for each coefficient. -/
namespace LineSize.Generating.Branches

open Finset PowerSeries Complex Real
open CoefficientIntegral
open scoped Interval

variable {K : Type*} [NormedField K]

def branchValue (r : ℕ) (beta : Fin 2) (z : K) : K :=
  (2 : K)^r*(z^(r^2+r*beta.val)*
    ((1-z)⁻¹*∏ j : Fin r, (1-z^(j.val+1))⁻¹))

theorem branchValue_eq (r : ℕ) (beta : Fin 2) (z : K) :
    branchValue r beta z=
      ((2 : K)^r*z^(r^2+r*beta.val)/(1-z))*
        ∏ j : Fin r, (1-z^(j.val+1))⁻¹ := by
  rw [branchValue,div_eq_mul_inv]
  ring

theorem branchValue_eq_range_product (r : ℕ) (beta : Fin 2) (z : K) :
    branchValue r beta z=
      ((2 : K)^r*z^(r^2+r*beta.val)/(1-z))*
        ∏ j ∈ range r, (1-z^(j+1))⁻¹ := by
  rw [branchValue_eq]
  congr 1
  exact Fin.prod_univ_eq_prod_range (fun j : ℕ => (1 - z ^ (j + 1))⁻¹) r

theorem hasSeriesValue_branchSeries [CharZero K] [CompleteSpace K]
    (r : ℕ) (beta : Fin 2) (z : K) (hz : ‖z‖ < 1) :
    HasSeriesValue (branchSeries r beta) z (branchValue r beta z) := by
  have h := ((hasSeriesValue_X_pow z (r^2+r*beta.val)).mul
    ((hasSeriesValue_geometric 1 (by omega) z hz).mul
      (hasSeriesValue_gapSeries r z hz))).nsmul (2^r)
  simpa only [branchSeries,branchValue,Nat.cast_pow,Nat.cast_ofNat,pow_one] using h

theorem powerSeriesValue_branchSeries (r : ℕ) (beta : Fin 2) (z : ℂ)
    (hz : ‖z‖ < 1) :
    powerSeriesValue (branchSeries r beta) z=branchValue r beta z :=
  powerSeriesValue_eq (hasSeriesValue_branchSeries r beta z hz)

def branchIntegral (q : ℝ) (n r : ℕ) (beta : Fin 2) : ℂ :=
  ∫ theta in -Real.pi..Real.pi,
    branchValue r beta (circlePoint q theta)*fourierKernel n theta

theorem branchIntegral_eq {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n r : ℕ) (beta : Fin 2) :
    branchIntegral q n r beta=
      (2*(Real.pi : ℂ))*(Rat.castHom ℂ (coeff n (branchSeries r beta))*(q : ℂ)^n) := by
  have hnorm : ‖(q : ℂ)‖ < 1 := by rwa [Complex.norm_of_nonneg hq]
  have h := powerSeries_integral hq
    (hasSeriesValue_branchSeries r beta (q : ℂ) hnorm) n
  have hfun :
      (fun theta : ℝ => powerSeriesValue (branchSeries r beta) (circlePoint q theta)*
        fourierKernel n theta)=
      (fun theta : ℝ => branchValue r beta (circlePoint q theta)*fourierKernel n theta) := by
    funext theta
    rw [powerSeriesValue_branchSeries r beta (circlePoint q theta)
      (by rwa [norm_circlePoint hq])]
  rw [hfun] at h
  exact h

theorem branchIntegral_eq_zero {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n r : ℕ) (beta : Fin 2) (hn : n < r) :
    branchIntegral q n r beta=0 := by
  rw [branchIntegral_eq hq hq1,coeff_branchSeries_eq_zero r n beta hn,
    map_zero,zero_mul,mul_zero]

theorem sum_branchIntegral {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑ r ∈ range (n+1), ∑ beta : Fin 2, branchIntegral q n r beta)=
      (2*(Real.pi : ℂ))*(Rat.castHom ℂ (weightedCoefficient n)*(q : ℂ)^n) := by
  simp only [branchIntegral_eq hq hq1,weightedCoefficient,map_sum,mul_sum,sum_mul]

theorem hasSum_branchIntegral {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    HasSum (fun r : ℕ => ∑ beta : Fin 2, branchIntegral q n r beta)
      ((2*(Real.pi : ℂ))*(Rat.castHom ℂ (weightedCoefficient n)*(q : ℂ)^n)) := by
  have hoff : ∀ r ∉ range (n+1), (∑ beta : Fin 2, branchIntegral q n r beta)=0 := by
    intro r hr
    have hnr : n < r := by
      have hr' : ¬r < n+1 := by simpa only [mem_range] using hr
      omega
    exact sum_eq_zero (fun beta _ => branchIntegral_eq_zero hq hq1 n r beta hnr)
  have h : HasSum (fun r : ℕ => ∑ beta : Fin 2, branchIntegral q n r beta)
      (∑ r ∈ range (n+1), ∑ beta : Fin 2, branchIntegral q n r beta) :=
    hasSum_sum_of_ne_finset_zero hoff
  rw [sum_branchIntegral hq hq1 n] at h
  exact h

theorem tsum_branchIntegral {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (n : ℕ) :
    (∑' r : ℕ, ∑ beta : Fin 2, branchIntegral q n r beta)=
      (2*(Real.pi : ℂ))*(Rat.castHom ℂ (weightedCoefficient n)*(q : ℂ)^n) :=
  (hasSum_branchIntegral hq hq1 n).tsum_eq

theorem lineSizeCount_extension_complex (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℂ)=Rat.castHom ℂ (weightedCoefficient n)/8+1/2 := by
  simpa using congrArg (Rat.castHom ℂ) (lineSizeCount_extension_of_ge_three n hn)

/-- This is the coefficient decomposition with the literal global factor `1/8`.
The final term is exactly the correction for the artificial cores `r = 0,1,2`. -/
theorem scaled_count_eq_branch_integrals {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℂ)*(q : ℂ)^n=
      (1/8 : ℂ)*(1/(2*(Real.pi : ℂ)))*
        (∑' r : ℕ, ∑ beta : Fin 2, branchIntegral q n r beta)+
      (1/2 : ℂ)*(q : ℂ)^n := by
  have hpi : 2*(Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  rw [lineSizeCount_extension_complex n hn,tsum_branchIntegral hq hq1 n]
  field_simp [hpi]

theorem count_eq_branch_integrals {q : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℂ)=
      (∑' r : ℕ, ∑ beta : Fin 2, branchIntegral q n r beta)/
        ((8 : ℂ)*(2*(Real.pi : ℂ))*(q : ℂ)^n)+1/2 := by
  have hpi : 2*(Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [lineSizeCount_extension_complex n hn,tsum_branchIntegral hq.le hq1 n]
  field_simp [hpi,hqC]

end LineSize.Generating.Branches
end

noncomputable section
/-! Gaussian domination and the pointwise limit give convergence
of the normalized coefficient integral. -/
namespace LineSize.Geometric

open Real Set Filter MeasureTheory
open scoped Topology

def supportedIntegral (β t : ℝ) : ℂ :=
  ∫ y : ℝ, if |t * sqrt t * y| ≤ Real.pi then
    (sqrt t : ℂ) * ∑' r : ℕ, normalizedCoefficient r β t y else 0

theorem supportedIntegral_tendsto {α : Type*} {l : Filter α} [l.IsCountablyGenerated]
    {t : α → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    (ht : Tendsto t l (𝓝 0)) (htpos : ∀ᶠ k in l, 0 < t k) :
    Tendsto (fun k => supportedIntegral β (t k)) l
      (𝓝 (((exp (-β * Profile.u0) / sqrt Real.pi *
        (2 * Real.pi / sqrt (6 * Profile.A))) : ℝ) : ℂ)) := by
  have hu0 := Profile.u0_pos
  let a : ℝ := Profile.u0 / 2
  let b : ℝ := (Profile.u0 - a) ^ 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hau : a < Profile.u0 := by dsimp [a]; linarith
  have hb : 0 < b := sq_pos_of_pos (sub_pos.mpr hau)
  obtain ⟨C, hC, hbound⟩ := normalizedCoefficient_gaussian_bound
  have ht1 : ∀ᶠ k in l, t k ≤ 1 :=
    (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ hk => hk.le)
  have hsmall : ∀ᶠ k in l, t k ≤ a / 64 :=
    (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 64))).mono
      (fun _ hk => hk.le)
  have hdata : ∀ᶠ k in l,
      0 < sqrt (t k) ∧ sqrt (t k) ≤ 1 ∧ 0 < t k ∧ t k ≤ a / 64 := by
    filter_upwards [htpos, ht1, hsmall] with k hk hk1 hks
    refine ⟨Real.sqrt_pos.mpr hk, ?_, hk, hks⟩
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hk1
  have hAm : ∀ᶠ k in l, ∀ r : ℕ, Measurable (normalizedCoefficient r β (t k)) := by
    filter_upwards [htpos] with k hk
    intro r
    exact (normalizedCoefficient_continuous r β hk).measurable
  have hA : ∀ᶠ k in l, ∀ r y, |t k * sqrt (t k) * y| ≤ Real.pi →
      ‖normalizedCoefficient r β (t k) y‖ ≤
        C * (1 + |saddleOrigin (t k) + sqrt (t k) * (r : ℝ)|) *
          exp (-(saddleOrigin (t k) + sqrt (t k) * (r : ℝ)) ^ 2) *
            Lattice.scaledMajorant r (t k) y := by
    filter_upwards [htpos, ht1] with k hk hk1
    intro r y _
    have h := hbound r β (t k) y hβ hk hk1
    rw [← EulerKernel.coreCoordinate_grid r hk] at h
    exact h
  have hgap : ∀ᶠ k in l, ∀ r : ℕ, (r : ℝ) * t k < a →
      b ≤ t k * (saddleOrigin (t k) + sqrt (t k) * (r : ℝ)) ^ 2 := by
    filter_upwards [htpos] with k hk
    intro r hr
    exact Lattice.normalized_small_core_gap hau hk hr
  have hlim : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
      Tendsto (fun k => Lattice.jointStep (sqrt (t k)) (saddleOrigin (t k)) (t k)
        (fun r => normalizedCoefficient r β (t k)) p) l (𝓝 (gaussianCoefficient β p)) :=
    ae_of_all _ (fun p => jointStep_tendsto β ht htpos p)
  have h := Lattice.scaled_sum_integral_tendsto hC.le ha hb hdata hAm hA hgap hlim
  rw [integral_gaussianCoefficient] at h
  exact h

end LineSize.Geometric
end

noncomputable section
/-! Exact factorization of the counting branches on a circle.
The coefficient index is arbitrary. No saddle relation is assumed here. -/
namespace LineSize.Generating.Branches

open Finset Complex Real
open CoefficientIntegral
open scoped Interval

theorem circlePoint_pow_phase (q theta : ℝ) (k : ℕ) :
    circlePoint q theta^k=((q^k : ℝ) : ℂ)*Geometric.phase ((k : ℝ)*theta) := by
  rw [circlePoint,mul_pow,Complex.ofReal_pow,Geometric.phase,
    ← Complex.exp_nat_mul (Complex.I*(theta : ℂ)) k]
  have harg : (k : ℂ)*(Complex.I*(theta : ℂ))=
      Complex.I*(((k : ℝ)*theta : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]

theorem inverse_circlePower {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (k : ℕ) (hk : 0 < k) (theta : ℝ) :
    (1-circlePoint q theta^k)⁻¹=
      (((1-q^k)⁻¹ : ℝ) : ℂ)*Geometric.scalarFactor (q^k) ((k : ℝ)*theta) := by
  have hpow : q^k < 1 := pow_lt_one₀ hq hq1 (by omega)
  have hne : ((1-q^k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hpow).ne'
  have hden : 1-circlePoint q theta^k=Geometric.denominator (q^k) ((k : ℝ)*theta) := by
    rw [circlePoint_pow_phase,Geometric.denominator]
  rw [hden,Geometric.scalarFactor,Complex.ofReal_inv,div_eq_mul_inv,
    ← mul_assoc,inv_mul_cancel₀ hne,one_mul]

theorem inverse_circlePoint {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (theta : ℝ) :
    (1-circlePoint q theta)⁻¹=
      (((1-q)⁻¹ : ℝ) : ℂ)*Geometric.scalarFactor q theta := by
  simpa only [pow_one,Nat.cast_one,one_mul] using
    inverse_circlePower hq hq1 1 (by omega) theta

theorem inverse_circleProduct {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (r : ℕ) (theta : ℝ) :
    (∏ j ∈ range r, (1-circlePoint q theta^(j+1))⁻¹)=
      ((∏ j ∈ range r, (1-q^(j+1))⁻¹ : ℝ) : ℂ)*
        ∏ j ∈ range r, Geometric.scalarFactor (q^(j+1)) (((j : ℝ)+1)*theta) := by
  calc
    _ = ∏ j ∈ range r, (((1-q^(j+1))⁻¹ : ℝ) : ℂ)*
        Geometric.scalarFactor (q^(j+1)) (((j : ℝ)+1)*theta) := by
      apply prod_congr rfl
      intro j _hj
      simpa only [Nat.cast_add,Nat.cast_one] using
        inverse_circlePower hq hq1 (j+1) (by omega) theta
    _ = _ := by rw [prod_mul_distrib,← Complex.ofReal_prod]

theorem frequency_branch (n r : ℕ) (beta : Fin 2) (theta : ℝ) :
    frequency (r^2+r*beta.val) n theta=
      Geometric.phase (((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ)-(n : ℝ))*theta) := by
  unfold frequency Geometric.phase
  congr 1
  push_cast
  ring

theorem branch_integrand_factor {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n r : ℕ) (beta : Fin 2) (theta : ℝ) :
    branchValue r beta (circlePoint q theta)*fourierKernel n theta=
      ((branchValue r beta q : ℝ) : ℂ)*
        (Geometric.phase (((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ)-(n : ℝ))*theta)*
          (∏ j ∈ range r, Geometric.scalarFactor (q^(j+1)) (((j : ℝ)+1)*theta))*
          Geometric.scalarFactor q theta) := by
  calc
    _ = (2 : ℂ)^r*(circlePoint q theta^(r^2+r*beta.val)*fourierKernel n theta)*
        ((1-circlePoint q theta)⁻¹*
          ∏ j ∈ range r, (1-circlePoint q theta^(j+1))⁻¹) := by
      rw [branchValue_eq_range_product,div_eq_mul_inv]
      ring
    _ = (2 : ℂ)^r*((q : ℂ)^(r^2+r*beta.val)*frequency (r^2+r*beta.val) n theta)*
        (((((1-q)⁻¹ : ℝ) : ℂ)*Geometric.scalarFactor q theta)*
          (((∏ j ∈ range r, (1-q^(j+1))⁻¹ : ℝ) : ℂ)*
            ∏ j ∈ range r, Geometric.scalarFactor (q^(j+1)) (((j : ℝ)+1)*theta))) := by
      rw [circlePoint_pow_mul_kernel,inverse_circlePoint hq hq1,
        inverse_circleProduct hq hq1]
    _ = _ := by
      rw [branchValue_eq_range_product,frequency_branch,div_eq_mul_inv]
      push_cast
      ring

theorem exp_neg_pow (t : ℝ) (k : ℕ) :
    Real.exp (-t)^k=Real.exp (-t*(k : ℝ)) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem exp_neg_pow_succ (t : ℝ) (j : ℕ) :
    Real.exp (-t)^(j+1)=Real.exp (-((j : ℝ)+1)*t) := by
  rw [exp_neg_pow]
  congr 1
  push_cast
  ring

theorem coreWeight_numerator (r : ℕ) (beta : Fin 2) (t : ℝ) :
    Real.exp ((r : ℝ)*Real.log 2-t*((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ)))=
      (2 : ℝ)^r*Real.exp (-t)^(r^2+r*beta.val) := by
  have harg : (r : ℝ)*Real.log 2-t*((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ))=
      (r : ℝ)*Real.log 2+((r^2+r*beta.val : ℕ) : ℝ)*(-t) := by
    push_cast
    ring
  rw [harg,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2),
    Real.exp_nat_mul]

theorem branchValue_exp_neg (r : ℕ) (beta : Fin 2) (t : ℝ) :
    branchValue r beta (Real.exp (-t))=
      EulerKernel.coreWeight r (beta.val : ℝ) t/(1-Real.exp (-t)) := by
  have hprod : (∏ j ∈ range r, (1-Real.exp (-t)^(j+1))⁻¹)=
      EulerKernel.finiteProduct r t := by
    simp only [EulerKernel.finiteProduct,exp_neg_pow_succ]
  rw [branchValue_eq_range_product,hprod,EulerKernel.coreWeight,coreWeight_numerator]
  ring

theorem characteristic_exp_neg (r : ℕ) (t theta : ℝ) :
    (∏ j ∈ range r, Geometric.scalarFactor (Real.exp (-t)^(j+1)) (((j : ℝ)+1)*theta))=
      Geometric.characteristic r t theta := by
  simp only [Geometric.characteristic,Geometric.parameter,exp_neg_pow,Nat.cast_add,
    Nat.cast_one]

def branchKernel (n r : ℕ) (beta : Fin 2) (t theta : ℝ) : ℂ :=
  Geometric.phase (((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ)-(n : ℝ))*theta)*
    Geometric.characteristic r t theta*Geometric.scalarFactor (Real.exp (-t)) theta

theorem branch_integrand_exp_neg {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) (theta : ℝ) :
    branchValue r beta (circlePoint (Real.exp (-t)) theta)*fourierKernel n theta=
      ((EulerKernel.coreWeight r (beta.val : ℝ) t/(1-Real.exp (-t)) : ℝ) : ℂ)*
        branchKernel n r beta t theta := by
  have hq1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h := branch_integrand_factor (Real.exp_pos (-t)).le hq1 n r beta theta
  rw [branchValue_exp_neg,characteristic_exp_neg] at h
  exact h

theorem branchIntegral_factor {t : ℝ} (ht : 0 < t) (n r : ℕ) (beta : Fin 2) :
    branchIntegral (Real.exp (-t)) n r beta=
      ((EulerKernel.coreWeight r (beta.val : ℝ) t/(1-Real.exp (-t)) : ℝ) : ℂ)*
        ∫ theta in -Real.pi..Real.pi, branchKernel n r beta t theta := by
  unfold branchIntegral
  simp_rw [branch_integrand_exp_neg ht]
  rw [intervalIntegral.integral_const_mul]

theorem count_eq_characteristic_integrals {t : ℝ} (ht : 0 < t)
    (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℂ)=
      (∑' r : ℕ, ∑ beta : Fin 2,
        ((EulerKernel.coreWeight r (beta.val : ℝ) t/(1-Real.exp (-t)) : ℝ) : ℂ)*
          ∫ theta in -Real.pi..Real.pi, branchKernel n r beta t theta)/
        ((8 : ℂ)*(2*(Real.pi : ℂ))*(Real.exp (-t) : ℂ)^n)+1/2 := by
  have hq1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  simpa only [branchIntegral_factor ht] using
    count_eq_branch_integrals (Real.exp_pos (-t)) hq1 n hn

end LineSize.Generating.Branches
end

noncomputable section
/-! Summation and integration for the literal normalized branches.
The majorant is derived from the actual normalized core weights and the
shifted-lattice Gaussian bound. The coefficient index remains arbitrary. -/
namespace LineSize.Generating.Branches

open Finset Complex Real MeasureTheory
open CoefficientIntegral
open scoped Interval

def branchCoefficient (n : ℕ) (beta : Fin 2) : ℚ :=
  ∑ r ∈ range (n+1), PowerSeries.coeff n (branchSeries r beta)

theorem weightedCoefficient_eq_sum_branchCoefficient (n : ℕ) :
    weightedCoefficient n=∑ beta : Fin 2, branchCoefficient n beta := by
  unfold weightedCoefficient branchCoefficient
  rw [sum_comm]

theorem hasSum_fixedBranchIntegral {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (n : ℕ) (beta : Fin 2) :
    HasSum (fun r : ℕ => branchIntegral q n r beta)
      ((2*(Real.pi : ℂ))*(Rat.castHom ℂ (branchCoefficient n beta)*(q : ℂ)^n)) := by
  have hoff : ∀ r ∉ range (n+1), branchIntegral q n r beta=0 := by
    intro r hr
    have hnr : n < r := by
      have hr' : ¬r < n+1 := by simpa only [mem_range] using hr
      omega
    exact branchIntegral_eq_zero hq hq1 n r beta hnr
  have h : HasSum (fun r : ℕ => branchIntegral q n r beta)
      (∑ r ∈ range (n+1), branchIntegral q n r beta) :=
    hasSum_sum_of_ne_finset_zero hoff
  have hs : (∑ r ∈ range (n+1), branchIntegral q n r beta)=
      (2*(Real.pi : ℂ))*(Rat.castHom ℂ (branchCoefficient n beta)*(q : ℂ)^n) := by
    simp only [branchIntegral_eq hq hq1,branchCoefficient,map_sum,mul_sum,sum_mul]
  rwa [hs] at h

theorem summable_normalizedWeight {beta t : ℝ} (hbeta : 0 ≤ beta)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    Summable (fun r : ℕ => EulerKernel.normalizedWeight r beta t) := by
  obtain ⟨C,hC,hbound⟩ := EulerKernel.normalizedWeight_gaussian_bound
  have hs := Lattice.summable_norm_of_gaussian_bound
    (h := Real.sqrt t) (c := -Profile.u0/Real.sqrt t)
    (Real.sqrt_pos.mpr ht) (Real.sqrt_le_one.mpr ht1) hC.le
    (fun r : ℕ => (EulerKernel.normalizedWeight r beta t : ℂ)) (by
      intro r
      rw [Complex.norm_of_nonneg (EulerKernel.normalizedWeight_pos r beta ht).le,
        EulerKernel.coreCoordinate_grid r ht]
      exact hbound r beta t hbeta ht ht1)
  exact hs.congr (fun r =>
    Complex.norm_of_nonneg (EulerKernel.normalizedWeight_pos r beta ht).le)

theorem branchKernel_norm_le_one {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) (theta : ℝ) :
    ‖branchKernel n r beta t theta‖ ≤ 1 := by
  have hq1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  rw [branchKernel,norm_mul,norm_mul,Geometric.phase_norm,one_mul]
  calc
    _ ≤ 1*1 := mul_le_mul (Geometric.characteristic_norm_le_one r ht theta)
      (Geometric.scalarFactor_norm_le_one (Real.exp_pos (-t)).le hq1 theta)
      (norm_nonneg _) zero_le_one
    _ = 1 := one_mul _

theorem continuous_branchKernel {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) : Continuous (branchKernel n r beta t) := by
  have hq1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  unfold branchKernel
  apply Continuous.mul
  · apply Continuous.mul
    · unfold Geometric.phase
      fun_prop
    · exact Geometric.characteristic_continuous r ht
  · exact Geometric.scalarFactor_continuous (Real.exp_pos (-t)).le hq1

def normalizedBranchTerm (n r : ℕ) (beta : Fin 2) (t theta : ℝ) : ℂ :=
  (EulerKernel.normalizedWeight r (beta.val : ℝ) t : ℂ)*branchKernel n r beta t theta

theorem continuous_normalizedBranchTerm {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) : Continuous (normalizedBranchTerm n r beta t) :=
  continuous_const.mul (continuous_branchKernel ht n r beta)

theorem normalizedBranchTerm_norm_le {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) (theta : ℝ) :
    ‖normalizedBranchTerm n r beta t theta‖ ≤ EulerKernel.normalizedWeight r (beta.val : ℝ) t := by
  rw [normalizedBranchTerm,norm_mul,
    Complex.norm_of_nonneg (EulerKernel.normalizedWeight_pos r (beta.val : ℝ) ht).le]
  exact mul_le_of_le_one_right (EulerKernel.normalizedWeight_pos r (beta.val : ℝ) ht).le
    (branchKernel_norm_le_one ht n r beta theta)

theorem summable_norm_normalizedBranchTerm {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (beta : Fin 2) (theta : ℝ) :
    Summable (fun r : ℕ => ‖normalizedBranchTerm n r beta t theta‖) := by
  exact (summable_normalizedWeight (by positivity : (0 : ℝ) ≤ beta.val) ht ht1).of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun r => normalizedBranchTerm_norm_le ht n r beta theta)

theorem hasSum_integral_normalizedBranchTerm {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (beta : Fin 2) :
    HasSum
      (fun r : ℕ => ∫ theta in -Real.pi..Real.pi, normalizedBranchTerm n r beta t theta)
      (∫ theta in -Real.pi..Real.pi, ∑' r : ℕ, normalizedBranchTerm n r beta t theta) := by
  have hsum := summable_normalizedWeight (by positivity : (0 : ℝ) ≤ beta.val) ht ht1
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun r (_theta : ℝ) => EulerKernel.normalizedWeight r (beta.val : ℝ) t)
  · intro r
    exact (continuous_normalizedBranchTerm ht n r beta).aestronglyMeasurable
  · intro r
    exact Filter.Eventually.of_forall (fun theta _ => normalizedBranchTerm_norm_le ht n r beta theta)
  · exact Filter.Eventually.of_forall (fun _ _ => hsum)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun theta _ =>
      (summable_norm_normalizedBranchTerm ht ht1 n beta theta).of_norm.hasSum)

theorem branchIntegral_normalized {t : ℝ} (ht : 0 < t)
    (n r : ℕ) (beta : Fin 2) :
    branchIntegral (Real.exp (-t)) n r beta=
      ((Real.sqrt t*Real.exp (Profile.A/t)/(1-Real.exp (-t)) : ℝ) : ℂ)*
        ∫ theta in -Real.pi..Real.pi, normalizedBranchTerm n r beta t theta := by
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have he : Real.exp (Profile.A/t) ≠ 0 := (Real.exp_pos _).ne'
  have hq : 1-Real.exp (-t) ≠ 0 := by
    apply (sub_pos.mpr _).ne'
    rw [Real.exp_lt_one_iff]
    linarith
  have hw : EulerKernel.coreWeight r (beta.val : ℝ) t/(1-Real.exp (-t))=
      (Real.sqrt t*Real.exp (Profile.A/t)/(1-Real.exp (-t)))*
        EulerKernel.normalizedWeight r (beta.val : ℝ) t := by
    unfold EulerKernel.normalizedWeight
    field_simp [hs,he,hq]
  rw [branchIntegral_factor ht,hw,Complex.ofReal_mul]
  unfold normalizedBranchTerm
  rw [intervalIntegral.integral_const_mul,mul_assoc]

theorem normalized_branchCoefficient_interval {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (beta : Fin 2) :
    Rat.castHom ℂ (branchCoefficient n beta)/
        ((Real.sqrt t : ℂ)*(Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ))=
      (1/(2*(Real.pi : ℂ)*(1-(Real.exp (-t) : ℂ))))*
        ∫ theta in -Real.pi..Real.pi, ∑' r : ℕ, normalizedBranchTerm n r beta t theta := by
  have hq1 : Real.exp (-t) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have he : (Real.exp (Profile.A/t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (Profile.A/t)).ne'
  have het : (Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.exp_pos ((n : ℝ)*t+Profile.A/t)).ne'
  have hq : (Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos (-t)).ne'
  have hd : 1-(Real.exp (-t) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hq1).ne'
  have hpi : 2*(Real.pi : ℂ) ≠ 0 := by
    apply mul_ne_zero (by norm_num)
    exact_mod_cast Real.pi_ne_zero
  have hexpR : Real.exp ((n : ℝ)*t+Profile.A/t)*Real.exp (-t)^n=Real.exp (Profile.A/t) := by
    rw [exp_neg_pow,← Real.exp_add]
    congr 1
    ring
  have hexp : (Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ)*(Real.exp (-t) : ℂ)^n=
      (Real.exp (Profile.A/t) : ℂ) := by exact_mod_cast hexpR
  have hi := (hasSum_integral_normalizedBranchTerm ht ht1 n beta).mul_left
    ((Real.sqrt t*Real.exp (Profile.A/t)/(1-Real.exp (-t)) : ℝ) : ℂ)
  have hb := hi.congr_fun (fun r => branchIntegral_normalized ht n r beta)
  have hv := (hasSum_fixedBranchIntegral (Real.exp_pos (-t)).le hq1 n beta).unique hb
  have hv' : Rat.castHom ℂ (branchCoefficient n beta)*(Real.exp (-t) : ℂ)^n=
      (((Real.sqrt t*Real.exp (Profile.A/t)/(1-Real.exp (-t)) : ℝ) : ℂ)*
        (∫ theta in -Real.pi..Real.pi, ∑' r : ℕ, normalizedBranchTerm n r beta t theta))/
          (2*(Real.pi : ℂ)) := by
    apply (eq_div_iff hpi).mpr
    rw [mul_comm]
    exact hv
  calc
    _ = (Rat.castHom ℂ (branchCoefficient n beta)*(Real.exp (-t) : ℂ)^n)/
        ((Real.sqrt t : ℂ)*(Real.exp (Profile.A/t) : ℂ)) := by
      rw [← hexp]
      field_simp [hs,het,hq]
    _ = _ := by
      rw [hv']
      push_cast
      field_simp [hs,he,hpi,hd]

end LineSize.Generating.Branches
end

noncomputable section
/-! Exact Fourier rescaling of the actual line-size count.
The branch coefficient is normalized by `sqrt(t) exp(n*t + A/t)`.
The change of variables uses the literal support condition
`|t * sqrt(t) * y| ≤ π`. -/
namespace LineSize.Generating.Branches

open Finset Complex Real MeasureTheory
open CoefficientIntegral
open scoped Interval

theorem integral_supported_rescale (f : ℝ → ℂ) {d : ℝ} (hd : 0 < d) :
    (∫ theta in -Real.pi..Real.pi, f theta)=
      (d : ℂ)*∫ y : ℝ, if |d*y| ≤ Real.pi then f (d*y) else 0 := by
  have hmem (y : ℝ) : |d*y| ≤ Real.pi ↔ y ∈ Set.Icc (-Real.pi/d) (Real.pi/d) := by
    rw [abs_le,Set.mem_Icc,div_le_iff₀ hd,le_div_iff₀ hd]
    simp only [mul_comm]
  have hfun : (fun y : ℝ => if |d*y| ≤ Real.pi then f (d*y) else 0)=
      (Set.Icc (-Real.pi/d) (Real.pi/d)).indicator (fun y : ℝ => f (d*y)) := by
    funext y
    simp only [Set.indicator_apply]
    simp only [← hmem y]
  have hab : -Real.pi/d ≤ Real.pi/d :=
    (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hd.le).trans
      (div_nonneg Real.pi_pos.le hd.le)
  have hint : (∫ y : ℝ, if |d*y| ≤ Real.pi then f (d*y) else 0)=
      ∫ y in -Real.pi/d..Real.pi/d, f (d*y) := by
    rw [hfun,MeasureTheory.integral_indicator measurableSet_Icc,
      MeasureTheory.integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  rw [hint]
  have hchange := intervalIntegral.smul_integral_comp_mul_left
    (a := -Real.pi/d) (b := Real.pi/d) f d
  have ha : d*(-Real.pi/d)=-Real.pi := by field_simp [hd.ne']
  have hb : d*(Real.pi/d)=Real.pi := by field_simp [hd.ne']
  rw [ha,hb,Complex.real_smul] at hchange
  exact hchange.symm

def normalizedBranchSumIntegral (n : ℕ) (beta : Fin 2) (t : ℝ) : ℂ :=
  ∫ y : ℝ, if |t*Real.sqrt t*y| ≤ Real.pi then
    (Real.sqrt t : ℂ)*∑' r : ℕ, normalizedBranchTerm n r beta t (t*Real.sqrt t*y)
    else 0

theorem normalizedBranchSumIntegral_eq (n : ℕ) (beta : Fin 2) (t : ℝ) :
    normalizedBranchSumIntegral n beta t=(Real.sqrt t : ℂ)*
      ∫ y : ℝ, if |t*Real.sqrt t*y| ≤ Real.pi then
        ∑' r : ℕ, normalizedBranchTerm n r beta t (t*Real.sqrt t*y) else 0 := by
  have hfun :
      (fun y : ℝ => if |t*Real.sqrt t*y| ≤ Real.pi then
        (Real.sqrt t : ℂ)*∑' r : ℕ, normalizedBranchTerm n r beta t (t*Real.sqrt t*y) else 0)=
      (fun y : ℝ => (Real.sqrt t : ℂ)*(if |t*Real.sqrt t*y| ≤ Real.pi then
        ∑' r : ℕ, normalizedBranchTerm n r beta t (t*Real.sqrt t*y) else 0)) := by
    funext y
    split_ifs <;> simp
  unfold normalizedBranchSumIntegral
  rw [hfun,MeasureTheory.integral_const_mul]

theorem normalized_branchCoefficient_rescale {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (beta : Fin 2) :
    Rat.castHom ℂ (branchCoefficient n beta)/
        ((Real.sqrt t : ℂ)*(Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ))=
      ((t : ℂ)/(2*(Real.pi : ℂ)*(1-(Real.exp (-t) : ℂ))))*
        normalizedBranchSumIntegral n beta t := by
  have hscale := integral_supported_rescale
    (fun theta : ℝ => ∑' r : ℕ, normalizedBranchTerm n r beta t theta)
    (mul_pos ht (Real.sqrt_pos.mpr ht))
  rw [normalized_branchCoefficient_interval ht ht1 n beta,hscale,
    normalizedBranchSumIntegral_eq]
  push_cast
  ring

/-- Both beta branches and the exact small-core correction are retained. -/
theorem normalized_count_eq_branch_integrals {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (n : ℕ) (hn : 3 ≤ n) :
    (lineSizeCount n : ℂ)/
        ((Real.sqrt t : ℂ)*(Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ))=
      (1/8 : ℂ)*((t : ℂ)/(2*(Real.pi : ℂ)*(1-(Real.exp (-t) : ℂ))))*
        (∑ beta : Fin 2, normalizedBranchSumIntegral n beta t)+
      (1/2 : ℂ)/((Real.sqrt t : ℂ)*(Real.exp ((n : ℝ)*t+Profile.A/t) : ℂ)) := by
  have hcount : (lineSizeCount n : ℂ)=
      (1/8 : ℂ)*(∑ beta : Fin 2, Rat.castHom ℂ (branchCoefficient n beta))+1/2 := by
    rw [lineSizeCount_extension_complex n hn,weightedCoefficient_eq_sum_branchCoefficient,map_sum]
    ring
  rw [hcount,add_div,mul_div_assoc,Finset.sum_div]
  simp_rw [normalized_branchCoefficient_rescale ht ht1 n]
  rw [← mul_sum]
  ring

theorem branchKernel_of_index_relation {t : ℝ} (n r : ℕ) (beta : Fin 2)
    (hn : (n : ℝ)=Profile.A/t^2) (theta : ℝ) :
    branchKernel n r beta t theta=
      Geometric.phase (((r : ℝ)^2+(beta.val : ℝ)*(r : ℝ)-Profile.A/t^2)*theta)*
        Geometric.characteristic r t theta*Geometric.scalarFactor (Real.exp (-t)) theta := by
  unfold branchKernel
  rw [hn]

end LineSize.Generating.Branches
end

noncomputable section
/-! At the scale t = √(A/n), the limit of the normalized coefficient integral
gives the limit of the normalized geometric count. -/
namespace LineSize.CoefficientAsymptotic

open Real Complex Finset Filter MeasureTheory
open Generating.Branches
open scoped Topology

def normalizedCount (n : ℕ) : ℝ := (lineSizeCount n : ℝ)/normalizer n

theorem branchSumIntegral_eq_supported (n : ℕ) (beta : Fin 2) {t : ℝ}
    (hn : (n : ℝ)=Profile.A/t^2) :
    normalizedBranchSumIntegral n beta t=Geometric.supportedIntegral (beta.val : ℝ) t := by
  unfold normalizedBranchSumIntegral Geometric.supportedIntegral
  apply MeasureTheory.integral_congr_ae
  exact ae_of_all _ (fun y => by
    by_cases hy : |t*Real.sqrt t*y| ≤ Real.pi
    · simp only [hy,ite_true]
      apply congrArg (fun z : ℂ => (Real.sqrt t : ℂ)*z)
      apply tsum_congr
      intro r
      simp only [normalizedBranchTerm,Geometric.normalizedCoefficient,
        Geometric.centeredCharacteristic,branchKernel]
      rw [hn]
    · simp only [hy,ite_false])

theorem normalized_count_identity (n : ℕ) (hn : 3 ≤ n) (ht1 : scale n ≤ 1) :
    (normalizedCount n : ℂ)=
      (1/8 : ℂ)*((scale n : ℂ)/(2*(Real.pi : ℂ)*(1-(Real.exp (-scale n) : ℂ))))*
        (∑ beta : Fin 2, Geometric.supportedIntegral (beta.val : ℝ) (scale n))+
      (((1/2 : ℝ)/normalizer n) : ℂ) := by
  have hnpos : 0 < n := by omega
  have h := normalized_count_eq_branch_integrals (scale_pos hnpos) ht1 n hn
  have hsum : (∑ beta : Fin 2, normalizedBranchSumIntegral n beta (scale n))=
      ∑ beta : Fin 2, Geometric.supportedIntegral (beta.val : ℝ) (scale n) := by
    apply sum_congr rfl
    intro beta _hbeta
    exact branchSumIntegral_eq_supported n beta (index_eq hnpos)
  rw [hsum] at h
  simpa [normalizedCount,normalizer] using h

theorem gaussian_constant_sum :
    (Real.exp (-(0 : ℝ)*Profile.u0)/Real.sqrt Real.pi*
      (2*Real.pi/Real.sqrt (6*Profile.A)))+
    (Real.exp (-(1 : ℝ)*Profile.u0)/Real.sqrt Real.pi*
      (2*Real.pi/Real.sqrt (6*Profile.A)))=
    ((3/2 : ℝ)/Real.sqrt Real.pi)*(2*Real.pi/Real.sqrt (6*Profile.A)) := by
  have he : Real.exp (-Profile.u0)=(1/2 : ℝ) := by
    rw [Real.exp_neg,Profile.exp_u0]
    norm_num
  simp only [neg_zero,zero_mul,Real.exp_zero,neg_one_mul,he]
  ring

theorem supported_sum_tendsto :
    Tendsto (fun n : ℕ => ∑ beta : Fin 2, Geometric.supportedIntegral (beta.val : ℝ) (scale n))
      atTop (𝓝 (((((3/2 : ℝ)/Real.sqrt Real.pi)*(2*Real.pi/Real.sqrt (6*Profile.A))) : ℝ) : ℂ)) := by
  have h0 := Geometric.supportedIntegral_tendsto (β := 0)
    (by norm_num : (0 : ℝ) ≤ 0) scale_tendsto_zero scale_eventually_pos
  have h1 := Geometric.supportedIntegral_tendsto (β := 1)
    (by norm_num : (0 : ℝ) ≤ 1) scale_tendsto_zero scale_eventually_pos
  have hs := h0.add h1
  rw [← Complex.ofReal_add,gaussian_constant_sum] at hs
  simpa only [Fin.sum_univ_two,Fin.val_zero,Fin.val_one,Nat.cast_zero,Nat.cast_one] using hs

theorem coefficient_prefactor_tendsto :
    Tendsto (fun n : ℕ => (scale n : ℂ)/(2*(Real.pi : ℂ)*(1-(Real.exp (-scale n) : ℂ))))
      atTop (𝓝 (1/(2*(Real.pi : ℂ)))) := by
  have hc : Tendsto (fun n : ℕ => ((scale n/(1-Real.exp (-scale n)) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
    simpa only [Complex.ofReal_one,Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 1).comp scale_prefactor_tendsto_one
  have hd := hc.div_const (2*(Real.pi : ℂ))
  apply hd.congr'
  exact Filter.Eventually.of_forall (fun n => by
    push_cast
    rw [div_div]
    congr 1
    ring)

theorem half_normalizer_complex_tendsto :
    Tendsto (fun n : ℕ => (((1/2 : ℝ)/normalizer n) : ℂ)) atTop (𝓝 0) := by
  simpa only [Complex.ofReal_zero,Complex.ofReal_div,Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 0).comp half_normalizer_tendsto_zero

theorem normalizedCount_complex_tendsto :
    Tendsto (fun n : ℕ => (normalizedCount n : ℂ)) atTop (𝓝 (normalizedConstant : ℂ)) := by
  have hm := ((tendsto_const_nhds (x := (1/8 : ℂ))).mul coefficient_prefactor_tendsto).mul
    supported_sum_tendsto
  have h := hm.add half_normalizer_complex_tendsto
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsa : (Real.sqrt (6*Profile.A) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr
      (mul_pos (by norm_num : (0 : ℝ) < 6) Profile.A_pos)).ne'
  have hvalue :
      (1/8 : ℂ)*(1/(2*(Real.pi : ℂ)))*
        (((((3/2 : ℝ)/Real.sqrt Real.pi)*(2*Real.pi/Real.sqrt (6*Profile.A))) : ℝ) : ℂ)+0=
      (normalizedConstant : ℂ) := by
    unfold normalizedConstant
    push_cast
    field_simp [hpi,hsp,hsa]
    ring
  rw [hvalue] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ),scale_eventually_le_one] with n hn ht1
  exact (normalized_count_identity n hn ht1).symm

theorem normalizedCount_tendsto :
    Tendsto normalizedCount atTop (𝓝 normalizedConstant) := by
  have h := (Complex.continuous_re.tendsto (normalizedConstant : ℂ)).comp
    normalizedCount_complex_tendsto
  simpa only [Complex.ofReal_re,Function.comp_def] using h

end LineSize.CoefficientAsymptotic
end

noncomputable section
/-! The sharp asymptotic for the number of line-size records of finite
configurations in the real plane. -/
namespace LineSize.CoefficientAsymptotic

open Real Filter Asymptotics
open scoped Topology

theorem count_div_rate_eq {n : ℕ} (hn : 0 < n) :
    (lineSizeCount n : ℝ)/rate n=normalizedCount n*fourthRoot Profile.A := by
  have hnorm : normalizer n ≠ 0 := (normalizer_pos hn).ne'
  have hr : rate n ≠ 0 := (rate_pos hn).ne'
  calc
    _ = ((lineSizeCount n : ℝ)/normalizer n)*(normalizer n/rate n) := by
      field_simp [hnorm,hr]
    _ = _ := by rw [normalizer_div_rate hn]; rfl

theorem count_div_rate_tendsto :
    Tendsto (fun n : ℕ => (lineSizeCount n : ℝ)/rate n) atTop (𝓝 sharpConstant) := by
  have h := normalizedCount_tendsto.mul_const (fourthRoot Profile.A)
  rw [normalizedConstant_mul_fourthRoot] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (count_div_rate_eq hn).symm

theorem ratio_tendsto_one :
    Tendsto (fun n : ℕ => (lineSizeCount n : ℝ)/sharpModel n) atTop (𝓝 1) := by
  have h := count_div_rate_tendsto.div_const sharpConstant
  rw [div_self sharpConstant_pos.ne'] at h
  apply h.congr'
  exact Filter.Eventually.of_forall (fun n => by
    change ((lineSizeCount n : ℝ)/rate n)/sharpConstant =
      (lineSizeCount n : ℝ)/(sharpConstant*rate n)
    rw [div_div,mul_comm (rate n) sharpConstant])

theorem lineSizeCount_asymptotic :
    (fun n : ℕ => (lineSizeCount n : ℝ)) ~[atTop] sharpModel := by
  exact Asymptotics.isEquivalent_of_tendsto_one ratio_tendsto_one

/-- The coefficient is the actual configuration-record count, with the
constant from the stated sharp asymptotic. Here `A = π²/12 + (log 2)²/2`. -/
theorem lineSizeCount_sharp_ratio :
    Tendsto (fun n : ℕ => (lineSizeCount n : ℝ)/
      ((3/(16*Real.sqrt (6*Real.pi)*Profile.A^(1/4 : ℝ)))*
        (n : ℝ)^(-(1/4 : ℝ))*Real.exp (2*Real.sqrt (Profile.A*(n : ℝ)))))
      atTop (𝓝 1) := by
  simpa only [sharpModel_eq_rpow] using ratio_tendsto_one

theorem lineSizeCount_sharp_asymptotic :
    (fun n : ℕ => (lineSizeCount n : ℝ)) ~[atTop]
      (fun n : ℕ => (3/(16*Real.sqrt (6*Real.pi)*Profile.A^(1/4 : ℝ)))*
        (n : ℝ)^(-(1/4 : ℝ))*Real.exp (2*Real.sqrt (Profile.A*(n : ℝ)))) := by
  exact Asymptotics.isEquivalent_of_tendsto_one lineSizeCount_sharp_ratio

end LineSize.CoefficientAsymptotic
end

namespace LineSize

private theorem coe_lineSizeRecord (P : Finset Point) :
    (lineSizeRecord P : Set ℕ) = OMA.S_oeis_a401948.lineSizes P := by
  classical
  ext k
  change k ∈ lineSizeRecord P ↔ _
  rw [mem_lineSizeRecord]
  change (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ (linePoints P p q).card = k) ↔
    (∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧
      k = (P.filter fun r => (q.1 - p.1) * (r.2 - p.2) =
        (q.2 - p.2) * (r.1 - p.1)).card)
  have h (p q : Point) (hpq : p ≠ q) :
      linePoints P p q = P.filter (fun r => (q.1 - p.1) * (r.2 - p.2) =
        (q.2 - p.2) * (r.1 - p.1)) := by
    ext r
    rw [mem_linePoints, Finset.mem_filter]
    apply and_congr_right'
    rw [← coordinate_collinear_iff_mem_line p q r hpq]
    exact sub_eq_zero
  constructor
  · rintro ⟨p, hp, q, hq, hpq, hk⟩
    exact ⟨p, hp, q, hq, hpq, (h p q hpq ▸ hk).symm⟩
  · rintro ⟨p, hp, q, hq, hpq, hk⟩
    exact ⟨p, hp, q, hq, hpq, (h p q hpq).symm ▸ hk.symm⟩

private theorem statement_count_eq (n : ℕ) :
    OMA.S_oeis_a401948.a n = lineSizeCount n := by
  have h : ((↑) : Finset ℕ → Set ℕ) '' (attainableRecords n : Set (Finset ℕ)) =
      {S : Set ℕ | ∃ P : Finset Point, P.card = n ∧
        OMA.S_oeis_a401948.lineSizes P = S} := by
    ext S
    constructor
    · rintro ⟨R, hR, rfl⟩
      obtain ⟨P, hP, rfl⟩ := (mem_attainableRecords n R).mp hR
      exact ⟨P, hP, (coe_lineSizeRecord P).symm⟩
    · rintro ⟨P, hP, rfl⟩
      exact ⟨lineSizeRecord P, (mem_attainableRecords n _).mpr ⟨P, hP, rfl⟩,
        coe_lineSizeRecord P⟩
  unfold OMA.S_oeis_a401948.a lineSizeCount
  rw [← h, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

end LineSize

theorem OMA.solution : type_of% @OMA.S_oeis_a401948.main := by
  let A := LineSize.Profile.A
  let c : ℝ := 3 / (16 * Real.sqrt (6 * Real.pi) * A ^ ((1 : ℝ) / 4))
  have hA : 0 < A := LineSize.Profile.A_pos
  refine ⟨c, by positivity, ?_⟩
  simp only [LineSize.statement_count_eq]
  apply LineSize.CoefficientAsymptotic.lineSizeCount_sharp_asymptotic.congr_right
  apply Filter.Eventually.of_forall
  intro n
  change c * (n : ℝ) ^ (-(1 / 4 : ℝ)) * Real.exp (2 * Real.sqrt (A * n)) =
    c * Real.exp (Real.sqrt (Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2)) ^ Real.sqrt n /
      (n : ℝ) ^ ((1 : ℝ) / 4)
  have hA4 : Real.pi ^ 2 / 3 + 2 * Real.log 2 ^ 2 = 4 * A := by
    dsimp [A, LineSize.Profile.A]
    ring
  rw [hA4, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4), Real.sqrt_mul hA.le,
    show Real.sqrt (4 : ℝ) = 2 by norm_num,
    ← mul_assoc, Real.exp_mul, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  ring
