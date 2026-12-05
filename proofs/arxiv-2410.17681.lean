import OMAStatements.S_arxiv_2410_17681
import Mathlib
-- arxiv-2410.17681: shorter proof (unused auxiliary lemmas removed)
-- Credit: @yongukpark

/-!
# An exact two-mode counterexample to the Bessel–Fejér kernel conjecture

At `α = 1/2`, `M = 2` and `x = 999/1000` the kernel
`K = (2/3) j₁^(1/2) J₀(j₁ x) + (1/3) j₂^(1/2) J₀(j₂ x)` is negative; the proof encloses the first
two zeros of `J₀` with alternating-series bounds and evaluates both terms with certified signs.

Source of the Lean proof: the-omega-institute/trureturing, module
D5/S3/Analytic/BesselRedheffer/AcostaBabbKernelRefutation.lean and the 6 repository modules it
imports, at commit 2f6852af52bff80c0ef75470fe248a9cc2b8e2b6.
Copyright the trureturing contributors. Used and adapted under the Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0). Changes: modules flattened into one file, module
headers, imports, comments and option lines removed, open private lines replaced by plain opens,
and a final bridge to the statement's definitions added.
-/

section

namespace D5.S3.Analytic.KummerRatio.Defs

noncomputable def kummerCoeff (s c : ℝ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval s / ((ascPochhammer ℝ n).eval c * (n.factorial : ℝ))

noncomputable def kummer (s c x : ℝ) : ℝ := ∑' n : ℕ, kummerCoeff s c n * x ^ n

noncomputable def ratio (a b c δ x : ℝ) : ℝ :=
  kummer (b + δ) c x * kummer a c x / (kummer (a + δ) c x * kummer b c x)

def claim : Prop :=
  ∀ a b c δ : ℝ, 0 < c → 0 < δ →
    ((0 < a → a < b →
        StrictAntiOn (ratio a b c δ) (Set.Ioi 0) ∧
        ratio a b c δ '' Set.Ioi 0 =
          Set.Ioo (Real.Gamma (a + δ) * Real.Gamma b / (Real.Gamma (b + δ) * Real.Gamma a)) 1) ∧
     (a < b → b < c - δ →
        StrictMonoOn (ratio a b c δ) (Set.Iio 0) ∧
        ratio a b c δ '' Set.Iio 0 =
          Set.Ioo (Real.Gamma (c - a - δ) * Real.Gamma (c - b) / (Real.Gamma (c - b - δ) * Real.Gamma (c - a))) 1))

end D5.S3.Analytic.KummerRatio.Defs

end

section

open Set MeasureTheory
open scoped Real
open D5.S3.Analytic.KummerRatio.Defs

namespace D5.S3.Analytic.KummerRatio.BetaIntegral

theorem integral_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (∫ t in (0:ℝ)..1, t^(p-1) * (1-t)^(q-1)) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p+q) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hconv : (∫ t in (0:ℝ)..1, ((t^(p-1) * (1-t)^(q-1) : ℝ) : ℂ)) =
      Complex.betaIntegral p q := by
    unfold Complex.betaIntegral
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht.1),
      Complex.ofReal_cpow (sub_nonneg.mpr ht.2.le)]
    push_cast
    rfl
  rw [hconv, Complex.betaIntegral_eq_Gamma_mul_div _ _ hp hq]
  push_cast
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
      Complex.Gamma_ofReal]

theorem intervalIntegrable_beta {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun t : ℝ => t^(p-1) * (1-t)^(q-1)) volume 0 1 := by
  have hi := Complex.betaIntegral_convergent (u := p) (v := q) hp hq
  have hr : IntervalIntegrable (fun t : ℝ =>
      ((t:ℂ)^((p:ℂ)-1) * (1-(t:ℂ))^((q:ℂ)-1)).re) volume 0 1 :=
    ⟨hi.1.re, hi.2.re⟩
  apply hr.congr
  intro t ht
  dsimp only
  rw [Set.uIoc_of_le zero_le_one] at ht
  have ht0 := ht.1.le
  have ht1 := sub_nonneg.mpr ht.2
  have he : (t:ℂ)^((p:ℂ)-1) * (1-(t:ℂ))^((q:ℂ)-1) =
      ((t^(p-1) * (1-t)^(q-1) : ℝ) : ℂ) := by
    push_cast
    rw [Complex.ofReal_cpow ht0, Complex.ofReal_cpow ht1]
    push_cast
    rfl
  rw [he]
  rfl

lemma gamma_pochhammer {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s+n) = (ascPochhammer ℝ n).eval s * Real.Gamma s := by
  have hg : Real.Gamma (s+n) / Real.Gamma s = (ascPochhammer ℝ n).eval s := by
    apply Complex.ofReal_injective
    push_cast
    rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.Gamma_add_nat_div_Gamma_eq]
    · rw [ascPochhammer_eval₂ Complex.ofRealHom]
      exact Polynomial.eval₂_at_apply _ _
    · intro k hk
      have h := congrArg Complex.re hk
      simp at h
      linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (div_eq_iff (Real.Gamma_pos_of_pos hs).ne').mp hg

private lemma integral_beta_monomial {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (x : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..1, ((x*t)^n / (n.factorial:ℝ)) *
        (t^(s-1) * (1-t)^(d-1))) =
      (x^n / (n.factorial:ℝ)) *
        (Real.Gamma (s+n) * Real.Gamma d / Real.Gamma (s+n+d)) := by
  rw [← integral_beta (by positivity : 0 < s+(n:ℝ)) hd,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only
  rw [show s+(n:ℝ)-1 = (n:ℝ)+(s-1) by ring,
    Real.rpow_add ht.1, Real.rpow_natCast, mul_pow]
  ring

end D5.S3.Analytic.KummerRatio.BetaIntegral

end

section

namespace D5.S3.Analytic.BesselRedheffer.Defs

noncomputable def nbessel (ν x : ℝ) : ℝ :=
  ∑' k : ℕ, (-(x ^ 2) / 4) ^ k / ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (ν + 1))

noncomputable def firstZero (ν : ℝ) : ℝ := sInf {x : ℝ | 0 < x ∧ nbessel ν x = 0}

def claim : Prop :=
  ∀ ν : ℝ, -1 < ν → ∀ x : ℝ, |x| < firstZero ν →
    (firstZero ν ^ 2 / (firstZero ν ^ 2 - x ^ 2)) ^ (firstZero ν ^ 2 / (4 * (ν + 1) * (ν + 2)))
      ≤ nbessel (ν + 1) x / nbessel ν x

end D5.S3.Analytic.BesselRedheffer.Defs

end

section

open Filter Topology
open D5.S3.Analytic.KummerRatio.Defs

namespace D5.S3.Analytic.KummerRatio.Series

private lemma coeff_zero (s c : ℝ) : kummerCoeff s c 0 = 1 := by
  simp [kummerCoeff]

lemma coeff_succ (s : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    kummerCoeff s c (n + 1) =
      ((s + n) / (c + n) / (n + 1)) * kummerCoeff s c n := by
  have hpc := (ascPochhammer_pos n c hc).ne'
  have hcn : c + (n : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [kummerCoeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

private lemma summable_norm_kummer (s c x : ℝ) (hc : 0 < c) :
    Summable (fun n => ‖kummerCoeff s c n * x ^ n‖) := by
  have hq : Tendsto (fun n : ℕ => ((s + n) / (c + n) / (n + 1)) * x)
      atTop (𝓝 0) := by
    have hr := tendsto_add_mul_div_add_mul_atTop_nhds s c (1 : ℝ) (d := 1) one_ne_zero
    simp only [one_mul, div_one] at hr
    simpa [div_eq_mul_inv] using
      (hr.mul tendsto_one_div_add_atTop_nhds_zero_nat).mul_const x
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  have hqn : Tendsto (fun n : ℕ => ‖((s + n) / (c + n) / (n + 1)) * x‖) atTop (𝓝 0) := by
    simpa using hq.norm
  filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  simp only [norm_norm]
  rw [coeff_succ s hc, pow_succ]
  have he : ((s + (n : ℝ)) / (c + n) / (n + 1) * kummerCoeff s c n) *
      (x ^ n * x) = (((s + n) / (c + n) / (n + 1)) * x) *
      (kummerCoeff s c n * x ^ n) := by ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

theorem summable_kummer (s c x : ℝ) (hc : 0 < c) :
    Summable (fun n => kummerCoeff s c n * x ^ n) :=
  (summable_norm_kummer s c x hc).of_norm

private lemma coeff_nonneg {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c) (n : ℕ) :
    0 ≤ kummerCoeff s c n := by
  apply div_nonneg _ (mul_nonneg (ascPochhammer_pos n c hc).le (by positivity))
  rcases hs.eq_or_lt with he | hp
  · rw [← he, ascPochhammer_eval_zero]
    split_ifs <;> norm_num
  · exact (ascPochhammer_pos n s hp).le

private lemma coeff_deriv (s : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ((n : ℝ) + 1) * kummerCoeff s c (n + 1) =
      s / c * kummerCoeff (s + 1) (c + 1) n := by
  have hpc := (ascPochhammer_pos n (c + 1) (by linarith)).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hc0 := hc.ne'
  simp only [kummerCoeff, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private lemma kummer_tail (s : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    kummer s c x = 1 + ∑' n : ℕ, kummerCoeff s c (n + 1) * x ^ (n + 1) := by
  simpa [kummer, coeff_zero] using (summable_kummer s c x hc).tsum_eq_zero_add

theorem hasDerivAt_kummer (s : ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasDerivAt (kummer s c) (s / c * kummer (s + 1) (c + 1) x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let g : ℕ → ℝ → ℝ := fun n y => kummerCoeff s c (n + 1) * y ^ (n + 1)
  let g' : ℕ → ℝ → ℝ := fun n y => s / c * kummerCoeff (s + 1) (c + 1) n * y ^ n
  let u : ℕ → ℝ := fun n => ‖s / c‖ * ‖kummerCoeff (s + 1) (c + 1) n * R ^ n‖
  have hu : Summable u := (summable_norm_kummer (s + 1) (c + 1) R (by linarith)).mul_left _
  have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have ht : HasDerivAt (fun z : ℝ => kummerCoeff s c (n + 1) * z ^ (n + 1))
        (kummerCoeff s c (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
      simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
        ((hasDerivAt_id y).pow (n + 1)).const_mul (kummerCoeff s c (n + 1))
    convert ht using 1 <;> (try rfl)
    dsimp [g']
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, mul_comm (kummerCoeff s c (n + 1)), coeff_deriv s hc]
  have hb : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by rw [Real.norm_eq_abs]; exact (abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩)
    dsimp [g', u]
    simp only [abs_mul, abs_pow, abs_of_pos hR]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact pow_le_pow_left₀ (abs_nonneg _) hyR n
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have hx : x ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self x, neg_abs_le x]
  have hg0 : Summable (fun n => g n 0) := by
    simp [g]
  have ht := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hd hb h0 hg0 hx
  have he : (fun y => 1 + ∑' n, g n y) = kummer s c := by
    ext y
    exact (kummer_tail s hc y).symm
  have h := ht.const_add 1
  rw [he] at h
  convert h using 1 <;> (try rfl)
  dsimp [g', kummer]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]

lemma pochhammer_shift (c : ℝ) (n : ℕ) :
    c * (ascPochhammer ℝ n).eval (c + 1) =
      (c + n) * (ascPochhammer ℝ n).eval c := by
  calc
    _ = (ascPochhammer ℝ (n + 1)).eval c := by
      simp [ascPochhammer_succ_left, Polynomial.eval_comp]
    _ = _ := by rw [ascPochhammer_succ_eval]; ring

private lemma coeff_lower_shift (s : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    kummerCoeff s c (n + 1) = kummerCoeff s (c + 1) (n + 1) +
      s / (c * (c + 1)) * kummerCoeff (s + 1) (c + 2) n := by
  have hc0 := hc.ne'
  have hc1 : c + 1 ≠ 0 := by positivity
  have hp := (ascPochhammer_pos n c hc).ne'
  have hp1 := (ascPochhammer_pos n (c + 1) (by linarith)).ne'
  have hp2 := (ascPochhammer_pos n (c + 2) (by linarith)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcN : c + (n : ℝ) ≠ 0 := by positivity
  have hcN1 : c + 1 + (n : ℝ) ≠ 0 := by positivity
  have hrel1 := pochhammer_shift (c + 1) n
  have hrepl : (ascPochhammer ℝ n).eval (c + 2) =
      ((c + 1 + n) * (ascPochhammer ℝ n).eval (c + 1)) / (c + 1) := by
    apply (eq_div_iff hc1).mpr
    simpa only [show c + 1 + 1 = c + 2 by ring, mul_comm] using hrel1
  simp only [kummerCoeff, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show c + 1 + 1 = c + 2 by ring, hrepl]
  field_simp
  ring

private lemma coeff_ode (s : ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    s / c * ((s + 1) / (c + 1) * kummerCoeff (s + 2) (c + 2) n) +
      c * (s / c * kummerCoeff (s + 1) (c + 1) (n + 1)) -
      s / c * kummerCoeff (s + 1) (c + 1) n - s * kummerCoeff s c (n + 1) = 0 := by
  have hd := coeff_deriv (s + 1) (by linarith : 0 < c + 1) n
  have hd0 := coeff_deriv s hc n
  have hr := coeff_succ (s + 1) (by linarith : 0 < c + 1) n
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcn : c + 1 + (n : ℝ) ≠ 0 := by positivity
  have hs2 : s + 1 + 1 = s + 2 := by ring
  have hc2 : c + 1 + 1 = c + 2 := by ring
  rw [hs2, hc2] at hd
  rw [← hd, hr]
  have hk : kummerCoeff s c (n + 1) =
      (s / c * kummerCoeff (s + 1) (c + 1) n) / (n + 1) := by
    exact (eq_div_iff hn).mpr (by nlinarith [hd0])
  rw [hk]
  field_simp
  ring

end D5.S3.Analytic.KummerRatio.Series

end

section

open Filter Topology
open D5.S3.Analytic.BesselRedheffer.Defs

namespace D5.S3.Analytic.BesselRedheffer.Series

set_option maxHeartbeats 800000 in
noncomputable def coeff (b : ℝ) (n : ℕ) : ℝ :=
  1 / ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval b)

set_option maxHeartbeats 800000 in
private lemma coeff_zero_m4 (b : ℝ) : coeff b 0 = 1 := by simp [coeff]

set_option maxHeartbeats 800000 in
lemma coeff_succ {b : ℝ} (hb : 0 < b) (n : ℕ) :
    coeff b (n + 1) = (1 / (b + n) / (n + 1)) * coeff b n := by
  have hp := (ascPochhammer_pos n b hb).ne'
  have hbn : b + (n : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  simp only [coeff, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

set_option maxHeartbeats 800000 in
lemma summable_norm_series {b : ℝ} (hb : 0 < b) (t : ℝ) :
    Summable (fun n => ‖coeff b n * t ^ n‖) := by
  have hi : Tendsto (fun n : ℕ => 1 / (b + (n : ℝ))) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_left atTop b tendsto_natCast_atTop_atTop)
  have hq : Tendsto (fun n : ℕ => (1 / (b + n) / (n + 1)) * t) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_div, one_mul, zero_mul] using
      (hi.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const t
  apply summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
  have hqn : Tendsto (fun n : ℕ => ‖(1 / (b + n) / (n + 1)) * t‖) atTop (𝓝 0) := by
    simpa using hq.norm
  filter_upwards [hqn.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  simp only [norm_norm]
  rw [coeff_succ hb, pow_succ]
  have he : ((1 / (b + (n : ℝ)) / (n + 1)) * coeff b n) * (t ^ n * t) =
      ((1 / (b + n) / (n + 1)) * t) * (coeff b n * t ^ n) := by ring
  rw [he, norm_mul]
  exact mul_le_mul_of_nonneg_right hn.le (norm_nonneg _)

set_option maxHeartbeats 800000 in
theorem nbessel_zero (ν : ℝ) : nbessel ν 0 = 1 := by
  rw [nbessel, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

set_option maxHeartbeats 800000 in
private noncomputable def entire (b t : ℝ) : ℝ := ∑' n : ℕ, coeff b n * t ^ n

set_option maxHeartbeats 800000 in
private lemma coeff_deriv_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ((n : ℝ) + 1) * coeff b (n + 1) = 1 / b * coeff (b + 1) n := by
  have hp := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hb0 := hb.ne'
  simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

set_option maxHeartbeats 800000 in
private lemma entire_tail {b : ℝ} (hb : 0 < b) (t : ℝ) :
    entire b t = 1 + ∑' n : ℕ, coeff b (n + 1) * t ^ (n + 1) := by
  simpa [entire, coeff_zero_m4] using (summable_norm_series hb t).of_norm.tsum_eq_zero_add

set_option maxHeartbeats 800000 in
private lemma hasDerivAt_entire {b : ℝ} (hb : 0 < b) (t : ℝ) :
    HasDerivAt (entire b) (1 / b * entire (b + 1) t) t := by
  let R : ℝ := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let g : ℕ → ℝ → ℝ := fun n y => coeff b (n + 1) * y ^ (n + 1)
  let g' : ℕ → ℝ → ℝ := fun n y => 1 / b * coeff (b + 1) n * y ^ n
  let u : ℕ → ℝ := fun n => ‖1 / b‖ * ‖coeff (b + 1) n * R ^ n‖
  have hu : Summable u := (summable_norm_series (by linarith : 0 < b + 1) R).mul_left _
  have hd : ∀ n y, y ∈ Set.Ioo (-R) R → HasDerivAt (g n) (g' n y) y := by
    intro n y hy
    have ht : HasDerivAt (fun z : ℝ => coeff b (n + 1) * z ^ (n + 1))
        (coeff b (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ n)) y := by
      simpa only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one] using
        ((hasDerivAt_id y).pow (n + 1)).const_mul (coeff b (n + 1))
    convert ht using 1 <;> (try rfl)
    dsimp [g']
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← mul_assoc, mul_comm (coeff b (n + 1)), coeff_deriv_m4 hb]
  have hbnd : ∀ n y, y ∈ Set.Ioo (-R) R → ‖g' n y‖ ≤ u n := by
    intro n y hy
    have hyR : ‖y‖ ≤ R := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
    dsimp [g', u]
    simp only [abs_mul, abs_pow, abs_of_pos hR]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact pow_le_pow_left₀ (abs_nonneg _) hyR n
  have h0 : (0 : ℝ) ∈ Set.Ioo (-R) R := ⟨by linarith, hR⟩
  have ht : t ∈ Set.Ioo (-R) R := by
    dsimp [R]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  have hg0 : Summable (fun n => g n 0) := by simp [g]
  have hd := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    hd hbnd h0 hg0 ht
  have he : (fun y => 1 + ∑' n, g n y) = entire b := by
    ext y
    exact (entire_tail hb y).symm
  have h := hd.const_add 1
  rw [he] at h
  convert h using 1 <;> (try rfl)
  dsimp [g', entire]
  simp_rw [mul_assoc]
  rw [tsum_mul_left]

set_option maxHeartbeats 800000 in
private lemma nbessel_eq_entire (ν x : ℝ) :
    nbessel ν x = entire (ν + 1) (-(x ^ 2) / 4) := by
  apply tsum_congr
  intro n
  simp only [coeff, div_eq_mul_inv, mul_comm, one_mul]

set_option maxHeartbeats 800000 in
theorem hasDerivAt_nbessel {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    HasDerivAt (nbessel ν) (-x / (2 * (ν + 1)) * nbessel (ν + 1) x) x := by
  have hg : HasDerivAt (fun y : ℝ => -(y ^ 2) / 4) (-x / 2) x := by
    convert (((hasDerivAt_id x).pow 2).neg.div_const 4) using 1 <;> (try rfl) <;> simp <;> ring
  have hh := (hasDerivAt_entire (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)).comp x hg
  simp only [Function.comp_def] at hh
  simp_rw [← nbessel_eq_entire] at hh
  convert hh using 1 <;> (try rfl)
  rw [nbessel_eq_entire (ν + 1)]
  have hν0 : ν + 1 ≠ 0 := by linarith
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
theorem continuous_nbessel {ν : ℝ} (hν : -1 < ν) : Continuous (nbessel ν) :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_nbessel hν x).continuousAt)

set_option maxHeartbeats 800000 in
private lemma coeff_lower_shift_m4 {b : ℝ} (hb : 0 < b) (n : ℕ) :
    coeff b (n + 1) = coeff (b + 1) (n + 1) +
      1 / (b * (b + 1)) * coeff (b + 2) n := by
  have hb0 := hb.ne'
  have hb1 : b + 1 ≠ 0 := by positivity
  have hp := (ascPochhammer_pos n b hb).ne'
  have hp1 := (ascPochhammer_pos n (b + 1) (by linarith)).ne'
  have hp2 := (ascPochhammer_pos n (b + 2) (by linarith)).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hbn : b + (n : ℝ) ≠ 0 := by positivity
  have hbn1 : b + 1 + (n : ℝ) ≠ 0 := by positivity
  have hrel := D5.S3.Analytic.KummerRatio.Series.pochhammer_shift (b + 1) n
  have hrepl : (ascPochhammer ℝ n).eval (b + 2) =
      ((b + 1 + n) * (ascPochhammer ℝ n).eval (b + 1)) / (b + 1) := by
    apply (eq_div_iff hb1).mpr
    simpa only [show b + 1 + 1 = b + 2 by ring, mul_comm] using hrel
  simp only [coeff, ascPochhammer_succ_left, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show b + 1 + 1 = b + 2 by ring, hrepl]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private lemma entire_contiguous {b : ℝ} (hb : 0 < b) (t : ℝ) :
    entire b t = entire (b + 1) t + t / (b * (b + 1)) * entire (b + 2) t := by
  rw [entire_tail hb, entire_tail (by linarith : 0 < b + 1)]
  have he : (fun n : ℕ => coeff b (n + 1) * t ^ (n + 1)) =
      (fun n => coeff (b + 1) (n + 1) * t ^ (n + 1) +
        t / (b * (b + 1)) * (coeff (b + 2) n * t ^ n)) := by
    ext n
    rw [coeff_lower_shift_m4 hb, pow_succ]
    ring
  have hs1 := (summable_nat_add_iff 1).mpr (summable_norm_series (by linarith : 0 < b + 1) t).of_norm
  have hs2 := (summable_norm_series (by linarith : 0 < b + 2) t).of_norm.mul_left
    (t / (b * (b + 1)))
  rw [he, hs1.tsum_add hs2, tsum_mul_left]
  dsimp only [entire]
  ring

set_option maxHeartbeats 800000 in
theorem nbessel_contiguous {ν : ℝ} (hν : -1 < ν) (x : ℝ) :
    nbessel ν x = nbessel (ν + 1) x -
      x ^ 2 / (4 * (ν + 1) * (ν + 2)) * nbessel (ν + 2) x := by
  simp_rw [nbessel_eq_entire]
  have he := entire_contiguous (by linarith : 0 < ν + 1) (-(x ^ 2) / 4)
  rw [show ν + 1 + 1 = ν + 2 by ring, show ν + 1 + 2 = ν + 2 + 1 by ring] at he
  convert he using 1 <;> (try rfl) <;> field_simp <;> ring

end D5.S3.Analytic.BesselRedheffer.Series

end

section

noncomputable section
open Filter Topology
open scoped BigOperators
namespace D5.S3.Analytic.BesselRatioLogConcavity.Result

def besselI (ν z : ℝ) : ℝ :=
  ∑' k : ℕ, (z / 2) ^ ((2 * k : ℕ) + ν) /
    ((k.factorial : ℝ) * Real.Gamma (k + ν + 1))

def claim : Prop :=
  ∀ ν1 ν2 a1 a2 : ℝ, 0 < ν2 → ν2 ≤ ν1 → 0 < a1 → a1 ≤ a2 →
    ConcaveOn ℝ (Set.Ioi 0)
      (fun x => Real.log (besselI ν1 (a1 * x) / besselI ν2 (a2 * x)))

private def term (ν w : ℝ) (k : ℕ) : ℝ :=
  w ^ k / ((k.factorial : ℝ) * (ascPochhammer ℝ k).eval (ν + 1))

private lemma term_nonneg {ν w : ℝ} (hν : -1 < ν) (hw : 0 ≤ w) (k : ℕ) :
    0 ≤ term ν w k := by
  exact div_nonneg (pow_nonneg hw _) (mul_nonneg (Nat.cast_nonneg _)
    (ascPochhammer_pos k (ν+1) (by linarith)).le)

private lemma term_eq_coeff (ν w : ℝ) (k : ℕ) :
    term ν w k = D5.S3.Analytic.BesselRedheffer.Series.coeff (ν+1) k * w^k := by
  simp only [term, D5.S3.Analytic.BesselRedheffer.Series.coeff]
  ring

private lemma term_step {ν : ℝ} (hν : -1 < ν) (w : ℝ) (k : ℕ) :
    term ν w (k+1) = (w / ((k+1) * (ν+1+k))) * term ν w k := by
  rw [term_eq_coeff, term_eq_coeff,
    D5.S3.Analytic.BesselRedheffer.Series.coeff_succ (by linarith : 0 < ν+1), pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private lemma term_summable {ν : ℝ} (hν : -1 < ν) (w : ℝ) :
    Summable (term ν w) := by
  convert (D5.S3.Analytic.BesselRedheffer.Series.summable_norm_series
    (by linarith : 0 < ν+1) w).of_norm using 1 <;> (try rfl)
  ext k
  exact term_eq_coeff ν w k

private lemma bessel_term_eq {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) (k : ℕ) :
    (z/2) ^ ((2*k:ℕ)+ν) / ((k.factorial:ℝ) * Real.Gamma (k+ν+1)) =
      ((z/2)^ν / Real.Gamma (ν+1)) * term ν (z^2/4) k := by
  rw [show (k:ℝ)+ν+1 = (ν+1)+k by ring,
    D5.S3.Analytic.KummerRatio.BetaIntegral.gamma_pochhammer (by linarith)]
  rw [Real.rpow_add (by positivity : 0 < z/2), Real.rpow_natCast]
  have he : (z/2)^(2*k) = (z^2/4)^k := by
    rw [pow_mul]; congr 1; ring
  rw [he]
  unfold term
  ring

lemma bessel_summable {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    Summable (fun k : ℕ => (z/2)^((2*k:ℕ)+ν) /
      ((k.factorial:ℝ)*Real.Gamma (k+ν+1))) := by
  simp_rw [bessel_term_eq hν hz]
  exact (term_summable hν (z^2/4)).mul_left _

private lemma bessel_eq {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    besselI ν z = (z/2)^ν / Real.Gamma (ν+1) * ∑' k, term ν (z^2/4) k := by
  unfold besselI
  simp_rw [bessel_term_eq hν hz]
  rw [tsum_mul_left]

private def series (w : ℝ) : ℝ := ∑' k, term (1/10) w k

private lemma series_pos {w : ℝ} (hw : 0 ≤ w) : 0 < series w := by
  have h := (term_summable (by norm_num : -1 < (1/10:ℝ)) w).sum_le_tsum
    ({0} : Finset ℕ) (fun n _ => term_nonneg (by norm_num) hw n)
  exact lt_of_lt_of_le (by norm_num [term]) h

private def qterm (w : ℚ) : ℕ → ℚ
  | 0 => 1
  | k+1 => w / ((k+1)*(11/10+k)) * qterm w k
private def qlower (w : ℚ) : ℚ := ∑ k ∈ Finset.range 60, qterm w k
private def qratio (w : ℚ) : ℚ := w / (61*(611/10))
private def qupper (w : ℚ) : ℚ := qlower w + qterm w 60 / (1-qratio w)

private lemma term_cast (w : ℚ) (k : ℕ) :
    term (1/10) (w:ℝ) k = (qterm w k : ℝ) := by
  induction k with
  | zero => norm_num [term, qterm]
  | succ k ih =>
    rw [term_step (by norm_num), qterm, Rat.cast_mul, Rat.cast_div, ih]
    push_cast
    norm_num

private lemma series_lower (w : ℚ) (hw : 0 ≤ w) : (qlower w:ℝ) ≤ series w := by
  have h := (term_summable (by norm_num : -1 < (1/10:ℝ)) (w:ℝ)).sum_le_tsum
    (Finset.range 60) (fun n _ => term_nonneg (by norm_num) (by exact_mod_cast hw) n)
  simpa only [qlower, Rat.cast_sum, term_cast, series] using h

private lemma tail_ratio (w : ℚ) (hw : 0 ≤ w) (k : ℕ) (hk : 60 ≤ k) :
    term (1/10) (w:ℝ) (k+1) ≤ (qratio w:ℝ) * term (1/10) (w:ℝ) k := by
  rw [term_step (by norm_num)]
  apply mul_le_mul_of_nonneg_right _ (term_nonneg (by norm_num) (by exact_mod_cast hw) k)
  have hk' : (60:ℝ) ≤ k := Nat.ofNat_le_cast.mpr hk
  have hd : (61:ℝ)*(611/10) ≤ (k+1)*((1/10)+1+k) := by nlinarith
  dsimp only [qratio]
  push_cast
  norm_num at hd ⊢
  exact div_le_div_of_nonneg_left (by exact_mod_cast hw) (by norm_num) hd

private lemma series_upper (w : ℚ) (hw : 0 ≤ w) (hr : qratio w < 1) :
    series w ≤ (qupper w:ℝ) := by
  have hr0 : (0:ℝ) ≤ (qratio w:ℝ) := by
    dsimp [qratio]; push_cast; positivity
  have hr1 : (qratio w:ℝ) < 1 := by exact_mod_cast hr
  have hm (n : ℕ) : term (1/10) (w:ℝ) (n+60) ≤
      (qratio w:ℝ)^n * term (1/10) (w:ℝ) 60 := by
    simpa only [zero_add] using le_geom (u := fun n => term (1/10) (w:ℝ) (n+60))
      hr0 n (fun k _ => tail_ratio w hw (k+60) (by omega))
  have ht := Summable.tsum_le_tsum hm
    ((summable_nat_add_iff 60).2 (term_summable (by norm_num) (w:ℝ)))
    ((summable_geometric_of_lt_one hr0 hr1).mul_right (term (1/10) (w:ℝ) 60))
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr0 hr1] at ht
  have he := Summable.sum_add_tsum_nat_add 60 (term_summable (ν := 1/10) (by norm_num) (w:ℝ))
  unfold series
  rw [← he]
  simp_rw [term_cast]
  unfold qupper qlower
  push_cast
  simp_rw [term_cast] at ht
  exact add_le_add le_rfl (by simpa [div_eq_mul_inv, mul_comm] using ht)

private lemma bessel_ratio {ν t : ℝ} (hν : -1 < ν) (ht : 0 < t) :
    besselI ν t / besselI ν (2*t) =
      (2:ℝ)^(-ν) * ((∑' k, term ν (t^2/4) k) / (∑' k, term ν (t^2) k)) := by
  rw [bessel_eq hν ht, bessel_eq hν (by positivity)]
  rw [show (2*t)^2/4 = t^2 by ring, show 2*t/2 = t by ring,
    Real.div_rpow (by positivity : 0 ≤ t) (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_neg (by norm_num)]
  have hg := (Real.Gamma_pos_of_pos (by linarith : 0 < ν+1)).ne'
  have hp := (Real.rpow_pos_of_pos ht ν).ne'
  field_simp

private lemma bessel_pos {ν z : ℝ} (hν : -1 < ν) (hz : 0 < z) :
    0 < besselI ν z := by
  have hp (k : ℕ) : 0 < (z/2)^((2*k:ℕ)+ν) /
      ((k.factorial:ℝ)*Real.Gamma (k+ν+1)) := by
    have hg := Real.Gamma_pos_of_pos (show 0 < (k:ℝ)+ν+1 by
      have h := Nat.cast_nonneg' (α := ℝ) k; linarith)
    positivity
  have hh := (bessel_summable hν hz).sum_le_tsum ({0} : Finset ℕ)
    (fun k _ => (hp k).le)
  exact lt_of_lt_of_le (by simpa only [Finset.sum_singleton] using hp 0) hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

private lemma numeric_certificate :
    (1584/1000:ℚ) ≤ qlower (9/16) ∧
    (223368/1000:ℚ) ≤ qlower (225/16) ∧
    (894574/1000:ℚ) ≤ qlower (81/4) ∧
    qupper (81/16) ≤ (15316/1000:ℚ) ∧
    qupper (9/4) ≤ (4447/1000:ℚ) ∧
    qupper (225/4) ≤ (264068:ℚ) := by
  norm_num [qlower, qupper, qratio, qterm, Finset.sum_range_succ]

private lemma series_product :
    series (81/16)^2 * series (9/4) * series (225/4) <
      series (9/16) * series (225/16) * series (81/4)^2 := by
  obtain ⟨c1,c2,c3,c4,c5,c6⟩ := numeric_certificate
  have l1 : (1584/1000:ℝ) ≤ series (9/16) := by
    refine le_trans (b := (qlower (9/16):ℝ)) ?_ ?_
    · convert (Rat.cast_le (K := ℝ)).mpr c1 using 1 <;> (try rfl) <;> norm_num
    · convert series_lower (9/16) (by norm_num) using 1 <;> (try rfl) <;> norm_num
  have l2 : (223368/1000:ℝ) ≤ series (225/16) := by
    refine le_trans (b := (qlower (225/16):ℝ)) ?_ ?_
    · convert (Rat.cast_le (K := ℝ)).mpr c2 using 1 <;> (try rfl) <;> norm_num
    · convert series_lower (225/16) (by norm_num) using 1 <;> (try rfl) <;> norm_num
  have l3 : (894574/1000:ℝ) ≤ series (81/4) := by
    refine le_trans (b := (qlower (81/4):ℝ)) ?_ ?_
    · convert (Rat.cast_le (K := ℝ)).mpr c3 using 1 <;> (try rfl) <;> norm_num
    · convert series_lower (81/4) (by norm_num) using 1 <;> (try rfl) <;> norm_num
  have u1 : series (81/16) ≤ (15316/1000:ℝ) := by
    refine le_trans (b := (qupper (81/16):ℝ)) ?_ ?_
    · convert series_upper (81/16) (by norm_num) (by norm_num [qratio]) using 1 <;> (try rfl) <;> norm_num
    · convert (Rat.cast_le (K := ℝ)).mpr c4 using 1 <;> (try rfl) <;> norm_num
  have u2 : series (9/4) ≤ (4447/1000:ℝ) := by
    refine le_trans (b := (qupper (9/4):ℝ)) ?_ ?_
    · convert series_upper (9/4) (by norm_num) (by norm_num [qratio]) using 1 <;> (try rfl) <;> norm_num
    · convert (Rat.cast_le (K := ℝ)).mpr c5 using 1 <;> (try rfl) <;> norm_num
  have u3 : series (225/4) ≤ (264068:ℝ) := by
    refine le_trans (b := (qupper (225/4):ℝ)) ?_ ?_
    · convert series_upper (225/4) (by norm_num) (by norm_num [qratio]) using 1 <;> (try rfl) <;> norm_num
    · convert (Rat.cast_le (K := ℝ)).mpr c6 using 1 <;> (try rfl) <;> norm_num
  have p1 := (series_pos (w := 81/16) (by norm_num)).le
  have p2 := (series_pos (w := 9/4) (by norm_num)).le
  have p3 := (series_pos (w := 225/4) (by norm_num)).le
  have p4 := (series_pos (w := 9/16) (by norm_num)).le
  have p5 := (series_pos (w := 225/16) (by norm_num)).le
  calc
    _ ≤ (15316/1000:ℝ)^2 * (4447/1000) * 264068 := by gcongr
    _ < (1584/1000:ℝ) * (223368/1000) * (894574/1000)^2 := by norm_num
    _ ≤ _ := by gcongr

private lemma witness :
    (besselI (1/10) (9/2) / besselI (1/10) 9)^2 <
      (besselI (1/10) (3/2) / besselI (1/10) 3) *
      (besselI (1/10) (15/2) / besselI (1/10) 15) := by
  have he (t : ℝ) (ht : 0 < t) :
      besselI (1/10) t / besselI (1/10) (2*t) =
        (2:ℝ)^(-(1/10:ℝ)) * (series (t^2/4) / series (t^2)) :=
    bessel_ratio (by norm_num) ht
  have e1 := he (3/2) (by norm_num)
  have e2 := he (9/2) (by norm_num)
  have e3 := he (15/2) (by norm_num)
  norm_num only [show (3/2:ℝ)^2=9/4 by norm_num,
    show (9/2:ℝ)^2=81/4 by norm_num,
    show (15/2:ℝ)^2=225/4 by norm_num] at e1 e2 e3
  rw [e1, e2, e3]
  have hp (w : ℝ) (hw : 0 ≤ w) : 0 < series w := series_pos hw
  have hd : (series (81/16) / series (81/4))^2 <
      (series (9/16) / series (9/4)) * (series (225/16) / series (225/4)) := by
    rw [div_pow, div_mul_div_comm]
    apply (div_lt_div_iff₀ (pow_pos (hp _ (by norm_num)) _)
      (mul_pos (hp _ (by norm_num)) (hp _ (by norm_num)))).2
    convert series_product using 1 <;> (try rfl); ring
  have hc : 0 < (2:ℝ)^(-(1/10:ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  calc
    _ = ((2:ℝ)^(-(1/10:ℝ)))^2 * (series (81/16) / series (81/4))^2 :=
      mul_pow _ _ _
    _ < ((2:ℝ)^(-(1/10:ℝ)))^2 *
        ((series (9/16) / series (9/4)) * (series (225/16) / series (225/4))) :=
      mul_lt_mul_of_pos_left hd (pow_pos hc _)
    _ = _ := by ring

theorem result : ¬ claim := by
  intro hclaim
  have hc := hclaim (1/10) (1/10) 1 2 (by norm_num) (le_refl _) zero_lt_one (by norm_num)
  have hcc := hc.2
  have hm := hcc (x := (3/2:ℝ)) (by norm_num : (3/2:ℝ) ∈ Set.Ioi 0)
    (y := (15/2:ℝ)) (by norm_num : (15/2:ℝ) ∈ Set.Ioi 0)
    (a := (1/2:ℝ)) (b := (1/2:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul] at hm
  have p1 := div_pos (bessel_pos (ν := 1/10) (z := 3/2) (by norm_num) (by norm_num))
    (bessel_pos (ν := 1/10) (z := 3) (by norm_num) (by norm_num))
  have p2 := div_pos (bessel_pos (ν := 1/10) (z := 9/2) (by norm_num) (by norm_num))
    (bessel_pos (ν := 1/10) (z := 9) (by norm_num) (by norm_num))
  have p3 := div_pos (bessel_pos (ν := 1/10) (z := 15/2) (by norm_num) (by norm_num))
    (bessel_pos (ν := 1/10) (z := 15) (by norm_num) (by norm_num))
  have hl := Real.log_lt_log (pow_pos p2 2) witness
  rw [Real.log_pow, Real.log_mul p1.ne' p3.ne'] at hl
  norm_num at hl
  linarith

end D5.S3.Analytic.BesselRatioLogConcavity.Result

end

end

section

namespace D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation

open D5.S3.Analytic.BesselRedheffer.Defs

noncomputable def j : ℕ → ℝ
  | 0 => 0
  | 1 => firstZero 0
  | n + 2 => sInf {x : ℝ | 0 < x ∧ j (n + 1) < x ∧ (nbessel 0) x = 0}

noncomputable def S (α : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (j m) ^ α * (nbessel 0) (j k * x)

noncomputable def K (α : ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  if M = 0 then 1 else
    ∑ m ∈ Finset.Icc 1 M, (1 - (m : ℝ) / ((M : ℝ) + 1)) * (j m) ^ α * (nbessel 0) (j m * x)

def claim : Prop :=
  ∀ α : ℝ, 0 ≤ α → α ≤ (1 : ℝ) / 2 →
    ∀ M : ℕ, ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ K α M x

open Filter Topology Finset
open D5.S3.Analytic.BesselRedheffer.Defs
open D5.S3.Analytic.BesselRedheffer.Series

open D5.S3.Analytic.BesselRatioLogConcavity.Result


set_option maxHeartbeats 1600000 in
private noncomputable def truncSum (ν z : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, (-1 : ℝ) ^ n * term ν (z ^ 2 / 4) n

set_option maxHeartbeats 1600000 in
private theorem term_antitone {ν z : ℝ} {N : ℕ} (hν : 0 ≤ ν)
    (hsize : z ^ 2 / 4 ≤ (ν + 1 + N) * (N + 1)) :
    Antitone (fun n => term ν (z ^ 2 / 4) (n + N)) := by
  apply antitone_nat_of_succ_le
  intro n
  have hN : (N : ℝ) ≤ (n + N : ℕ) := by exact_mod_cast Nat.le_add_left N n
  have hden : 0 < ((n + N : ℕ) + 1 : ℝ) * (ν + 1 + (n + N : ℕ)) := by positivity
  have hsize' : z ^ 2 / 4 ≤ ((n + N : ℕ) + 1 : ℝ) * (ν + 1 + (n + N : ℕ)) := by
    calc
      _ ≤ (N + 1) * (ν + 1 + N) := by nlinarith [hsize]
      _ ≤ _ := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [show n + 1 + N = (n + N) + 1 by omega, term_step (by linarith : -1 < ν)]
  exact mul_le_of_le_one_left (term_nonneg (by linarith : -1 < ν) (by positivity : 0 ≤ z ^ 2 / 4) _) ((div_le_one hden).mpr hsize')

set_option maxHeartbeats 1600000 in
private theorem nbessel_eq_signed (ν z : ℝ) :
    nbessel ν z = ∑' n, (-1 : ℝ) ^ n * term ν (z ^ 2 / 4) n := by
  rw [nbessel_eq_entire]
  unfold entire
  apply tsum_congr
  intro n
  rw [term_eq_coeff]
  rw [show -(z ^ 2) / 4 = (-1 : ℝ) * (z ^ 2 / 4) by ring, mul_pow]
  ring

set_option maxHeartbeats 1600000 in
private theorem partial_bounds {ν z : ℝ} {N : ℕ} (hν : 0 ≤ ν)
    (hN : Even N) (hsize : z ^ 2 / 4 ≤ (ν + 1 + N) * (N + 1)) :
    truncSum ν z N ≤ nbessel ν z ∧ nbessel ν z ≤ truncSum ν z N + term ν (z ^ 2 / 4) N := by
  let f : ℕ → ℝ := fun n => term ν (z ^ 2 / 4) (n + N)
  have hfs : Summable f := (summable_nat_add_iff N).mpr (term_summable (by linarith : -1 < ν) (z ^ 2 / 4))
  have hfm : Antitone f := term_antitone hν hsize
  have hfl := hfs.tendsto_alternating_series_tsum
  have hlo := hfm.alternating_series_le_tendsto hfl 0
  have hhi := hfm.tendsto_le_alternating_series hfl 0
  simp only [mul_zero, sum_range_zero] at hlo
  simp only [mul_zero, zero_add, sum_range_one, pow_zero, one_mul] at hhi
  have he := ((term_summable (by linarith : -1 < ν) (z ^ 2 / 4)).alternating).sum_add_tsum_nat_add N
  have htail : (fun n => (-1 : ℝ) ^ (n + N) * term ν (z ^ 2 / 4) (n + N)) =
      (fun n => (-1 : ℝ) ^ n * f n) := by
    funext n
    rw [pow_add, hN.neg_one_pow, mul_one]
  rw [htail, ← nbessel_eq_signed ν z] at he
  change truncSum ν z N + (∑' n, (-1 : ℝ) ^ n * f n) = nbessel ν z at he
  have hhi' : (∑' n, (-1 : ℝ) ^ n * f n) ≤ term ν (z ^ 2 / 4) N := by
    simpa only [f, Nat.zero_add] using hhi
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
private theorem bounds16 {ν z : ℝ} (hν : 0 ≤ ν) (hz : |z| ≤ 6) :
    truncSum ν z 16 ≤ nbessel ν z ∧ nbessel ν z ≤ truncSum ν z 16 + term ν (z ^ 2 / 4) 16 := by
  apply partial_bounds hν (by decide)
  have hz2 : z ^ 2 ≤ 36 := by nlinarith [sq_abs z, abs_nonneg z]
  have hp : (0 : ℝ) ≤ 17 * ν := by positivity
  norm_num
  nlinarith

set_option maxHeartbeats 1600000 in
private theorem order_one_positive {z : ℝ} (hz : |z| ≤ 481 / 200) : 0 < nbessel 1 z := by
  have hz2 : z ^ 2 ≤ (481 / 200 : ℝ) ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
  have hb := partial_bounds (ν := 1) (z := z) (N := 2) (by norm_num) (by decide)
    (by norm_num; nlinarith)
  have hpartial : truncSum 1 z 2 = 1 - z ^ 2 / 8 := by
    norm_num [truncSum, term, coeff, sum_range_succ, ascPochhammer_succ_eval]
    ring
  rw [hpartial] at hb
  nlinarith [hb.1]

set_option maxHeartbeats 1600000 in
private noncomputable def upper (ν lo hi : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, coeff (ν + 1) n * (if Even n then hi ^ n else -(lo ^ n))

set_option maxHeartbeats 1600000 in
private theorem coeff_nonneg_m6 {ν : ℝ} (hν : 0 ≤ ν) (n : ℕ) :
    0 ≤ coeff (ν + 1) n := by
  have h := term_nonneg (ν := ν) (by linarith) (by norm_num : (0 : ℝ) ≤ 1) n
  simpa only [term_eq_coeff, one_pow, mul_one] using h

set_option maxHeartbeats 1600000 in
private theorem partial_upper {ν z lo hi : ℝ} (hν : 0 ≤ ν) (hlo : 0 ≤ lo)
    (hl : lo ≤ z ^ 2 / 4) (hu : z ^ 2 / 4 ≤ hi) (N : ℕ) :
    truncSum ν z N ≤ upper ν lo hi N := by
  apply sum_le_sum
  intro n hn
  simp_rw [term_eq_coeff]
  rcases Nat.even_or_odd n with he | ho
  · rw [if_pos he, he.neg_one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu n) (coeff_nonneg_m6 hν n)
  · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow, neg_one_mul]
    have hp := pow_le_pow_left₀ hlo hl n
    nlinarith [mul_nonneg (coeff_nonneg_m6 hν n) (sub_nonneg.mpr hp)]

set_option maxHeartbeats 1600000 in
private theorem upper17 {ν z lo hi : ℝ} (hν : 0 ≤ ν) (hz : |z| ≤ 6) (hlo : 0 ≤ lo)
    (hl : lo ≤ z ^ 2 / 4) (hu : z ^ 2 / 4 ≤ hi) : nbessel ν z ≤ upper ν lo hi 17 := by
  have hb := (bounds16 hν hz).2
  have he : truncSum ν z 16 + term ν (z ^ 2 / 4) 16 = truncSum ν z 17 := by
    norm_num [truncSum, sum_range_succ]
  rw [he] at hb
  exact hb.trans (partial_upper hν hlo hl hu 17)

open Finset
open D5.S3.Analytic.BesselRedheffer.Defs
open D5.S3.Analytic.BesselRedheffer.Series

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem a_left_sign : 0 < nbessel 0 (24048255 / 10000000) := by
  have hb := (bounds16 (ν := 0) (z := 24048255 / 10000000) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (by norm_num [truncSum, term, coeff, sum_range_succ,
    ascPochhammer_succ_eval]) hb

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem a_right_sign : nbessel 0 (24048256 / 10000000) < 0 := by
  have hb := (bounds16 (ν := 0) (z := 24048256 / 10000000) (by norm_num) (by norm_num)).2
  exact lt_of_le_of_lt hb (by norm_num [truncSum, term, coeff, sum_range_succ,
    ascPochhammer_succ_eval])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem b_left_sign : nbessel 0 (55200781 / 10000000) < 0 := by
  have hb := (bounds16 (ν := 0) (z := 55200781 / 10000000) (by norm_num) (by norm_num)).2
  exact lt_of_le_of_lt hb (by norm_num [truncSum, term, coeff, sum_range_succ,
    ascPochhammer_succ_eval])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem b_right_sign : 0 < nbessel 0 (55200782 / 10000000) := by
  have hb := (bounds16 (ν := 0) (z := 55200782 / 10000000) (by norm_num) (by norm_num)).1
  exact lt_of_lt_of_le (by norm_num [truncSum, term, coeff, sum_range_succ,
    ascPochhammer_succ_eval]) hb

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem endpoint_signs :
    0 < nbessel 0 (24048255 / 10000000) ∧ nbessel 0 (24048256 / 10000000) < 0 ∧
    nbessel 0 (55200781 / 10000000) < 0 ∧ 0 < nbessel 0 (55200782 / 10000000) :=
  ⟨a_left_sign, a_right_sign, b_left_sign, b_right_sign⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem order_one_negative {z : ℝ} (hzl : 138 / 25 ≤ z) (hzu : z ≤ 5521 / 1000) :
    nbessel 1 z < 0 := by
  have hz0 : 0 ≤ z := by linarith
  have hqlo : (138 / 25 : ℝ) ^ 2 / 4 ≤ z ^ 2 / 4 := by nlinarith
  have hqhi : z ^ 2 / 4 ≤ (5521 / 1000 : ℝ) ^ 2 / 4 := by nlinarith
  have hb := upper17 (ν := 1) (z := z) (by norm_num)
    (by rw [abs_of_nonneg hz0]; linarith)
    (by norm_num : (0 : ℝ) ≤ (138 / 25 : ℝ) ^ 2 / 4) hqlo hqhi
  exact lt_of_le_of_lt hb (by norm_num [upper, coeff, sum_range_succ,
    ascPochhammer_succ_eval])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem scaled_a_value {a : ℝ} (hal : 24048255 / 10000000 ≤ a)
    (hau : a ≤ 24048256 / 10000000) : nbessel 0 (a * (999 / 1000)) ≤ 1 / 800 := by
  have ha0 : 0 ≤ a := by linarith
  have hz0 : 0 ≤ a * (999 / 1000 : ℝ) := by positivity
  have hzl : (24048255 / 10000000 : ℝ) * (999 / 1000) ≤ a * (999 / 1000) := by linarith
  have hzu : a * (999 / 1000) ≤ (24048256 / 10000000 : ℝ) * (999 / 1000) := by linarith
  have hqlo : ((24048255 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4 ≤
      (a * (999 / 1000)) ^ 2 / 4 := by nlinarith
  have hqhi : (a * (999 / 1000)) ^ 2 / 4 ≤
      ((24048256 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4 := by nlinarith
  have hb := upper17 (ν := 0) (z := a * (999 / 1000)) (by norm_num)
    (by rw [abs_of_nonneg hz0]; linarith)
    (by norm_num : (0 : ℝ) ≤ ((24048255 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4) hqlo hqhi
  exact hb.trans (by norm_num [upper, coeff, sum_range_succ, ascPochhammer_succ_eval])

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 2048 in
private theorem scaled_b_value {b : ℝ} (hbl : 55200781 / 10000000 ≤ b)
    (hbu : b ≤ 55200782 / 10000000) : nbessel 0 (b * (999 / 1000)) ≤ -(187 / 100000) := by
  have hb0 : 0 ≤ b := by linarith
  have hz0 : 0 ≤ b * (999 / 1000 : ℝ) := by positivity
  have hzl : (55200781 / 10000000 : ℝ) * (999 / 1000) ≤ b * (999 / 1000) := by linarith
  have hzu : b * (999 / 1000) ≤ (55200782 / 10000000 : ℝ) * (999 / 1000) := by linarith
  have hqlo : ((55200781 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4 ≤
      (b * (999 / 1000)) ^ 2 / 4 := by nlinarith
  have hqhi : (b * (999 / 1000)) ^ 2 / 4 ≤
      ((55200782 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4 := by nlinarith
  have hb := upper17 (ν := 0) (z := b * (999 / 1000)) (by norm_num)
    (by rw [abs_of_nonneg hz0]; linarith)
    (by norm_num : (0 : ℝ) ≤ ((55200781 / 10000000 : ℝ) * (999 / 1000)) ^ 2 / 4) hqlo hqhi
  exact hb.trans (by norm_num [upper, coeff, sum_range_succ, ascPochhammer_succ_eval])

open Finset
open D5.S3.Analytic.BesselRedheffer.Defs
open D5.S3.Analytic.BesselRedheffer.Series

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private noncomputable def p10 (q : ℝ) : ℝ :=
  ∑ n ∈ range 11, (-1 : ℝ) ^ n * q ^ n / ((n.factorial : ℝ) ^ 2)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private noncomputable def centralCertificate (u : ℝ) : ℝ :=
    (185137341166614376574821313582341298156147795908885199284673 / 2298186889847164108800000000000000000000000000000000000000000000 : ℝ) * u ^ 0 * (1 - u) ^ 10 +
    (3076044726911528959814342839779457701383877991709891157928801 / 1154223326374133760000000000000000000000000000000000000000000 : ℝ) * u ^ 1 * (1 - u) ^ 9 +
    (176011105967173068332102910551534908414978776488329502433 / 9620726743040000000000000000000000000000000000000000000 : ℝ) * u ^ 2 * (1 - u) ^ 8 +
    (6964906118535456578923049537358141581852474172769282447 / 126835752960000000000000000000000000000000000000000000 : ℝ) * u ^ 3 * (1 - u) ^ 7 +
    (79926542948746483386124545229023388800560606780826491 / 849346560000000000000000000000000000000000000000000 : ℝ) * u ^ 4 * (1 - u) ^ 6 +
    (92790935568593667218951705773991438344366211501047 / 921600000000000000000000000000000000000000000000 : ℝ) * u ^ 5 * (1 - u) ^ 5 +
    (33052339019338572792466724610271601003871773233 / 480000000000000000000000000000000000000000000 : ℝ) * u ^ 6 * (1 - u) ^ 4 +
    (289317324414301073197789483799963136112216549 / 9843750000000000000000000000000000000000000 : ℝ) * u ^ 7 * (1 - u) ^ 3 +
    (34945029020085281105488480368682290580519 / 4882812500000000000000000000000000000000 : ℝ) * u ^ 8 * (1 - u) ^ 2 +
    (50804507282635617912981660563584305287 / 66757202148437500000000000000000000000 : ℝ) * u ^ 9 * (1 - u) ^ 1 +
    (35444051062331358141362980569337 / 2607703208923339843750000000000000000 : ℝ) * u ^ 10 * (1 - u) ^ 0

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem central_identity (u : ℝ) :
    -(p10 ((231361 / 160000 : ℝ) + ((4761 / 625 : ℝ) - (231361 / 160000 : ℝ)) * u) + 1 / 100000) =
      centralCertificate u := by
  norm_num [p10, sum_range_succ, centralCertificate]
  ring

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem central_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ centralCertificate u := by
  unfold centralCertificate
  positivity

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
private theorem middle_negative {z : ℝ} (hzl : 481 / 200 ≤ z) (hzu : z ≤ 138 / 25) :
    nbessel 0 z < 0 := by
  have hz0 : 0 ≤ z := by linarith
  have hlo : (231361 / 160000 : ℝ) ≤ z ^ 2 / 4 := by norm_num; nlinarith
  have hhi : z ^ 2 / 4 ≤ (4761 / 625 : ℝ) := by norm_num; nlinarith
  let u := (z ^ 2 / 4 - (231361 / 160000 : ℝ)) / ((4761 / 625 : ℝ) - (231361 / 160000 : ℝ))
  have hu0 : 0 ≤ u := by dsimp [u]; exact div_nonneg (sub_nonneg.mpr hlo) (by norm_num)
  have hu1 : u ≤ 1 := by dsimp [u]; rw [div_le_one (by norm_num)]; linarith
  have he : (231361 / 160000 : ℝ) + ((4761 / 625 : ℝ) - (231361 / 160000 : ℝ)) * u = z ^ 2 / 4 := by
    dsimp [u]
    ring
  have hid := central_identity u
  rw [he] at hid
  have hp := central_nonneg hu0 hu1
  have hb := (partial_bounds (ν := 0) (z := z) (N := 10) (by norm_num) (by decide)
    (by norm_num; nlinarith)).2
  have hpoly : truncSum 0 z 10 + term 0 (z ^ 2 / 4) 10 = p10 (z ^ 2 / 4) := by
    norm_num [truncSum, term, coeff, p10, sum_range_succ, ascPochhammer_succ_eval]
    ring
  rw [hpoly] at hb
  linarith

open Set
open D5.S3.Analytic.BesselRedheffer.Defs
open D5.S3.Analytic.BesselRedheffer.Series

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem first_decreasing : StrictAntiOn (nbessel 0) (Icc 0 (481 / 200)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_nbessel (by norm_num)).continuousOn
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_nbessel (ν := 0) (by norm_num) z).deriv]
  have hp := order_one_positive (z := z) (by rw [abs_of_pos hz.1]; exact hz.2.le)
  norm_num
  nlinarith [mul_pos hz.1 hp]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem second_increasing : StrictMonoOn (nbessel 0) (Icc (138 / 25) (5521 / 1000)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_nbessel (by norm_num)).continuousOn
  intro z hz
  rw [interior_Icc] at hz
  rw [(hasDerivAt_nbessel (ν := 0) (by norm_num) z).deriv]
  have hn := order_one_negative hz.1.le hz.2.le
  have hz0 : 0 < z := by linarith [hz.1]
  norm_num
  nlinarith [mul_neg_of_pos_of_neg hz0 hn]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem root_brackets :
    (24048255 / 10000000 ≤ D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 1 ∧
      D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 1 ≤ 24048256 / 10000000) ∧
    (55200781 / 10000000 ≤ D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 2 ∧
      D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 2 ≤ 55200782 / 10000000) := by
  obtain ⟨hasign, hatop, hbsign, hbtop⟩ := endpoint_signs
  obtain ⟨a, ha, hza⟩ := intermediate_value_Icc'
    (by norm_num : (24048255 / 10000000 : ℝ) ≤ 24048256 / 10000000)
    (continuous_nbessel (ν := 0) (by norm_num)).continuousOn ⟨hatop.le, hasign.le⟩
  obtain ⟨b, hb, hzb⟩ := intermediate_value_Icc
    (by norm_num : (55200781 / 10000000 : ℝ) ≤ 55200782 / 10000000)
    (continuous_nbessel (ν := 0) (by norm_num)).continuousOn ⟨hbsign.le, hbtop.le⟩
  have ha0 : 0 < a := by linarith [ha.1]
  have hb0 : 0 < b := by linarith [hb.1]
  have hab : a < b := by linarith [ha.2, hb.1]
  have haIn : a ∈ Set.Icc 0 (481 / 200) := ⟨ha0.le, by linarith [ha.2]⟩
  have hbIn : b ∈ Set.Icc (138 / 25) (5521 / 1000) := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hfirst : firstZero 0 = a := by
    unfold firstZero
    apply le_antisymm
    · have hbelow : BddBelow {x : ℝ | 0 < x ∧ nbessel 0 x = 0} :=
        ⟨0, fun x hx => hx.1.le⟩
      exact csInf_le hbelow ⟨ha0, hza⟩
    · have hne : ({x : ℝ | 0 < x ∧ nbessel 0 x = 0} : Set ℝ).Nonempty :=
        ⟨a, ha0, hza⟩
      apply le_csInf hne
      rintro r ⟨hr, hzr⟩
      by_contra hn
      have hra : r < a := lt_of_not_ge hn
      have hm := first_decreasing ⟨hr.le, hra.le.trans haIn.2⟩ haIn hra
      rw [hzr, hza] at hm
      exact (lt_irrefl 0) hm
  have hj1 : D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 1 = a := by
    exact Real.ext_cauchy (congrArg Real.cauchy hfirst)
  have hnob : ∀ r : ℝ, 0 < r → a < r → nbessel 0 r = 0 → b ≤ r := by
    intro r hr har hzr
    by_contra hn
    have hrb : r < b := lt_of_not_ge hn
    have hneg : nbessel 0 r < 0 := by
      by_cases hsmall : r ≤ 481 / 200
      · have hm := first_decreasing haIn ⟨hr.le, hsmall⟩ har
        simpa only [hza] using hm
      · by_cases hmid : r ≤ 138 / 25
        · exact middle_negative (lt_of_not_ge hsmall).le hmid
        · have hm := second_increasing
            ⟨(lt_of_not_ge hmid).le, hrb.le.trans hbIn.2⟩ hbIn hrb
          simpa only [hzb] using hm
    rw [hzr] at hneg
    exact (lt_irrefl 0) hneg
  have hj2 : D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 2 = b := by
    change sInf {x : ℝ | 0 < x ∧ D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j 1 < x ∧ nbessel 0 x = 0} = b
    rw [hj1]
    apply le_antisymm
    · have hbelow : BddBelow {x : ℝ | 0 < x ∧ a < x ∧ nbessel 0 x = 0} :=
        ⟨0, fun x hx => hx.1.le⟩
      exact csInf_le hbelow ⟨hb0, hab, hzb⟩
    · have hne : ({x : ℝ | 0 < x ∧ a < x ∧ nbessel 0 x = 0} : Set ℝ).Nonempty :=
        ⟨b, hb0, hab, hzb⟩
      exact le_csInf hne (fun r hr => hnob r hr.1 hr.2.1 hr.2.2)
  rw [hj1, hj2]
  exact ⟨ha, hb⟩

open D5.S3.Analytic.BesselRedheffer.Defs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem two_mode (α x : ℝ) :
    K α 2 x = (2 * (j 1) ^ α * nbessel 0 (j 1 * x) +
      (j 2) ^ α * nbessel 0 (j 2 * x)) / 3 := by
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by exact Finset.val_inj.mp rfl
  norm_num [K, hIcc]
  ring

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem point_negative : K (1 / 2) 2 (999 / 1000) < 0 := by
  obtain ⟨ha, hb⟩ := root_brackets
  have ha0 : 0 ≤ j 1 := by linarith [ha.1]
  have hb0 : 0 ≤ j 2 := by linarith [hb.1]
  have hsqra := Real.sq_sqrt ha0
  have hsqrb := Real.sq_sqrt hb0
  have hsa0 := Real.sqrt_nonneg (j 1)
  have hsb0 := Real.sqrt_nonneg (j 2)
  have hsa : Real.sqrt (j 1) ≤ 1551 / 1000 := by nlinarith [ha.2]
  have hsb : 2349 / 1000 ≤ Real.sqrt (j 2) := by nlinarith [hb.1]
  have hfa := scaled_a_value ha.1 ha.2
  have hfb := scaled_b_value hb.1 hb.2
  have hmulA : Real.sqrt (j 1) * nbessel 0 (j 1 * (999 / 1000)) ≤
      (1551 / 1000) * (1 / 800) := by
    calc
      _ ≤ Real.sqrt (j 1) * (1 / 800) := mul_le_mul_of_nonneg_left hfa hsa0
      _ ≤ _ := mul_le_mul_of_nonneg_right hsa (by norm_num)
  have hmulB : Real.sqrt (j 2) * nbessel 0 (j 2 * (999 / 1000)) ≤
      (2349 / 1000) * (-(187 / 100000)) := by
    calc
      _ ≤ Real.sqrt (j 2) * (-(187 / 100000)) := mul_le_mul_of_nonneg_left hfb hsb0
      _ ≤ _ := mul_le_mul_of_nonpos_right hsb (by norm_num)
  rw [two_mode, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  nlinarith

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem result : ¬ claim := by
  intro h
  have hp := h (1 / 2) (by norm_num) (by norm_num) 2 (999 / 1000) (by norm_num) (by norm_num)
  exact (not_le_of_gt point_negative) hp

end D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation

end

namespace OMA.P_arxiv_2410_17681

open D5.S3.Analytic.BesselRedheffer.Defs

theorem nbessel_zero_eq : nbessel 0 = OMA.S_arxiv_2410_17681.besselJ0 := by
  funext x
  unfold nbessel OMA.S_arxiv_2410_17681.besselJ0
  congr 1
  funext k
  rw [zero_add, ascPochhammer_eval_one, pow_two (k.factorial : ℝ)]

theorem j_eq : ∀ n : ℕ,
    D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j n = OMA.S_arxiv_2410_17681.j n
  | 0 => by
    rw [D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j, OMA.S_arxiv_2410_17681.j]
  | 1 => by
    rw [D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j, OMA.S_arxiv_2410_17681.j,
      firstZero, nbessel_zero_eq]
  | n + 2 => by
    rw [D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.j, OMA.S_arxiv_2410_17681.j,
      j_eq (n + 1), nbessel_zero_eq]

theorem K_eq (α : ℝ) (M : ℕ) (x : ℝ) :
    D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.K α M x =
      OMA.S_arxiv_2410_17681.K α M x := by
  unfold D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.K OMA.S_arxiv_2410_17681.K
  simp only [j_eq, nbessel_zero_eq]

end OMA.P_arxiv_2410_17681

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17681.main := by
  intro h
  apply D5.S3.Analytic.BesselRedheffer.AcostaBabbKernelRefutation.result
  intro α h0 h1 M x hx0 hx1
  rw [OMA.P_arxiv_2410_17681.K_eq]
  exact h α h0 h1 M x hx0 hx1
