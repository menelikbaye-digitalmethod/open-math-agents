import OMAStatements.S_mse_2285471
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Abel
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.Peel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Range
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Infix
import Mathlib.Data.List.TakeWhile
import Mathlib.InformationTheory.Coding.KraftMcMillan
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Computability.Primrec.List

/-!
# Prime binary prefixes of a halting probability

The argument uses Wiener–Ikehara prime asymptotics, an upper-bound sieve, and a finite second-moment estimate. A sparse-prefix decoder transfers the resulting counts to an optimal prefix-free machine. Original code credits and license notices are retained with the corresponding sections.
-/

section

/-
The analytic input is the source of the merged lefttosolve2/open-math-agents
proof of OEIS A161961 through its theorem prime_count_asymptotic. Its original
attribution and Apache 2.0 license are reproduced here. The enclosing
namespace and module import have been adapted for use as a private helper.
-/

/-!
The analytic portion adapts the Wiener–Ikehara proof in PrimeNumberTheoremAnd,
by Alex Kontorovich and contributors, licensed under Apache-2.0.
The adaptation removes unused results and replaces project-specific attributes
and options with direct Lean arguments. The license appears at the end of this file.
https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/55270df807213fc3584523d09e0311d7dc073ff5
-/

namespace PrimePrefixPNT

theorem function_support_id {α : Type*} [Zero α] :
    Function.support (fun x : α ↦ x) = {0}ᶜ := by
  ext x
  simp

section Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

theorem contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
theorem tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

theorem ext_apply {f g : CS n E} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

theorem continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

theorem hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

theorem deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  apply CS.ext_apply
  intro x
  exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

theorem deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  apply CS.ext_apply
  intro v
  by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

theorem deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

theorem hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

theorem tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

theorem bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

theorem nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

theorem le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

theorem zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

theorem continuous (f : W1 n E) : Continuous f := f.smooth.continuous

theorem differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

theorem iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

theorem hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

theorem integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

theorem norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

theorem hf (f : W21) : Integrable f := f.integrable zero_le_two

theorem hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

theorem hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end Sobolev

section Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

end Fourier

section SmoothExistence

open MeasureTheory Set Real
open scoped ContDiff

theorem smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]

theorem SmoothExistence :
    ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
    ν.support ⊆ Icc (1 / 2) 2 ∧ ∫ x in Ici 0, ν x / x = 1 := by
  suffices h : ∃ (ν : ℝ → ℝ), (ContDiff ℝ ∞ ν) ∧ (∀ x, 0 ≤ ν x) ∧
      ν.support ⊆ Set.Icc (1 / 2) 2 ∧ 0 < ∫ x in Set.Ici 0, ν x / x by
    obtain ⟨ν, hν, hνnonneg, hνsupp, hνpos⟩ := h
    let c := (∫ x in Ici 0, ν x / x)
    use fun y ↦ ν y / c
    refine ⟨hν.div_const c, fun y ↦ div_nonneg (hνnonneg y) (le_of_lt hνpos), ?_, ?_⟩
    · rw [Function.support_div, Function.support_const (ne_of_lt hνpos).symm, inter_univ]
      convert hνsupp
    · simp only [div_right_comm _ c _, integral_div c, div_self <| ne_of_gt hνpos, c]
  have := smooth_urysohn_support_Ioo (a := 1 / 2) (b := 1) (c := 3 / 2) (d := 2)
    (by linarith) (by linarith)
  obtain ⟨ν, hνContDiff, _, hν0, hν1, hνSupport⟩ := this
  use ν, hνContDiff
  unfold indicator at hν0 hν1
  simp only [mem_Icc, Pi.one_apply, Pi.le_def, mem_Ioo] at hν0 hν1
  simp only [hνSupport, subset_def, mem_Ioo, mem_Icc, and_imp]
  split_ands
  · exact fun x ↦ le_trans (by simp [apply_ite]) (hν0 x)
  · exact fun y hy hy' ↦ ⟨by linarith, by linarith⟩
  · rw [integral_pos_iff_support_of_nonneg]
    · simp only [Function.support_div, measurableSet_Ici, Measure.restrict_apply',
        hνSupport, function_support_id]
      have : (Ioo (1 / 2 : ℝ) 2 ∩ {0}ᶜ ∩ Ici 0) = Ioo (1 / 2) 2 := by
        ext x
        simp only [one_div, mem_inter_iff, mem_Ioo, mem_compl_iff, mem_singleton_iff, mem_Ici]
        bound
      simp only [this, volume_Ioo, ENNReal.ofReal_pos, sub_pos, gt_iff_lt]
      linarith
    · simp_rw [Pi.le_def, Pi.zero_apply]
      intro y
      by_cases h : y ∈ Function.support ν
      · apply div_nonneg <| le_trans (by simp [apply_ite]) (hν0 y)
        rw [hνSupport, mem_Ioo] at h
        linarith [h.left]
      · simp only [Function.mem_support, ne_eq, not_not] at h
        simp [h]
    · have : (fun x ↦ ν x / x).support ⊆ Icc (1 / 2) 2 := by
        rw [Function.support_div, hνSupport]
        exact (inter_subset_left).trans Ioo_subset_Icc_self
      apply (integrableOn_iff_integrable_of_support_subset this).mp
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      apply hνContDiff.continuous.continuousOn.div continuousOn_id ?_
      simp only [mem_Icc, ne_eq, and_imp, id_eq]
      intros; linarith

end SmoothExistence

section WienerIkehara

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]

noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

theorem nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

theorem hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)

theorem first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

theorem first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

theorem first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

/-- Exchange the absolutely convergent Dirichlet series with the Fourier integral. -/
theorem first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp

theorem second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

theorem second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable

    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

theorem second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

theorem second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

/-- Compute the Fourier contribution of the pole at one. -/
theorem second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  dsimp [Real.fourierChar, Circle.exp]
  simp_rw [mul_smul_comm, ← smul_mul_assoc, integral_mul_const]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  congr 1
  conv =>
    lhs
    enter [2]
    ext a
    change cexp (↑(2 * π * -(t * (a / (2 * π)))) * I) * ↑(rexp (-a * (σ' - 1)))
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I + -↑u * (↑σ' - 1) = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx

theorem one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

theorem decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

theorem decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

theorem continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

theorem W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const c)).aestronglyMeasurable
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)

theorem continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

theorem limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

theorem cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

theorem neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

theorem cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
theorem neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

theorem nnabla_cast (u : ℝ → E) [Sub E] : nnabla u ∘ ((↑) : ℕ → ℝ) = nnabla (u ∘ (↑)) := by
  ext n ; simp [nnabla]

end nabla

theorem Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, Finset.sum_range_add, Finset.sum_range_one, add_comm 1] ; rfl

theorem Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

theorem summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

theorem summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

theorem summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

theorem summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

theorem summable_of_eventuallyEq {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

theorem summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  exact ⟨summable_of_eventuallyEq huv.symm, summable_of_eventuallyEq huv⟩

theorem BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

theorem BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

theorem summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

theorem bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

theorem dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

theorem exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

theorem summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

theorem tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

theorem isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

theorem isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

theorem log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

theorem isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

theorem log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

theorem bigO_add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

theorem bigO_sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

theorem log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (bigO_sq (log_isbigo_log_div hb)).trans ; simp_rw [add_comm a]
  refine bigO_add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

theorem log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

theorem nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

theorem nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

theorem nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (bigO_sq (log_add_div_isBigO_log 1 hb))
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

theorem nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

theorem log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

theorem nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) ((inv_le_inv₀ e2 e1).2 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, log_eventually_gt_atTop 0] with n hn hn'
  field_simp

theorem nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

theorem cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

/-- Use the Chebyshev bound and summation by parts to dominate the series
as the real part tends to one. -/
theorem limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    have h := (nnabla_bound C hx).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
    change (nnabla _ ∘ ((↑) : ℕ → ℝ)) =O[atTop] _ at h
    rw [nnabla_cast] at h
    exact h

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

theorem limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)

/-- Apply the Riemann–Lebesgue lemma at frequency −log(x)/(2π). -/
theorem limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    have hangle : 2 * π * -(t * (-Real.log x / (2 * π))) = Real.log x * t := by
      field_simp
    rw [hangle, ofReal_mul, mul_comm (f t)]
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

theorem limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm

theorem smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩

noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

theorem pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

theorem hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

theorem hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

theorem hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

theorem hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

theorem hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

theorem gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

theorem gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

theorem one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

theorem cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

theorem sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

theorem cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

theorem cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

theorem hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

theorem hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

theorem hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

theorem hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

theorem bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

theorem bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

theorem bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
theorem summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

theorem summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

theorem bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

theorem bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

theorem bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · exact ((continuous_FourierIntegral ψ).comp (continuous_id.div_const (2 * π))).norm.aestronglyMeasurable
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

theorem bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring

theorem limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

theorem limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'

theorem fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f

noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

theorem comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

theorem comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

theorem comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

theorem wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]

/-- Obtain the asymptotic against smooth test functions supported in the positive reals. -/
theorem wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4

theorem wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

theorem wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

theorem interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

theorem interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

theorem WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

theorem WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

theorem WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

theorem WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

theorem le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

theorem ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

theorem WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

theorem WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this

/-- Squeeze the mass on an interval by smooth minorants and majorants. -/
theorem WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith

theorem lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

theorem ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

theorem mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

theorem tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

theorem WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

theorem WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

theorem tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

theorem S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

theorem tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith

/-- Apply Wiener–Ikehara to the von Mangoldt Dirichlet series using its
continuous pole-subtracted extension from Mathlib. -/
theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, Set.mem_ofPred_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end WienerIkehara

section LogAsymptotics

open Filter Real

theorem tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end LogAsymptotics

section PrimeCounting

open ArithmeticFunction hiding log
open Nat hiding log
open _root_.Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

theorem equivalent_of_add_isLittleO' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (w - u) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← add_sub_cancel u w]
  exact huv.add_isLittleO hwu

theorem equivalent_of_add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact huv.sub_isLittleO hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_ofPred_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

theorem isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

/-- The contribution from proper prime powers is little-o of x. -/
theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine equivalent_of_add_isLittleO'' WeakPNT'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

/-- Use partial summation to recover the asymptotic for prime counts. -/
theorem prime_count_asymptotic :
    (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / Real.log x) := by
  have htheta : (fun x : ℝ ↦ θ x / Real.log x) ~[atTop] (fun x ↦ x / Real.log x) :=
    chebyshev_asymptotic.div (IsEquivalent.refl : Real.log ~[atTop] Real.log)
  apply equivalent_of_add_isLittleO' htheta
  refine Chebyshev.integral_theta_div_log_sq_isLittleO.congr' ?_ (by rfl)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  simp only [Pi.sub_apply, Chebyshev.primeCounting_eq_theta_div_log_add_integral hx,
    add_sub_cancel_left]

end PrimeCounting

end PrimePrefixPNT

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

end

section

open Filter Asymptotics
open scoped Topology
namespace PrimePrefix

/-- The normalized prime count at one dyadic endpoint. -/
theorem endpoint_limit
    (h : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / Real.log x))
    (a : ℕ) : Tendsto (fun k : ℕ => (Nat.primeCounting (a * 2^k) : ℝ) * k / 2^k)
      atTop (𝓝 ((a:ℝ) / Real.log 2)) := by
  by_cases hz : a = 0
  · subst a
    simp
  have ha : 0 < a := Nat.pos_of_ne_zero hz
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (zero_lt_one.trans hx).ne' (Real.log_pos hx).ne'
  let normalized (n : ℕ) : ℝ := (Nat.primeCounting n : ℝ) * Real.log n / n
  have hnorm : Tendsto normalized atTop (𝓝 1) := by
    have H := (isEquivalent_iff_tendsto_one hd).mp h
    simpa only [normalized, Function.comp_def, Pi.div_apply, Nat.floor_natCast, div_div_eq_mul_div]
      using H.comp (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  have hnat : Tendsto (fun k : ℕ => a * 2^k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    exact k.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ ha)
  have hscale : Tendsto (fun k : ℕ => Real.log a / k + Real.log 2) atTop (𝓝 (Real.log 2)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log a)).add_const (Real.log 2)
  have H := ((hnorm.comp hnat).mul_const (a:ℝ)).div hscale hlog.ne'
  simp only [one_mul] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hT : 0 < (2:ℝ)^k := by positivity
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha)
  have hpos : 0 < Real.log a / k + Real.log 2 := add_pos_of_nonneg_of_pos (div_nonneg hla hk'.le) hlog
  change normalized (a * 2^k) * a / (Real.log a / k + Real.log 2) = _
  simp only [normalized, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [Real.log_mul ha'.ne' hT.ne', Real.log_pow]
  field_simp [ha'.ne', hk'.ne', hT.ne', hpos.ne']

private theorem notPrime_endpoint (a k : ℕ) (hk : 2 ≤ k) : ¬ (a * 2^k).Prime := by
  have hpow : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
  intro hp
  rcases Nat.prime_mul_iff.mp hp with h|h
  · exact hpow.ne' h.2
  · exact Nat.Prime.not_prime_pow hk h.1

private theorem card_interval (a k : ℕ) (hk : 2 ≤ k) :
    (((Finset.Ico (a*2^k) ((a+1)*2^k)).filter Nat.Prime).card : ℝ) =
      Nat.primeCounting ((a+1)*2^k) - (Nat.primeCounting (a*2^k) : ℝ) := by
  have hlo := notPrime_endpoint a k hk
  have hhi := notPrime_endpoint (a+1) k hk
  have hab : a*2^k ≤ (a+1)*2^k := Nat.mul_le_mul_right _ (by omega)
  have hset : (Finset.Ico (a*2^k) ((a+1)*2^k)).filter Nat.Prime =
      Nat.primesLE ((a+1)*2^k) \ Nat.primesLE (a*2^k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨hle,hlt⟩,hp⟩
      refine ⟨⟨hlt.le,hp⟩, fun h => hlo ?_⟩
      exact le_antisymm h.1 hle ▸ hp
    · rintro ⟨⟨hle,hp⟩,hn⟩
      have hlt : a*2^k < p := lt_of_not_ge (fun h => hn ⟨h,hp⟩)
      exact ⟨⟨hlt.le, lt_of_le_of_ne hle (fun h => hhi (h ▸ hp))⟩,hp⟩
  rw [hset, Finset.card_sdiff_of_subset (Nat.primesLE_mono hab), Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, Nat.cast_sub (Nat.monotone_primeCounting hab)]

/-- Every fixed binary cylinder has a uniform eventual prime-prefix lower bound. -/
theorem eventual_prime_prefix_lower
    (h : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / Real.log x))
    (r a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (1/8:ℝ) / (r+k+1) ≤
      (((Finset.Ico (a * 2^k) ((a+1) * 2^k)).filter Nat.Prime).card : ℝ) / 2^k := by
  have hlim : Tendsto (fun k : ℕ =>
      (((Finset.Ico (a*2^k) ((a+1)*2^k)).filter Nat.Prime).card : ℝ) * k / 2^k)
      atTop (𝓝 (1 / Real.log 2)) := by
    have H := (endpoint_limit h (a+1)).sub (endpoint_limit h a)
    rw [Nat.cast_add, Nat.cast_one, ← sub_div, add_sub_cancel_left] at H
    apply H.congr'
    filter_upwards [eventually_ge_atTop (2:ℕ)] with k hk
    rw [card_interval a k hk]
    ring
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hval : (1/8:ℝ) < 1 / Real.log 2 := (lt_div_iff₀ hlog).mpr (by linarith)
  filter_upwards [hlim.eventually_const_lt hval, eventually_gt_atTop (0:ℕ)] with k hk hkpos
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hkpos
  have hd : 0 < (r:ℝ)+k+1 := by positivity
  let C : ℝ := ((Finset.Ico (a*2^k) ((a+1)*2^k)).filter Nat.Prime).card
  have hC : 0 ≤ C / 2^k := by dsimp [C]; positivity
  change (1/8:ℝ) < C * k / 2^k at hk
  change _ ≤ C / 2^k
  apply (div_le_iff₀ hd).mpr
  have step : C * k / 2^k = (C / 2^k) * k := by ring
  rw [step] at hk
  exact hk.le.trans (mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) r]) hC)

/-- Translation by the left endpoint identifies offsets with the half-open interval. -/
theorem card_prime_offsets (m t : ℕ) :
    ((Finset.range t).filter (fun i => Nat.Prime (m+i))).card =
    ((Finset.Ico m (m+t)).filter Nat.Prime).card := by
  refine Finset.card_bij (fun i _ => m+i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    exact ⟨⟨by omega, by omega⟩, hi.2⟩
  · intro i _ j _ hij
    exact Nat.add_left_cancel hij
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp
    have eq : m + (p-m) = p := by omega
    refine ⟨p-m, ?_, eq⟩
    simp only [Finset.mem_filter, Finset.mem_range, eq]
    exact ⟨by omega, hp.2⟩

theorem eventual_prime_extensions_lower
    (h : (fun x : ℝ ↦ (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x ↦ x / Real.log x))
    (r a : ℕ) : ∀ᶠ k : ℕ in atTop, (1/8:ℝ) / (r+k+1) ≤
      (((Finset.range (2^k)).filter (fun i => Nat.Prime (a*2^k+i))).card : ℝ) / 2^k := by
  filter_upwards [eventual_prime_prefix_lower h r a] with k hk
  simpa only [card_prime_offsets, Nat.add_mul, one_mul] using hk

end PrimePrefix

end

section

/- The uniform translated interval sieve is the already-merged proof by PanPapag,
   open-math-agents PR 2550 (upstream source blob c712fb20acdde9f54f8e7f8ac7742b265650ddf2).
   The original credits and Apache-2.0 notices are retained below. -/

/-!
The interval sieve is Arend Mellendijk's formalization from PrimeNumberTheoremAnd,
commit 55270df80721 (Apache 2.0), as adapted by Marcus Buffett in project PR 2155.
The fourth-power logarithm estimate is from Steven Enamakel's PR 2137.
We apply the sieve to the primes in a translated interval for step H1 of PR 2090.
-/

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module aux_results
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.omega

open Nat ArithmeticFunction Finset

namespace Aux
theorem sum_over_dvd_ite {α : Type _} [Ring α] {P : ℕ} (hP : P ≠ 0) {n : ℕ} (hn : n ∣ P)
    {f : ℕ → α} : ∑ d ∈ n.divisors, f d = ∑ d ∈ P.divisors, if d ∣ n then f d else 0 :=
  by
  rw [←Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd hP hn]

theorem moebius_inv_dvd_lower_bound (l m : ℕ) (hm : Squarefree m) :
    (∑ d ∈ m.divisors, if l ∣ d then (μ d:ℤ) else 0) = if l = m then (μ l:ℤ) else 0 := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  revert hm
  revert m
  apply (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq_on
    {n | Squarefree n} (fun _ _ => Squarefree.squarefree_of_dvd)).mpr
  intro m hm_pos hm
  rw [sum_divisorsAntidiagonal' (f:= fun x y => μ x • if l=y then μ l else 0)]
  by_cases hl : l ∣ m
  · rw [if_pos hl, sum_eq_single l]
    · have hmul : m / l * l = m := Nat.div_mul_cancel hl
      rw [if_pos rfl, smul_eq_mul, ←isMultiplicative_moebius.map_mul_of_coprime,
        hmul]

      apply coprime_of_squarefree_mul; rw [hmul]; exact hm
    · intro d _ hdl; rw [if_neg hdl.symm, smul_zero]
    · intro h; rw[mem_divisors] at h; exfalso; exact h ⟨hl, (Nat.ne_of_lt hm_pos).symm⟩
  · rw [if_neg hl, sum_eq_zero]; intro d hd
    rw [if_neg, smul_zero]
    by_contra h; rw [←h] at hd; exact hl (dvd_of_mem_divisors hd)

theorem moebius_inv_dvd_lower_bound' {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then μ d else 0) = if l = m then μ l else 0 := by
  rw [←moebius_inv_dvd_lower_bound _ _ (Squarefree.squarefree_of_dvd hm hP),
    sum_over_dvd_ite hP.ne_zero hm]
  simp_rw[ite_and, ←sum_filter, filter_comm]

theorem moebius_inv_dvd_lower_bound_real {P : ℕ} (hP : Squarefree P) (l m : ℕ) (hm : m ∣ P) :
    (∑ d ∈ P.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) =
      if l = m then (μ l : ℝ) else 0 := by
  norm_cast
  apply moebius_inv_dvd_lower_bound' hP l m hm

theorem inv_sub_antitoneOn_gt
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c : R) :
    AntitoneOn (fun x:R ↦ (x-c)⁻¹) (Set.Ioi c) := by
  refine antitoneOn_iff_forall_lt.mpr ?_
  intro a ha b hb hab
  rw [Set.mem_Ioi] at ha hb
  gcongr

theorem inv_sub_antitoneOn_Icc
    {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b c : R) (ha : c < a) :
    AntitoneOn (fun x ↦ (x-c)⁻¹) (Set.Icc a b) := by
  by_cases hab : a ≤ b
  · exact inv_sub_antitoneOn_gt c |>.mono <| (Set.Icc_subset_Ioi_iff hab).mpr ha
  · simp [hab, Set.Subsingleton.antitoneOn]

theorem inv_antitoneOn_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    AntitoneOn (fun x:R ↦ x⁻¹) (Set.Ioi 0) := by
  convert inv_sub_antitoneOn_gt (R:=R) 0; ring

theorem inv_antitoneOn_Icc {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (a b : R) (ha : 0 < a) :
    AntitoneOn (fun x ↦ x⁻¹) (Set.Icc a b) := by
  convert inv_sub_antitoneOn_Icc a b 0 ha; ring

theorem log_add_one_le_sum_inv (n : ℕ) :
    Real.log ↑(n+1) ≤ ∑ d ∈ Finset.Icc 1 n, (d:ℝ)⁻¹ := by
  calc _ = ∫ x in (1)..↑(n+1), x⁻¹ := ?_
       _ = ∫ x in (1:ℕ)..↑(n+1), x⁻¹ := ?_
       _ ≤ _ := ?_
  · rw[integral_inv (by simp[(show ¬ (1:ℝ) ≤ 0 by norm_num)] )]; congr; ring
  · congr; norm_num
  · apply AntitoneOn.integral_le_sum_Ico (by norm_num)
    apply inv_antitoneOn_Icc
    norm_num

theorem log_le_sum_inv (y : ℝ) (hy : 1 ≤ y) :
    Real.log y ≤ ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ := by
  calc _ ≤ Real.log ↑(Nat.floor y + 1) := ?_
       _ ≤ _ := ?_
  · gcongr
    apply (le_ceil y).trans
    norm_cast
    exact ceil_le_floor_add_one y
  · apply log_add_one_le_sum_inv

theorem sum_inv_le_log (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Finset.Icc 1 n, (d : ℝ)⁻¹ ≤ 1 + Real.log ↑n :=
  by
  rw [← Finset.sum_erase_add (Icc 1 n) _ (by simp [hn] : 1 ∈ Icc 1 n), add_comm]
  gcongr
  · norm_num
  simp only [Icc_erase_left]
  calc
    ∑ d ∈ Ico 2 (n + 1), (d : ℝ)⁻¹ = ∑ d ∈ Ico 2 (n + 1), (↑(d + 1) - 1)⁻¹ := ?_
    _ ≤ ∫ x in (2).. ↑(n + 1), (x - 1)⁻¹  := ?_
    _ = Real.log ↑n := ?_
  · congr; norm_num;
  · apply @AntitoneOn.sum_le_integral_Ico 2 (n + 1) fun x : ℝ => (x - 1)⁻¹
    · linarith [hn]
    apply inv_sub_antitoneOn_Icc; norm_num
  rw [intervalIntegral.integral_comp_sub_right _ 1, integral_inv]
  · norm_num
  norm_num; simp[hn, show (0:ℝ) < 1 by norm_num]

theorem sum_inv_le_log_real (y : ℝ) (hy : 1 ≤ y) :
    ∑ d ∈ Finset.Icc 1 (⌊y⌋₊), (d:ℝ)⁻¹ ≤ 1 + Real.log y := by
  trans (1 + Real.log (⌊y⌋₊))
  · apply sum_inv_le_log (⌊y⌋₊)
    apply le_floor; norm_cast
  gcongr
  · norm_cast; apply Nat.lt_of_succ_le; apply le_floor; norm_cast
  · apply floor_le; linarith

theorem sum_pow_cardDistinctFactors_div_self_le_log_pow {P k : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if d ≤ x then (k:ℝ) ^ (ω d) / (d : ℝ) else (0 : ℝ))
    ≤ (1 + Real.log x) ^ k := by
  have hx_pos : 0 < x := by
    linarith
  calc
    _ = ∑ d ∈ P.divisors,
          ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
            if ∏ i, a i = d ∧ d ∣ P then if ↑d ≤ x then (d : ℝ)⁻¹ else 0 else 0 := ?_
    _ = ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ∏ i, a i ∣ P then if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 else 0 := ?_
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          if ↑(∏ i, a i) ≤ x then ∏ i, (a i : ℝ)⁻¹ else 0 := ?_ 
    _ ≤ ∑ a ∈ Fintype.piFinset fun _i : Fin k => P.divisors,
          ∏ i, if ↑(a i) ≤ x then (a i : ℝ)⁻¹ else 0 := ?_
    _ = ∏ _i : Fin k, ∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0 := by rw [prod_univ_sum]
    _ = (∑ d ∈ P.divisors, if ↑d ≤ x then (d : ℝ)⁻¹ else 0) ^ k := by
      rw [prod_const, Finset.card_fin]
    _ ≤ (1 + Real.log x) ^ k := ?_

  · apply sum_congr rfl; intro d hd
    rw [mem_divisors] at hd
    simp_rw [ite_and];
    rw [← sum_filter, Finset.sum_const, ← finMulAntidiag_eq_piFinset_divisors_filter hd.1 hd.2,
      card_finMulAntidiag_of_squarefree <| hP.squarefree_of_dvd hd.1, if_pos hd.1]
    simp only [div_eq_mul_inv, nsmul_eq_mul, cast_pow, mul_ite, mul_zero]
  · rw [sum_comm]; apply sum_congr rfl; intro a _; rw [sum_eq_single (∏ i, a i)]
    · apply if_ctx_congr _ _ (fun _ => rfl)
      · rw [Iff.comm, iff_and_self]; exact fun _ => rfl
      · intro; rw [cast_prod, ← prod_inv_distrib]
    · exact fun d _ hd_ne ↦ if_neg fun h => hd_ne.symm h.1
    · exact fun h ↦ if_neg fun h' => h (mem_divisors.mpr ⟨h'.2, hP.ne_zero⟩)
  · apply sum_le_sum; intro a _
    by_cases h : (∏ i, a i ∣ P)
    · rw [if_pos h]
    rw [if_neg h]
    split_ifs with h'
    · apply prod_nonneg; intro i _; norm_num
    · rfl
  · apply sum_le_sum; intro a ha
    split_ifs with h
    · gcongr with i hi
      rw [if_pos]
      apply le_trans _ h
      norm_cast
      rw [←prod_erase_mul (a:=i) (h:= hi)]
      apply Nat.le_mul_of_pos_left
      rw [Fintype.mem_piFinset] at ha
      apply prod_pos; intro j _; apply pos_of_mem_divisors (ha j)
    · apply prod_nonneg; intro j _
      split_ifs
      · norm_num
      · rfl
  · rw [←sum_filter]
    gcongr
    trans (∑ d ∈ Icc 1 (floor x), (d:ℝ)⁻¹)
    · apply sum_le_sum_of_subset_of_nonneg
      · intro d; rw[mem_filter, mem_Icc]
        intro hd
        constructor
        · rw [Nat.succ_le_iff]; exact pos_of_mem_divisors hd.1
        · rw [le_floor_iff hx_pos.le]
          exact hd.2
      · norm_num
    apply sum_inv_le_log_real
    linarith

theorem sum_pow_cardDistinctFactors_le_self_mul_log_pow {P h : ℕ} (x : ℝ) (hx : 1 ≤ x)
    (hP : Squarefree P) :
    (∑ d ∈ P.divisors, if ↑d ≤ x then (h : ℝ) ^ ω d else (0 : ℝ)) ≤
      x * (1 + Real.log x) ^ h := by
  trans (∑ d ∈ P.divisors, x * if ↑d ≤ x then (h : ℝ) ^ ω d / d else (0 : ℝ))
  · simp_rw [mul_ite, mul_zero, ←sum_filter]
    gcongr with i hi
    rw [div_eq_mul_inv, mul_comm _ (i:ℝ)⁻¹, ←mul_assoc]
    trans (1*(h:ℝ)^ω i)
    · rw [one_mul]
    gcongr
    rw [mem_filter] at hi
    rw [←div_eq_mul_inv]
    apply one_le_div (by norm_cast; apply Nat.pos_of_mem_divisors hi.1) |>.mpr hi.2
  rw [←mul_sum];
  gcongr
  apply sum_pow_cardDistinctFactors_div_self_le_log_pow x hx hP

end Aux
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module sieve
-/
section
noncomputable section

open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius

open Finset Real Nat Aux BoundingSieve

namespace SelbergSieve

variable (s : BoundingSieve)

abbrev selbergTerms := BoundingSieve.selbergTerms (s := s)

theorem selbergTerms_apply (d : ℕ) :
    (SelbergSieve.selbergTerms s) d = s.nu d * ∏ p ∈ d.primeFactors, 1/(1 - s.nu p) := by
  simpa only [selbergTerms, one_div] using BoundingSieve.selbergTerms_apply (s := s) d
section UpperBoundSieve

structure UpperBoundSieve where mk ::
  μPlus : ℕ → ℝ
  hμPlus : IsUpperMoebius μPlus

instance ubToμPlus : CoeFun UpperBoundSieve fun _ => ℕ → ℝ where coe ub := ub.μPlus

end UpperBoundSieve

section SieveLemmas

theorem selbergTerms_pos (l : ℕ) (hl : l ∣ s.prodPrimes) : 0 < (SelbergSieve.selbergTerms s) l := by
  exact BoundingSieve.selbergTerms_pos hl
theorem selbergTerms_mult : ArithmeticFunction.IsMultiplicative (SelbergSieve.selbergTerms s) := by
  exact BoundingSieve.selbergTerms_isMultiplicative
theorem conv_selbergTerms_eq_selbergTerms_mul_nu {d : ℕ} (hd : d ∣ s.prodPrimes) :
    (∑ l ∈ divisors s.prodPrimes, if l ∣ d then (SelbergSieve.selbergTerms s) l else 0) = (SelbergSieve.selbergTerms s) d * (s.nu d)⁻¹ := by
  exact BoundingSieve.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hd
theorem siftedSum_le_mainSum_errSum_of_UpperBoundSieve (μPlus : UpperBoundSieve) :
    siftedSum (s := s) ≤ s.totalMass * mainSum (s := s) μPlus + errSum (s := s) μPlus := by
  apply siftedSum_le_mainSum_errSum_of_upperMoebius _ μPlus.hμPlus

end SieveLemmas

section LambdaSquared

private theorem lambdaSquared_eq_zero_of_support_wlog {w : ℕ → ℝ} {y : ℝ}
    (hw : ∀ (d : ℕ), ¬d ^ 2 ≤ y → w d = 0)
    {d : ℕ} (hd : ¬↑d ≤ y) (d1 : ℕ) (d2 : ℕ) (h : d = Nat.lcm d1 d2) (hle : d1 ≤ d2) :
    w d1 * w d2 = 0 := by
  rw [hw d2, mul_zero]
  by_contra hyp; apply hd
  apply le_trans _ hyp
  norm_cast
  calc _ ≤ (d1.lcm d2) := by rw [h]
      _ ≤ (d1*d2) := Nat.div_le_self _ _
      _ ≤ _       := ?_
  · rw [sq]; gcongr

theorem lambdaSquared_eq_zero_of_support (w : ℕ → ℝ) (y : ℝ)
    (hw : ∀ d : ℕ, ¬d ^ 2 ≤ y → w d = 0) (d : ℕ) (hd : ¬d ≤ y) :
    lambdaSquared w d = 0 := by
  dsimp only [lambdaSquared]
  by_cases hy : 0 ≤ y
  swap
  · push Not at hd hy
    have : ∀ d' : ℕ, w d' = 0 := by
      intro d'; apply hw
      have : (0:ℝ) ≤ (d') ^ 2 := by norm_num
      linarith
    apply sum_eq_zero; intro d1 _
    apply sum_eq_zero; intro d2 _
    rw [this d1, this d2]
    simp only [mul_zero, ite_self]
  apply sum_eq_zero; intro d1 _
  apply sum_eq_zero; intro d2 _
  split_ifs with h
  swap
  · rfl
  rcases Nat.le_or_le d1 d2 with hle | hle
  · apply lambdaSquared_eq_zero_of_support_wlog hw hd d1 d2 h hle
  · rw [mul_comm]
    apply lambdaSquared_eq_zero_of_support_wlog hw hd d2 d1
      (Nat.lcm_comm d1 d2 ▸ h) hle

theorem lambdaSquared_mainSum_eq_diag_quad_form (w : ℕ → ℝ) :
    mainSum (s := s) (lambdaSquared w) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms s) l * (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * w d else 0) ^ 2 :=
  by simpa only [selbergTerms, one_div] using BoundingSieve.mainSum_lambdaSquared_eq_sum_mul_sum_sq (s := s) w
end LambdaSquared

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk

! This file was ported from Lean 3 source module selberg
-/
section
noncomputable section

open scoped BigOperators Classical SelbergSieve ArithmeticFunction.Moebius ArithmeticFunction.omega

open Finset Real Nat SelbergSieve.UpperBoundSieve ArithmeticFunction SelbergSieve BoundingSieve

namespace SelbergSieve

variable (s : SelbergSieve)

@[simp]
def selbergBoundingSum : ℝ :=
  ∑ l ∈ divisors s.prodPrimes, if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0

theorem selbergBoundingSum_pos :
    0 < (SelbergSieve.selbergBoundingSum s) := by
  dsimp only [selbergBoundingSum]
  rw [← sum_filter]
  apply sum_pos;
  · intro l hl
    rw [mem_filter, mem_divisors] at hl
    · apply selbergTerms_pos _ _ (hl.1.1)
  · simp_rw [Finset.Nonempty, mem_filter]; use 1
    constructor
    · apply one_mem_divisors.mpr prodPrimes_ne_zero
    rw [cast_one, one_pow]
    exact s.one_le_level

theorem selbergBoundingSum_ne_zero : (SelbergSieve.selbergBoundingSum s) ≠ 0 := by
  apply _root_.ne_of_gt
  exact s.selbergBoundingSum_pos

theorem selbergBoundingSum_nonneg : 0 ≤ (SelbergSieve.selbergBoundingSum s) := _root_.le_of_lt s.selbergBoundingSum_pos

def selbergWeights : ℕ → ℝ := fun d =>
  if d ∣ s.prodPrimes then
    (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d * (SelbergSieve.selbergBoundingSum s)⁻¹ *
      ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
  else 0

theorem selbergWeights_eq_zero_of_not_dvd {d : ℕ} (hd : ¬ d ∣ s.prodPrimes) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  rw [selbergWeights, if_neg hd]

theorem selbergWeights_eq_zero (d : ℕ) (hd : ¬d ^ 2 ≤ s.level) :
    (SelbergSieve.selbergWeights s) d = 0 := by
  dsimp only [selbergWeights]
  split_ifs with h
  · rw [mul_eq_zero_of_right _]
    apply Finset.sum_eq_zero
    refine fun m hm => if_neg ?_
    intro hyp
    have : (d^2:ℝ) ≤ (d*m)^2 := by
      norm_cast;
      refine Nat.pow_le_pow_left ?h 2
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mem_divisors hm)
    linarith [hyp.1]
  · rfl

theorem selbergWeights_mul_mu_nonneg (d : ℕ) (hdP : d ∣ s.prodPrimes) :
    0 ≤ (SelbergSieve.selbergWeights s) d * μ d := by
  dsimp only [selbergWeights]
  rw [if_pos hdP, mul_assoc]
  trans ((μ d :ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (SelbergSieve.selbergBoundingSum s)⁻¹ * ∑ m ∈ divisors s.prodPrimes,
          if (d * m) ^ 2 ≤ s.level ∧ Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0)
  swap
  · apply le_of_eq; ring
  refine mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · apply sq_nonneg
  · rw [inv_nonneg]
    exact le_of_lt <| nu_pos_of_dvd_prodPrimes hdP
  · exact le_of_lt <| selbergTerms_pos _ d hdP
  · exact s.selbergBoundingSum_nonneg
  apply sum_nonneg; intro m hm
  split_ifs with h
  · exact le_of_lt <| selbergTerms_pos _ m (dvd_of_mem_divisors hm)
  · rfl

theorem sum_mul_subst (k n : ℕ) {f : ℕ → ℝ} (h : ∀ l, l ∣ n → ¬ k ∣ l → f l = 0) :
      ∑ l ∈ n.divisors, f l
    = ∑ m ∈ n.divisors, if k*m ∣ n then f (k*m) else 0 := by
  by_cases hn: n = 0
  · simp [hn]
  by_cases hkn : k ∣ n
  swap
  · rw [sum_eq_zero, sum_eq_zero]
    · rintro m _
      rw [if_neg]
      rintro h
      apply hkn
      exact (Nat.dvd_mul_right k m).trans h
    · intro l hl; apply h l (dvd_of_mem_divisors hl)
      apply fun hkl => hkn <| hkl.trans (dvd_of_mem_divisors hl)
  trans (∑ l ∈ n.divisors, ∑ m ∈ n.divisors, if l=k*m then f l else 0)
  · rw [sum_congr rfl]; intro l hl
    by_cases hkl : k ∣ l
    swap
    · rw [h l (dvd_of_mem_divisors hl) hkl, sum_eq_zero];
      intro m _; rw [ite_id]
    rw [sum_eq_single (l/k)]
    · rw[if_pos]; rw [Nat.mul_div_cancel' hkl]
    · intro m _ hmlk
      apply if_neg; revert hmlk; contrapose!; intro hlkm
      rw [hlkm, mul_comm, Nat.mul_div_cancel];
      apply Nat.pos_of_dvd_of_pos hkn (Nat.pos_of_ne_zero hn)
    · contrapose!; intro _
      rw [mem_divisors]
      exact ⟨Trans.trans (Nat.div_dvd_of_dvd hkl) (dvd_of_mem_divisors hl), hn⟩
  · rw [sum_comm, sum_congr rfl]; intro m _
    split_ifs with hdvd
    · rw [sum_ite_eq_of_mem']
      simp only [mem_divisors, hdvd, ne_eq, hn, not_false_eq_true, and_self]
    · apply sum_eq_zero; intro l hl
      apply if_neg;
      rintro rfl
      simp only [mem_divisors, ne_eq] at hl
      exact hdvd hl.1

theorem selbergWeights_eq_dvds_sum (d : ℕ) :
    s.nu d * (SelbergSieve.selbergWeights s) d =
      (SelbergSieve.selbergBoundingSum s)⁻¹ * μ d *
        ∑ l ∈ divisors s.prodPrimes, if d ∣ l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0 := by
  by_cases h_dvd : d ∣ s.prodPrimes
  swap
  · dsimp only [selbergWeights]; rw [if_neg h_dvd]
    rw [sum_eq_zero]
    · ring
    intro l hl; rw [mem_divisors] at hl
    rw [if_neg]; push Not; intro h
    exfalso; exact h_dvd (dvd_trans h hl.left)
  dsimp only [selbergWeights]
  rw [if_pos h_dvd]
  repeat rw [mul_sum]
  
  apply symm
  rw [sum_mul_subst d s.prodPrimes]
  · apply sum_congr rfl
    intro m hm
    rw [mul_ite_zero, ←ite_and, mul_ite_zero, mul_ite_zero]
    apply if_ctx_congr _ _ fun _ => rfl
    · rw [coprime_comm]
      constructor
      · intro h
        push_cast at h
        exact ⟨h.2.2, coprime_of_squarefree_mul
          <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree⟩
      · intro h
        push_cast
        exact ⟨ Coprime.mul_dvd_of_dvd_of_dvd h.2 h_dvd (dvd_of_mem_divisors hm),
          Nat.dvd_mul_right d m, h.1⟩
    · intro h
      trans ((s.nu d)⁻¹ * (s.nu d) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * μ d / (SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) m)
      · rw [inv_mul_cancel₀ (nu_ne_zero h_dvd),
          (selbergTerms_mult _).map_mul_of_coprime <| coprime_comm.mp h.2]
        ring
      ring
  · intro l _ hdl
    rw [if_neg, mul_zero]
    push Not; intro h; contradiction

theorem selbergWeights_diagonalisation (l : ℕ) (hl : l ∈ divisors s.prodPrimes) :
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
      if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
  calc
    (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) =
        ∑ d ∈ divisors s.prodPrimes, ∑ k ∈ divisors s.prodPrimes,
          if l ∣ d ∧ d ∣ k ∧ k ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ) else 0 := by
      apply sum_congr rfl; intro d _
      rw [selbergWeights_eq_dvds_sum, ← boole_mul, mul_sum, mul_sum]
      apply sum_congr rfl; intro k _
      rw [mul_ite_zero, ite_zero_mul_ite_zero]
      apply if_ctx_congr Iff.rfl _ (fun _ => rfl);
      intro _; ring
    _ = ∑ k ∈ divisors s.prodPrimes, if k ^ 2 ≤ s.level then
            (∑ d ∈ divisors s.prodPrimes, if l ∣ d ∧ d ∣ k then (μ d:ℝ) else 0) * (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * (SelbergSieve.selbergBoundingSum s)⁻¹
          else 0 := by
      rw [sum_comm]; apply sum_congr rfl; intro k _
      apply symm
      rw [← boole_mul, sum_mul, sum_mul, mul_sum, sum_congr rfl]
      intro d _
      rw [ite_zero_mul, ite_zero_mul, ite_zero_mul, one_mul, ←ite_and]
      apply if_ctx_congr _ _ (fun _ => rfl)
      · tauto
      intro _; ring
    _ = if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0 := by
      rw [← sum_ite_eq_of_mem' (divisors s.prodPrimes) l (fun _ => if l^2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * μ l * (SelbergSieve.selbergBoundingSum s)⁻¹ else 0) hl]
      apply sum_congr rfl; intro k hk
      rw [Aux.moebius_inv_dvd_lower_bound_real s.prodPrimes_squarefree l _ (dvd_of_mem_divisors hk),
        ←ite_and, ite_zero_mul, ite_zero_mul, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · rw [and_comm, eq_comm]; apply and_congr_right
        intro heq; rw [heq]
      · intro h; rw [h.1]; ring

def selbergMuPlus : ℕ → ℝ :=
  lambdaSquared (SelbergSieve.selbergWeights s)

theorem weight_one_of_selberg : (SelbergSieve.selbergWeights s) 1 = 1 := by
  dsimp only [selbergWeights]
  rw [if_pos (one_dvd s.prodPrimes), s.nu_mult.left, (selbergTerms_mult _).map_one]
  simp only [inv_one, mul_one, isUnit_one, IsUnit.squarefree, moebius_apply_of_squarefree,
    cardFactors_one, _root_.pow_zero, Int.cast_one, selbergBoundingSum, one_mul,
    coprime_one_right_eq_true, and_true, cast_one]
  rw [inv_mul_cancel₀]
  convert! s.selbergBoundingSum_ne_zero

theorem selbergμPlus_eq_zero (d : ℕ) (hd : ¬d ≤ s.level) : (SelbergSieve.selbergMuPlus s) d = 0 := by
  apply lambdaSquared_eq_zero_of_support _ s.level _ d hd
  apply s.selbergWeights_eq_zero

def selbergUbSieve : UpperBoundSieve :=
  ⟨(SelbergSieve.selbergMuPlus s), BoundingSieve.upperMoebius_lambdaSquared (SelbergSieve.selbergWeights s) (s.weight_one_of_selberg)⟩

theorem mainSum_eq_diag_quad_form :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) =
      ∑ l ∈ divisors s.prodPrimes,
        1 / (SelbergSieve.selbergTerms (s.toBoundingSieve)) l *
          (∑ d ∈ divisors s.prodPrimes, if l ∣ d then s.nu d * (SelbergSieve.selbergWeights s) d else 0) ^ 2 :=
  by apply lambdaSquared_mainSum_eq_diag_quad_form

theorem selberg_bound_simple_mainSum :
    mainSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) = (SelbergSieve.selbergBoundingSum s)⁻¹ := by
  rw [mainSum_eq_diag_quad_form]
  trans (∑ l ∈ divisors s.prodPrimes, (if l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2 else 0))
  · apply sum_congr rfl; intro l hl
    rw [s.selbergWeights_diagonalisation l hl, ite_pow, zero_pow two_ne_zero, mul_ite_zero]
    apply if_congr Iff.rfl _ rfl
    trans (1/(SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (SelbergSieve.selbergTerms (s.toBoundingSieve)) l * (μ l:ℝ)^2  * ((SelbergSieve.selbergBoundingSum s)⁻¹) ^ 2)
    · ring
    norm_cast; rw [moebius_sq_eq_one_of_squarefree <| squarefree_of_mem_divisors_prodPrimes hl]
    rw [one_div_mul_cancel <| _root_.ne_of_gt <| selbergTerms_pos _ l <| dvd_of_mem_divisors hl]
    ring
  conv => {lhs; congr; {skip}; {ext i; rw [← ite_zero_mul]}}
  dsimp only [selbergBoundingSum]
  rw [←sum_mul, sq, ←mul_assoc, mul_inv_cancel₀]
  · ring
  · apply _root_.ne_of_gt; apply selbergBoundingSum_pos

theorem eq_gcd_mul_of_dvd_of_coprime {k d m : ℕ} (hkd : k ∣ d) (hmd : Coprime m d) (hk : k ≠ 0) :
    k = d.gcd (k*m) := by
  obtain ⟨r, hr⟩ := hkd
  have hrdvd : r ∣ d := by use k; rw [mul_comm]; exact hr
  apply symm; rw [hr, Nat.gcd_mul_left, mul_eq_left₀ hk, Nat.gcd_comm]
  apply Coprime.coprime_dvd_right hrdvd hmd

private theorem _helper {k m d : ℕ} (hkd : k ∣ d) (hk : k ∈ divisors s.prodPrimes) (hm : m ∈ divisors s.prodPrimes) :
    k * m ∣ s.prodPrimes ∧ k = Nat.gcd d (k * m) ∧ (k * m) ^ 2 ≤ s.level ↔
    (k * m) ^ 2 ≤ s.level ∧ Coprime m d := by
  constructor
  · intro h
    constructor
    · exact h.2.2
    · obtain ⟨r, hr⟩ := hkd
      rw [hr, Nat.gcd_mul_left, eq_comm, mul_eq_left₀ (by rintro rfl; simp at hk ⊢)] at h
      rw [hr, coprime_comm]; apply Coprime.mul_left
      · apply coprime_of_squarefree_mul <| Squarefree.squarefree_of_dvd h.1 s.prodPrimes_squarefree
      · exact h.2.1
  · intro h
    constructor
    · apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
      · rw [coprime_comm]; exact Coprime.coprime_dvd_right hkd h.2
      · exact dvd_of_mem_divisors hk
      · exact dvd_of_mem_divisors hm
    constructor
    · exact eq_gcd_mul_of_dvd_of_coprime hkd h.2 (by rintro rfl; simp at hk ⊢)
    · exact h.1

theorem selbergBoundingSum_ge {d : ℕ} (hdP : d ∣ s.prodPrimes) :
    (SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
  calc
  _ = (∑ k ∈ divisors s.prodPrimes, ∑ l ∈ divisors s.prodPrimes, if k = d.gcd l ∧ l ^ 2 ≤ s.level then (SelbergSieve.selbergTerms (s.toBoundingSieve)) l else 0) := by
    dsimp only [selbergBoundingSum]
    rw [sum_comm, sum_congr rfl]; intro l _
    simp_rw [ite_and]
    rw [sum_ite_eq_of_mem']
    · rw [mem_divisors]
      exact ⟨(Nat.gcd_dvd_left d l).trans (hdP), prodPrimes_ne_zero⟩
  _ = (∑ k ∈ divisors s.prodPrimes,
          if k ∣ d then
            (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (k * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0) := by
    apply sum_congr rfl; intro k hk
    rw [mul_sum]
    split_ifs with hkd
    swap
    · rw [sum_eq_zero]; intro l _
      rw [if_neg]
      push Not; intro h; exfalso
      rw [h] at hkd
      exact hkd <| Nat.gcd_dvd_left d l
    rw [sum_mul_subst k s.prodPrimes, sum_congr rfl]
    · intro m hm
      rw [mul_ite_zero, ← ite_and]
      apply if_ctx_congr _ _ fun _ => rfl
      · exact_mod_cast s._helper hkd hk hm
      · intro h
        apply (selbergTerms_mult _).map_mul_of_coprime
        rw [gcd_comm]; apply h.2.coprime_dvd_right hkd
    · intro l _ hkl; apply if_neg
      push Not; intro h; exfalso
      rw [h] at hkl; exact hkl (Nat.gcd_dvd_right d l)
  _ ≥ (∑ k ∈ divisors s.prodPrimes, if k ∣ d
          then (SelbergSieve.selbergTerms (s.toBoundingSieve)) k * ∑ m ∈ divisors s.prodPrimes, if (d * m) ^ 2 ≤ s.level ∧ m.Coprime d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0
          else 0 ) := by
    apply sum_le_sum; intro k _
    split_ifs with hkd
    swap
    · rfl
    apply mul_le_mul le_rfl _ _ (le_of_lt <| selbergTerms_pos _ k <| hkd.trans hdP)
    · apply sum_le_sum; intro m hm
      split_ifs with h h' h'
      · rfl
      · exfalso; apply h'
        refine ⟨?_, h.2⟩
        · trans ((d*m)^2:ℝ)
          · norm_cast; gcongr
            refine Nat.le_of_dvd ?_ hkd
            apply Nat.pos_of_ne_zero; apply ne_zero_of_dvd_ne_zero prodPrimes_ne_zero hdP
          exact h.1
      · refine le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
      · rfl
    apply sum_nonneg; intro m hm
    split_ifs
    · apply le_of_lt <| selbergTerms_pos _ m <| dvd_of_mem_divisors hm
    · rfl
  _ = _ := by
    conv => enter [1, 2, k]; rw [← ite_zero_mul]
    rw [←sum_mul, conv_selbergTerms_eq_selbergTerms_mul_nu _ hdP]
    trans ((SelbergSieve.selbergBoundingSum s) * (SelbergSieve.selbergBoundingSum s)⁻¹ * (μ d:ℝ)^2 * (s.nu d)⁻¹ * (SelbergSieve.selbergTerms (s.toBoundingSieve)) d * (∑ m ∈ divisors s.prodPrimes, if (d*m) ^ 2 ≤ s.level ∧
      Coprime m d then (SelbergSieve.selbergTerms (s.toBoundingSieve)) m else 0))
    · rw [mul_inv_cancel₀, ←Int.cast_pow, moebius_sq_eq_one_of_squarefree]
      · ring
      · exact Squarefree.squarefree_of_dvd hdP s.prodPrimes_squarefree
      · exact _root_.ne_of_gt <| s.selbergBoundingSum_pos
    dsimp only [selbergWeights]; rw [if_pos hdP]
    ring

theorem selberg_bound_weights (d : ℕ) : |(SelbergSieve.selbergWeights s) d| ≤ 1 := by
  by_cases hdP : d ∣ s.prodPrimes
  swap
  · rw [s.selbergWeights_eq_zero_of_not_dvd hdP]; simp only [zero_le_one, abs_zero]
  have : 1*(SelbergSieve.selbergBoundingSum s) ≥ (SelbergSieve.selbergWeights s) d * ↑(μ d) * (SelbergSieve.selbergBoundingSum s) := by
    rw[one_mul]
    exact s.selbergBoundingSum_ge hdP
  replace this : (SelbergSieve.selbergWeights s) d * μ d ≤ 1 := by
    apply le_of_mul_le_mul_of_pos_right this (s.selbergBoundingSum_pos)
  convert this using 1
  rw [← abs_of_nonneg <| s.selbergWeights_mul_mu_nonneg d hdP,
    abs_mul, ←Int.cast_abs, abs_moebius_eq_one_of_squarefree <|
    (s.prodPrimes_squarefree.squarefree_of_dvd hdP), Int.cast_one, mul_one]

theorem selberg_bound_muPlus (n : ℕ) (hn : n ∈ divisors s.prodPrimes) :
    |(SelbergSieve.selbergMuPlus s) n| ≤ (3:ℝ) ^ ω n := by
  let f : ℕ → ℕ → ℝ := fun x z : ℕ => if n = x.lcm z then 1 else 0
  dsimp only [selbergMuPlus, lambdaSquared]
  calc
    |∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| ≤
        ∑ d1 ∈ n.divisors, |∑ d2 ∈ n.divisors, if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, |if n = d1.lcm d2 then (SelbergSieve.selbergWeights s) d1 * (SelbergSieve.selbergWeights s) d2 else 0| := ?_
    _ ≤ ∑ d1 ∈ n.divisors, ∑ d2 ∈ n.divisors, f d1 d2 := ?_
    _ = (n.divisors ×ˢ n.divisors).sum fun p => f p.fst p.snd := ?_
    _ = Finset.card ((n.divisors ×ˢ n.divisors).filter fun p : ℕ × ℕ => n = p.fst.lcm p.snd) := ?_
    _ = (3:ℕ) ^ ω n := ?_
    _ = (3:ℝ) ^ ω n := ?_
  · apply abs_sum_le_sum_abs
  · gcongr; apply abs_sum_le_sum_abs
  · gcongr with d1 _ d2
    rw [apply_ite abs, abs_zero, abs_mul]
    simp only [f]
    by_cases h : n = d1.lcm d2
    · rw [if_pos h, if_pos h]
      apply mul_le_one₀ (s.selberg_bound_weights d1) (abs_nonneg <| (SelbergSieve.selbergWeights s) d2)
        (s.selberg_bound_weights d2)
    rw [if_neg h, if_neg h]
  · rw [← Finset.sum_product']
  · rw [← sum_filter, Finset.sum_const, smul_one_eq_cast]
  · norm_cast
    simp [← card_pair_lcm_eq (squarefree_of_mem_divisors_prodPrimes hn), eq_comm]
  norm_num

theorem selberg_bound_simple_errSum :
    errSum (s := s.toBoundingSieve) (SelbergSieve.selbergMuPlus s) ≤
      ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  dsimp only [errSum]
  gcongr with d hd
  split_ifs with h
  · apply mul_le_mul _ le_rfl (abs_nonneg <| (BoundingSieve.rem (s := s.toBoundingSieve)) d) (pow_nonneg _ <| ω d)
    · apply s.selberg_bound_muPlus d hd
    · norm_num
  · rw [s.selbergμPlus_eq_zero d h, abs_zero, zero_mul]

theorem selberg_bound_simple :
    siftedSum (s := s.toBoundingSieve) ≤
      s.totalMass / (SelbergSieve.selbergBoundingSum s) +
        ∑ d ∈ divisors s.prodPrimes, if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |(BoundingSieve.rem (s := s.toBoundingSieve)) d| else 0 := by
  let μPlus := s.selbergUbSieve
  calc
    siftedSum ≤ s.totalMass * mainSum μPlus + errSum μPlus :=
      siftedSum_le_mainSum_errSum_of_UpperBoundSieve _ μPlus
    _ ≤ _ := ?_
  gcongr
  · erw [s.selberg_bound_simple_mainSum, div_eq_mul_inv]
  · apply s.selberg_bound_simple_errSum

end SelbergSieve
end
end

/-
Copyright (c) 2023 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/
section
open scoped Nat ArithmeticFunction BigOperators Classical ArithmeticFunction.zeta
  ArithmeticFunction.omega
open BoundingSieve SelbergSieve

noncomputable section
namespace Sieve

theorem prodDistinctPrimes_squarefree (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  refine Iff.mpr Nat.squarefree_iff_prime_squarefree ?_
  intro p hp; by_contra h_dvd
  by_cases hps : p ∈ s
  · rw [←Finset.mul_prod_erase (a:=p) (h := hps), mul_dvd_mul_iff_left (Nat.Prime.ne_zero hp)]
      at h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd h_dvd
    rw [Finset.mem_erase] at hq
    exact hq.1.1 <| symm <| (Nat.prime_dvd_prime_iff_eq hp (h q hq.1.2)).mp hq.2
  · have : p ∣ ∏ p ∈ s, p := Trans.trans (dvd_mul_right p p) h_dvd
    obtain ⟨q, hq⟩ := hp.prime.exists_mem_finset_dvd this
    have heq : p = q := by
      rw [←Nat.prime_dvd_prime_iff_eq hp (h q hq.1)]
      exact hq.2
    rw [heq] at hps; exact hps hq.1

theorem primorial_squarefree (n : ℕ) : Squarefree (primorial n) := by
  apply prodDistinctPrimes_squarefree
  simp_rw [Finset.mem_filter];
  exact fun _ h => h.2

theorem prime_dvd_primorial_iff (n p : ℕ) (hp : p.Prime) :
    p ∣ primorial n ↔ p ≤ n := by
  unfold primorial
  constructor
  · intro h
    obtain ⟨q, hq⟩ : ∃ i, i ∈ Finset.filter Nat.Prime (Finset.range (n + 1)) ∧ p ∣ i :=
      hp.prime.exists_mem_finset_dvd h
    rw [Finset.mem_filter, Finset.mem_range] at hq
    rw [prime_dvd_prime_iff_eq (Nat.Prime.prime hp) (Nat.Prime.prime hq.1.2)] at hq
    rw [hq.2]
    exact Nat.lt_succ_iff.mp hq.1.1
  · intro h
    apply Finset.dvd_prod_of_mem
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_iff.mpr h, hp⟩

theorem siftedSum_eq (s : SelbergSieve) (hw : ∀ i ∈ s.support, s.weights i = 1) (z : ℝ)
    (hz : 1 ≤ z) (hP : s.prodPrimes = primorial (Nat.floor z)) :
    siftedSum (s := s.toBoundingSieve) =
    (s.support.filter (fun d => ∀ p:ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  dsimp only [siftedSum]
  rw [Finset.card_eq_sum_ones, ←Finset.sum_filter, Nat.cast_sum]
  apply Finset.sum_congr
  · rw [hP]
    ext d; constructor
    · intro hd
      rw [Finset.mem_filter] at *
      constructor
      · exact hd.1
      · intro p hpp hpy
        rw [←Nat.Prime.coprime_iff_not_dvd hpp]
        apply Nat.Coprime.coprime_dvd_left _ hd.2
        rw [prime_dvd_primorial_iff _ _ hpp]
        apply Nat.le_floor hpy
    · intro h
      rw [Finset.mem_filter] at *
      constructor
      · exact h.1
      refine Nat.coprime_of_dvd ?_
      intro p hp
      erw [prime_dvd_primorial_iff _ _ hp]
      intro hpy
      apply h.2 p hp
      trans ↑(Nat.floor z)
      · norm_cast
      · apply Nat.floor_le
        linarith only [hz]
  simp_rw [Nat.cast_one]
  intro x hx
  simp only [Finset.mem_filter] at hx
  apply hw x hx.1

def CompletelyMultiplicative (f : ArithmeticFunction ℝ) : Prop :=
  f 1 = 1 ∧ ∀ a b, f (a*b) = f a * f b

namespace CompletelyMultiplicative
open ArithmeticFunction
theorem zeta : CompletelyMultiplicative ζ := by
  unfold CompletelyMultiplicative
  simp_rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, one_ne_zero, ite_false,
    mul_eq_zero, Nat.cast_ite, Nat.cast_one, CharP.cast_eq_zero, mul_ite, mul_zero, mul_one,
    true_and, ← ite_or, or_comm, implies_true]

theorem id : CompletelyMultiplicative ArithmeticFunction.id := by
    constructor <;> simp

theorem pmul (f g : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pmul f g) := by
  constructor
  · rw [pmul_apply, hf.1, hg.1, mul_one]
  intro a b
  simp_rw [pmul_apply, hf.2, hg.2]; ring

theorem pdiv {f g : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f)
    (hg : CompletelyMultiplicative g) :
    CompletelyMultiplicative (ArithmeticFunction.pdiv f g) := by
  constructor
  · rw [pdiv_apply, hf.1, hg.1, div_one]
  intro a b
  simp_rw [pdiv_apply, hf.2, hg.2]; ring

theorem isMultiplicative {f : ArithmeticFunction ℝ} (hf : CompletelyMultiplicative f) :
    ArithmeticFunction.IsMultiplicative f :=
  ⟨hf.1, fun _ => hf.2 _ _⟩

theorem apply_pow (f : ArithmeticFunction ℝ) (hf : CompletelyMultiplicative f) (a n : ℕ) :
    f (a^n) = f a ^ n := by
  induction n with
  | zero => simp_rw [pow_zero, hf.1]
  | succ n' ih => simp_rw [pow_succ, hf.2, ih]

end CompletelyMultiplicative

theorem prod_factors_one_div_compMult_ge (M : ℕ) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (hf_nonneg : ∀ n, 0 ≤ f n) (d : ℕ) (hd : Squarefree d)
    (hf_size : ∀ n, n.Prime → n ∣ d → f n < 1) :
    f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n) := by
  calc f d * ∏ p ∈ d.primeFactors, 1 / (1 - f p)
    = ∏ p ∈ d.primeFactors, f p / (1 - f p)                 := by
        conv => { lhs; congr; rw [←Nat.prod_primeFactors_of_squarefree hd] }
        rw [hf.isMultiplicative.map_prod_of_subset_primeFactors _ _ subset_rfl,
          ←Finset.prod_mul_distrib]
        simp_rw[one_div, div_eq_mul_inv]
  _ ≥ ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, (f p)^n  := by
    gcongr with p hp
    · exact fun p _ => Finset.sum_nonneg fun n _ => pow_nonneg (hf_nonneg p) n
    rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
    rw [← Finset.Ico_add_one_right_eq_Icc, geom_sum_Ico,
      ← mul_div_mul_left (c := (-1 : ℝ)) (f p ^ (M + 1) - f p ^ 1)]
    · gcongr
      · apply hf_nonneg
      · linarith [hf_size p hp.1 hp.2]
      · rw [pow_one]
        have : 0 ≤ f p ^ (M + 1) := by
          apply pow_nonneg
          apply hf_nonneg
        linarith only [this]
      · linarith only
    · norm_num
    · apply ne_of_lt <| hf_size p hp.1 hp.2
    · apply Nat.succ_le_iff.mpr (Nat.succ_pos _)

  _ = ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)  := by
     simp_rw [hf.apply_pow]

theorem prod_factors_sum_pow_compMult (M : ℕ) (hM : M ≠ 0) (f : ArithmeticFunction ℝ)
    (hf : CompletelyMultiplicative f) (d : ℕ) (hd : Squarefree d) :
    ∏ p ∈ d.primeFactors, ∑ n ∈ Finset.Icc 1 M, f (p^n)
    = ∑ m ∈ (d^M).divisors.filter (d ∣ ·), f m := by
  rw [Finset.prod_sum]
  let i : (a:_) → (ha : a ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M) → ℕ :=
    fun a _ => ∏ p ∈ d.primeFactors.attach, p.1 ^ (a p p.2)
  have hfact_i : ∀ a ha,
      ∀ p , Nat.factorization (i a ha) p = if hp : p ∈ d.primeFactors then a p hp else 0 := by
    intro a ha p
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp, Nat.factorization_prod, Finset.sum_apply',
        Finset.sum_eq_single ⟨p, hp⟩, Nat.factorization_pow, Finsupp.smul_apply,
        Nat.Prime.factorization_self (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp)]
      · ring
      · intro q _ hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_zero]; right
        apply Nat.factorization_eq_zero_of_not_dvd
        rw [Nat.Prime.dvd_iff_eq, ← exists_eq_subtype_mk_iff]
        · push Not
          exact fun _ => hq
        · exact Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp q.2
        · exact (Nat.prime_of_mem_primeFactorsList <| List.mem_toFinset.mp hp).ne_one
      · intro h
        exfalso
        exact h (Finset.mem_attach _ _)
      · exact fun q _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
          (List.mem_toFinset.mp q.2)))
    · rw [dif_neg hp]
      by_cases hpp : p.Prime
      swap
      · apply Nat.factorization_eq_zero_of_not_prime _ hpp
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hp_dvd
      obtain ⟨⟨q, hq⟩, _, hp_dvd_pow⟩ := Prime.exists_mem_finset_dvd hpp.prime hp_dvd
      apply hp
      rw [Nat.mem_primeFactors]
      constructor
      · exact hpp
      refine ⟨?_, hd.ne_zero⟩
      trans q
      · apply Nat.Prime.dvd_of_dvd_pow hpp hp_dvd_pow
      · apply Nat.dvd_of_mem_primeFactorsList <| List.mem_toFinset.mp hq

  have hi_ne_zero : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ≠ 0 := by
    intro a ha
    erw [Finset.prod_ne_zero_iff]
    exact fun p _ => pow_ne_zero _ (ne_of_gt (Nat.pos_of_mem_primeFactorsList
      (List.mem_toFinset.mp p.property)))
  have hi : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      i a ha ∈ (d^M).divisors.filter (d ∣ ·) := by
    intro a ha
    rw [Finset.mem_filter, Nat.mem_divisors, ←Nat.factorization_le_iff_dvd hd.ne_zero
      (hi_ne_zero a ha),← Nat.factorization_le_iff_dvd (hi_ne_zero a ha) (pow_ne_zero _ hd.ne_zero)]
    constructor; constructor
    · rw [Finsupp.le_iff]; intro p _
      rw [hfact_i a ha]
      by_cases hp : p ∈ d.primeFactors
      · rw [dif_pos hp]
        rw [Nat.factorization_pow, Finsupp.smul_apply]
        simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
        trans (M • 1)
        · norm_num
          exact (ha p hp).2
        · gcongr
          rw [Nat.mem_primeFactors_of_ne_zero hd.ne_zero] at hp
          rw [←Nat.Prime.dvd_iff_one_le_factorization hp.1 hd.ne_zero]
          exact hp.2
      · rw [dif_neg hp]; norm_num
    · apply pow_ne_zero _ hd.ne_zero
    · rw [Finsupp.le_iff]; intro p hp
      rw [Nat.support_factorization] at hp
      rw [hfact_i a ha]
      rw [dif_pos hp]
      trans 1
      · exact hd.natFactorization_le_one p
      simp_rw [Finset.mem_pi, Finset.mem_Icc] at ha
      exact (ha p hp).1

  have h : ∀ (a : _) (ha : a ∈ Finset.pi d.primeFactors fun _p => Finset.Icc 1 M),
      ∏ p ∈ d.primeFactors.attach, f (p.1 ^ (a p p.2)) = f (i a ha) := by
    intro a ha
    apply symm
    apply hf.isMultiplicative.map_prod
    intro x _ y _ hxy
    simp_rw [Finset.mem_pi, Finset.mem_Icc, Nat.succ_le_iff] at ha
    apply (Nat.coprime_pow_left_iff (ha x x.2).1 ..).mpr
    apply (Nat.coprime_pow_right_iff (ha y y.2).1 ..).mpr
    have hxp := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp x.2)
    rw [Nat.Prime.coprime_iff_not_dvd hxp]
    rw [Nat.prime_dvd_prime_iff_eq hxp <| Nat.prime_of_mem_primeFactorsList
      (List.mem_toFinset.mp y.2)]
    exact fun hc => hxy (Subtype.ext hc)

  have i_inj : ∀ a ha b hb, i a ha = i b hb → a = b := by
    intro a ha b hb hiab
    apply_fun Nat.factorization at hiab
    ext p hp
    obtain hiabp := DFunLike.ext_iff.mp hiab p
    rw [hfact_i a ha, hfact_i b hb, dif_pos hp, dif_pos hp] at hiabp
    exact hiabp

  have i_surj : ∀ (b : ℕ), b ∈ (d^M).divisors.filter (d ∣ ·) → ∃ a ha, i a ha = b := by
    intro b hb
    have h : (fun p _ => b.factorization p) ∈ Finset.pi d.primeFactors fun p => Finset.Icc 1 M := by
      rw [Finset.mem_pi]; intro p hp
      rw [Finset.mem_Icc]
      rw [Finset.mem_filter] at hb
      have hb_ne_zero : b ≠ 0 := ne_of_gt <| Nat.pos_of_mem_divisors hb.1
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      constructor
      · rw [←Nat.Prime.dvd_iff_one_le_factorization hpp hb_ne_zero]
        · exact Trans.trans (Nat.dvd_of_mem_primeFactors hp) hb.2
      · rw [Nat.mem_divisors] at hb
        trans Nat.factorization (d^M) p
        · exact (Nat.factorization_le_iff_dvd hb_ne_zero hb.left.right).mpr hb.left.left p
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have : d.factorization p ≤ 1 := by
          apply hd.natFactorization_le_one
        exact (mul_le_iff_le_one_right (Nat.pos_of_ne_zero hM)).mpr this
    use (fun p _ => Nat.factorization b p)
    use h
    apply Nat.eq_of_factorization_eq
    · apply hi_ne_zero _ h
    · exact ne_of_gt <| Nat.pos_of_mem_divisors (Finset.mem_filter.mp hb).1
    intro p
    rw [hfact_i (fun p _ => (Nat.factorization b) p) h p]
    rw [Finset.mem_filter, Nat.mem_divisors] at hb
    by_cases hp : p ∈ d.primeFactors
    · rw [dif_pos hp]
    · rw [dif_neg hp, eq_comm, Nat.factorization_eq_zero_iff, ←or_assoc]
      rw [Nat.mem_primeFactors] at hp
      left
      push Not at hp
      by_cases hpp : p.Prime
      · right; intro h
        apply absurd (hp hpp)
        push Not
        exact ⟨hpp.dvd_of_dvd_pow (h.trans hb.1.1), hd.ne_zero⟩
      · left; exact hpp

  exact Finset.sum_bij i hi i_inj i_surj h

theorem prod_primes_dvd_of_dvd (P : ℕ) {s : Finset ℕ} (h : ∀ p ∈ s, p ∣ P) (h' : ∀ p ∈ s, p.Prime) :
    ∏ p ∈ s, p ∣ P := by
  simp_rw [Nat.prime_iff] at h'
  apply Finset.prod_primes_dvd _ h' h

theorem sqrt_le_self (x : ℝ) (hx : 1 ≤ x) : Real.sqrt x ≤ x := by
  refine Iff.mpr Real.sqrt_le_iff ?_
  constructor
  · linarith
  refine le_self_pow₀ hx ?right.h
  norm_num

theorem Nat.squarefree_dvd_pow (a b N : ℕ) (ha : Squarefree a) (hab : a ∣ b ^ N) : a ∣ b := by
  by_cases hN : N=0
  · rw [hN, pow_zero, Nat.dvd_one] at hab
    rw [hab]; simp
  rw [Squarefree.dvd_pow_iff_dvd ha hN] at hab
  exact hab

theorem selbergBoundingSum_ge_sum_div (s : SelbergSieve) (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)
  (hnu : CompletelyMultiplicative s.nu) (hnu_nonneg : ∀ n, 0 ≤ s.nu n) (hnu_lt : ∀ p, p.Prime → p ∣ s.prodPrimes → s.nu p < 1):
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m := by
  unfold selbergBoundingSum
  calc ∑ l ∈ s.prodPrimes.divisors, (if l ^ 2 ≤ s.level then selbergTerms _ l else 0)
     ≥ ∑ l ∈ s.prodPrimes.divisors.filter (fun (l:ℕ) => l^2 ≤ s.level),
        ∑ m ∈ (l^(Nat.floor s.level)).divisors.filter (l ∣ ·), s.nu m         := ?_
   _ ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), s.nu m           := ?_
  · rw [←Finset.sum_filter]; apply Finset.sum_le_sum; intro l hl
    rw [Finset.mem_filter, Nat.mem_divisors] at hl
    have hlsq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1 s.prodPrimes_squarefree
    trans (∏ p ∈ l.primeFactors, ∑ n ∈ Finset.Icc 1 (Nat.floor s.level), s.nu (p^n))
    · rw [prod_factors_sum_pow_compMult (Nat.floor s.level) _ s.nu]
      · exact hnu
      · exact hlsq
      · rw [ne_eq, Nat.floor_eq_zero, not_lt]
        exact s.one_le_level
    rw [selbergTerms_apply _ l]
    apply prod_factors_one_div_compMult_ge _ _ hnu _ _ hlsq
    · intro p hpp hpl
      apply hnu_lt p hpp (Trans.trans hpl hl.1.1)
    · exact hnu_nonneg

  rw [←Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hnu_nonneg _)
    intro m hm
    have hprod_pos : 0 < (∏ p ∈ m.primeFactors, p) := by
      apply Finset.prod_pos;
      intro p hp; exact Nat.pos_of_mem_primeFactorsList <| List.mem_toFinset.mp hp
    have hprod_ne_zero :  (∏ p ∈ m.primeFactors, p) ^ ⌊s.level⌋₊ ≠ 0 := by
      apply pow_ne_zero; apply ne_of_gt; apply hprod_pos
    rw [Finset.mem_biUnion]; simp_rw [Finset.mem_filter, Nat.mem_divisors]
    rw [Finset.mem_Icc, Nat.le_floor_iff] at hm
    · have hm_ne_zero : m ≠ 0 := by
        exact ne_of_gt <| Nat.succ_le_iff.mp hm.1
      use ∏ p ∈ m.primeFactors, p
      constructor; constructor; constructor
      · apply prod_primes_dvd_of_dvd <;> intro p hp
        · apply hP p <| Nat.prime_of_mem_primeFactors hp
          trans (m:ℝ)
          · exact_mod_cast Nat.le_of_mem_primeFactors hp
          trans (Real.sqrt s.level)
          · exact hm.2
          apply sqrt_le_self s.level s.one_le_level
        exact Nat.prime_of_mem_primeFactors hp
      · exact prodPrimes_ne_zero
      · rw [←Real.sqrt_le_sqrt_iff (by linarith only [s.one_le_level]), Real.sqrt_sq]
        · trans (m:ℝ)
          · norm_cast; apply Nat.le_of_dvd (Nat.succ_le_iff.mp hm.1)
            exact Nat.prod_primeFactors_dvd m
          exact hm.2
        apply le_of_lt; norm_cast
      constructor; constructor
      · rw [←Nat.factorization_le_iff_dvd _ hprod_ne_zero, Nat.factorization_pow]
        · intro p
          have hy_mul_prod_nonneg : 0 ≤ ⌊s.level⌋₊ * (Nat.factorization (∏ p ∈ m.primeFactors, p)) p := by
            apply mul_nonneg
            · apply Nat.le_floor; norm_cast; linarith only [s.one_le_level]
            · norm_num
          trans (Nat.factorization m) p * 1
          · rw [mul_one]
          rw [Finsupp.smul_apply, smul_eq_mul]
          by_cases hpp : p.Prime
          swap
          · rw [Nat.factorization_eq_zero_of_not_prime _ hpp, zero_mul]; exact hy_mul_prod_nonneg
          by_cases hpdvd : p ∣ m
          swap
          · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd, zero_mul]; exact hy_mul_prod_nonneg
          apply mul_le_mul
          · trans m
            · apply le_of_lt <| Nat.factorization_lt _ _
              apply hm_ne_zero
            apply Nat.le_floor
            refine le_trans hm.2 ?_
            apply sqrt_le_self _ s.one_le_level
          · rw [←Nat.Prime.pow_dvd_iff_le_factorization hpp <| ne_of_gt hprod_pos, pow_one]
            apply Finset.dvd_prod_of_mem
            rw [Nat.mem_primeFactors]
            exact ⟨hpp, hpdvd, hm_ne_zero⟩
          · norm_num
          · norm_num
        exact hm_ne_zero
      · exact hprod_ne_zero
      · exact Nat.prod_primeFactors_dvd m
    · apply Real.sqrt_nonneg
  · intro i hi j hj hij t hti htj x hx
    simp only [Finset.bot_eq_empty, Finset.notMem_empty]
    specialize hti hx
    specialize htj hx
    simp_rw [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at *
    have h : ∀ i j {n}, i ∣ s.prodPrimes → i ∣ x → x ∣ j ^ n → i ∣ j := by
      intro i j n hiP hix hij
      apply Nat.squarefree_dvd_pow i j n (squarefree_of_dvd_prodPrimes hiP)
      exact Trans.trans hix hij
    have hidvdj : i ∣ j := by
      apply h i j hi.1.1 hti.2 htj.1.1
    have hjdvdi : j ∣ i := by
      apply h j i hj.1.1 htj.2 hti.1.1
    exact hij <| Nat.dvd_antisymm hidvdj hjdvdi

theorem boundingSum_ge_sum (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes) :
    s.selbergBoundingSum ≥ ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ) := by
  trans ∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), (ζ : ArithmeticFunction ℝ).pdiv .id m
  · rw[←hnu]
    apply selbergBoundingSum_ge_sum_div
    · intro p hpp hple
      apply hP p hpp hple
    · rw[hnu]
      exact CompletelyMultiplicative.zeta.pdiv CompletelyMultiplicative.id
    · intro n
      rw[hnu]
      apply div_nonneg
      · by_cases h : n = 0 <;> simp[h]
      simp
    · intro p hpp _
      rw[hnu]
      simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
        ArithmeticFunction.zeta_apply, Nat.cast_ite, CharP.cast_eq_zero, Nat.cast_one,
        ArithmeticFunction.id_apply]
      rw [if_neg, one_div]
      · apply inv_lt_one_of_one_lt₀; norm_cast
        exact hpp.one_lt
      exact hpp.ne_zero
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Icc] at hm
  simp only [one_div, ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (show m ≠ 0 by omega), Nat.cast_one,
    ArithmeticFunction.id_apply];

theorem boundingSum_ge_log (s : SelbergSieve) (hnu : s.nu = (ζ : ArithmeticFunction ℝ).pdiv .id)
  (hP : ∀ p:ℕ, p.Prime → (p:ℝ) ≤ s.level → p ∣ s.prodPrimes)  :
    s.selbergBoundingSum ≥ Real.log (s.level) / 2 := by
  trans (∑ m ∈ Finset.Icc 1 (Nat.floor <| Real.sqrt s.level), 1 / (m:ℝ))
  · exact boundingSum_ge_sum s hnu hP
  trans (Real.log <| Real.sqrt s.level)
  · rw [ge_iff_le]; simp_rw[one_div]
    apply Aux.log_le_sum_inv (Real.sqrt s.level)
    rw [Real.le_sqrt] <;> linarith[s.one_le_level]
  · apply ge_of_eq
    refine Real.log_sqrt ?h.hx
    linarith[s.one_le_level]

open ArithmeticFunction

theorem rem_sum_le_of_const (s : SelbergSieve) (C : ℝ) (hrem : ∀ d > 0, |rem (s := s.toBoundingSieve) d| ≤ C) :
    ∑ d ∈ s.prodPrimes.divisors, (if (d : ℝ) ≤ s.level then (3:ℝ) ^ ω d * |rem (s := s.toBoundingSieve) d| else 0)
      ≤ C * s.level * (1+Real.log s.level)^3 := by
  rw [←Finset.sum_filter]
  trans (∑ d ∈  Finset.filter (fun d:ℕ => ↑d ≤ s.level) (s.prodPrimes.divisors),  3 ^ ω d * C )
  · gcongr with d hd
    rw [Finset.mem_filter, Nat.mem_divisors] at hd
    apply hrem d
    apply Nat.pos_of_ne_zero
    apply ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1
  rw [←Finset.sum_mul, mul_comm, mul_assoc]
  gcongr
  · linarith [abs_nonneg <| rem (s := s.toBoundingSieve) 1, hrem 1 (by norm_num)]
  rw [Finset.sum_filter]
  apply Aux.sum_pow_cardDistinctFactors_le_self_mul_log_pow (hx := s.one_le_level)
  apply prodPrimes_squarefree

end Sieve
end
end

/-
Copyright (c) 2024 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Arend Mellendijk
-/
section
open Sieve SelbergSieve BoundingSieve
open Filter Asymptotics
open scoped Nat ArithmeticFunction BigOperators ArithmeticFunction.zeta ArithmeticFunction.omega

noncomputable section
namespace BrunTitchmarsh

def primeInterSieve (x y z : ℝ) (hz : 1 ≤ z) : SelbergSieve where
  support := Finset.Icc (Nat.ceil x) (Nat.floor (x+y))
  prodPrimes := primorial (Nat.floor z)
  prodPrimes_squarefree := primorial_squarefree _
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := y
  nu := (ζ : ArithmeticFunction ℝ).pdiv .id
  nu_mult := by arith_mult
  nu_pos_of_prime := fun p hp _ ↦ by
    simp [if_neg hp.ne_zero, Nat.pos_of_ne_zero hp.ne_zero]
  nu_lt_one_of_prime := fun p hp _ ↦ by
    simp only [ArithmeticFunction.pdiv_apply, ArithmeticFunction.natCoe_apply,
      ArithmeticFunction.zeta_apply, hp.ne_zero, ↓reduceIte, Nat.cast_one,
      ArithmeticFunction.id_apply, one_div]
    apply inv_lt_one_of_one_lt₀
    exact_mod_cast hp.one_lt
  level := z
  one_le_level := hz

variable (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 1 ≤ z)

open Classical in
theorem siftedSum_eq_card :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) =
      ((Finset.Icc (Nat.ceil x) (Nat.floor (x+y))).filter
        (fun d ↦ ∀ p : ℕ, p.Prime → p ≤ z → ¬p ∣ d)).card := by
  apply Sieve.siftedSum_eq
  · exact fun _ _ ↦ rfl
  · exact hz
  · rfl

section Remainder

theorem Ioc_filter_dvd_eq (d a b : ℕ) (hd : d ≠ 0) :
  Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b) =
    Finset.image (fun x ↦ x * d) (Finset.Ioc (a / d) (b / d)) := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
  constructor
  · intro hn
    rcases hn with ⟨⟨han, hnb⟩, hd⟩
    refine ⟨n/d, ⟨Nat.div_lt_div_of_lt_of_dvd hd han,
      Nat.div_le_div_right (Nat.le_floor hnb)⟩, Nat.div_mul_cancel hd⟩
  · rintro ⟨r, ⟨ha, ha'⟩, rfl⟩
    refine ⟨⟨(Nat.div_lt_iff_lt_mul (by omega)).mp ha, Nat.mul_le_of_le_div d r b ha'⟩,
      Nat.dvd_mul_left d r⟩

theorem card_Ioc_filter_dvd (d a b : ℕ) (hd : d ≠ 0) :
    (Finset.filter (fun x ↦ d ∣ x) (Finset.Ioc a b)).card =
      b / d - a / d := by
  rw [Ioc_filter_dvd_eq _ _ _ hd, Finset.card_image_of_injective _ <| mul_left_injective₀ hd,
    Nat.card_Ioc]

include hx in
theorem multSum_eq (d : ℕ) (hd : d ≠ 0) :
    multSum (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) := by
  unfold multSum
  rw [primeInterSieve]
  simp only [Finset.sum_boole, Nat.cast_inj]
  trans ↑(Finset.Ioc (Nat.ceil x - 1) (Nat.floor (x+y)) |>.filter (d ∣ ·) |>.card)
  · rw [← Finset.Icc_add_one_left_eq_Ioc, Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr hx)]
  · rw [BrunTitchmarsh.card_Ioc_filter_dvd _ _ _ hd]

include hx in
theorem rem_eq (d : ℕ) (hd : d ≠ 0) :
    rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d =
      ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) - (↑d)⁻¹ * y := by
  unfold rem
  rw [multSum_eq x y z hx hz d hd]
  simp [primeInterSieve, if_neg hd]

theorem Nat.ceil_le_self_add_one (x : ℝ) (hx : 0 ≤ x) : Nat.ceil x ≤ x + 1 := by
  trans Nat.floor x + 1
  · exact_mod_cast Nat.ceil_le_floor_add_one x
  · gcongr
    exact Nat.floor_le hx

theorem floor_approx (x : ℝ) (hx : 0 ≤ x) :
    ∃ C, |C| ≤ 1 ∧ ↑((Nat.floor x)) = x + C := by
  use ↑(Nat.floor x) - x
  simp only [add_sub_cancel, and_true]
  rw [abs_le]
  refine ⟨by linarith [Nat.lt_floor_add_one x], by linarith [Nat.floor_le hx]⟩

theorem ceil_approx (x : ℝ) (hx : 0 ≤ x) : ∃ C, |C| ≤ 1 ∧ ↑((Nat.ceil x)) = x + C := by
  use ↑(Nat.ceil x) - x
  simp only [add_sub_cancel, and_true, abs_le]
  refine ⟨by linarith [Nat.le_ceil x], ?_⟩
  rw [tsub_le_iff_right, add_comm]
  exact Nat.ceil_le_self_add_one x hx

theorem nat_div_approx (a b : ℕ) : ∃ C, |C| ≤ 1 ∧ ↑(a/b) = (a/b : ℝ) + C := by
  rw [← Nat.floor_div_eq_div (K := ℝ)]
  exact floor_approx (a/b:ℝ) (by positivity)

theorem floor_div_approx (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    ∃ C, |C| ≤ 2 ∧ ↑((Nat.floor x)/d) = x / d + C := by
  by_cases hd : d = 0
  · simp [hd]
  · obtain ⟨C₁, hC₁_le, hC₁⟩ := nat_div_approx (Nat.floor x) d
    obtain ⟨C₂, hC₂_le, hC₂⟩ := floor_approx x hx
    rw [hC₁, hC₂]
    refine ⟨C₁ + C₂/d, ?_, by ring⟩
    have : |C₁ + C₂/d| ≤ |C₁| + |C₂/d| := abs_add_le C₁ (C₂ / ↑d)
    have : |C₂/d| ≤ |C₂| := by
      rw [abs_div]
      refine div_le_self (abs_nonneg C₂) ?_
      simp only [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith

include hx hy in
theorem abs_rem_le {d : ℕ} (hd : d ≠ 0) :
    |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| ≤ 5 := by
  rw [rem_eq _ _ _ hx hz _ hd]
  have hpush : ↑(⌊x + y⌋₊ / d - (⌈x⌉₊ - 1) / d) =
      (↑(⌊x + y⌋₊ / d) - ↑((⌈x⌉₊ - 1) / d) : ℝ) := by
    rw [Nat.cast_sub]
    gcongr
    rw [Nat.le_floor_iff, ← add_le_add_iff_right 1]
    · rw_mod_cast [Nat.sub_add_cancel (by simp [hx])]
      linarith [Nat.ceil_le_self_add_one x (le_of_lt hx)]
    linarith
  rw [hpush]
  obtain ⟨C₁, hC₁_le, hC₁⟩ := floor_div_approx (x + y) (by linarith) d
  obtain ⟨C₂, hC₂_le, hC₂⟩ := nat_div_approx (Nat.ceil x - 1) d
  obtain ⟨C₃, hC₃_le, hC₃⟩ := ceil_approx (x) (by linarith)
  rw [hC₁, hC₂, Nat.cast_sub, hC₃]
  · ring_nf
    rw [(by ring_nf : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + C₁ - C₂| = |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)|)]
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃ + (C₁ - C₂)| ≤
        |(↑d)⁻¹ - (↑d)⁻¹ * C₃| + |C₁ - C₂| := abs_add_le _ _
    have : |(↑d)⁻¹ - (↑d)⁻¹ * C₃| ≤
        |(↑d)⁻¹| + |(↑d)⁻¹ * C₃| := abs_sub _ _
    have : |C₁ - C₂| ≤ |C₁| + |C₂| := abs_sub _ _
    have : |(d:ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv, Nat.abs_cast]
      exact Nat.cast_inv_le_one _
    have : |(↑d)⁻¹ * C₃| ≤ |C₃| := by
      rw [inv_mul_eq_div, abs_div]
      refine div_le_self (abs_nonneg _) ?_
      rw [Nat.abs_cast, Nat.one_le_cast]
      omega
    linarith
  · simp [hx]

end Remainder

theorem boudingSum_ge : (primeInterSieve x y z hz).selbergBoundingSum ≥ Real.log z / 2 := by
  apply boundingSum_ge_log
  · exact rfl
  · intro p hpp hp
    erw [prime_dvd_primorial_iff]
    · exact Nat.le_floor hp
    · exact hpp

include hx hy in
theorem primeSieve_rem_sum_le :
    ∑ d ∈ (primeInterSieve x y z hz).prodPrimes.divisors,
        (if (d : ℝ) ≤ z then (3:ℝ) ^ ω d *
          |rem (s := toBoundingSieve (self := primeInterSieve x y z hz)) d| else 0)
      ≤ 5 * z * (1 + Real.log z) ^ 3 := by
  refine rem_sum_le_of_const (primeInterSieve x y z hz) 5 (fun d hd ↦ ?_)
  apply abs_rem_le _ _ _ <;> linarith

include hx hy in
theorem siftedSum_le (hz : 1 < z) :
    siftedSum (s := toBoundingSieve (self := primeInterSieve x y z (le_of_lt hz)))
      ≤ 2 * y / Real.log z + 5 * z * (1 + Real.log z) ^ 3 := by
  apply le_trans (SelbergSieve.selberg_bound_simple ..)
  calc _ ≤ y / (Real.log z / 2) + 5 * z * (1 + Real.log z) ^ 3 := ?_
       _ = _ := by ring
  gcongr
  · linarith [Real.log_pos hz]
  · rfl
  · exact boudingSum_ge _ _ _ _
  · exact primeSieve_rem_sum_le x y z hx hy _

end BrunTitchmarsh
end
end


namespace Erdos950Interval

lemma one_add_log_pow_four_le {t : ℝ} (ht : 1 ≤ t) :
    (1 + Real.log t) ^ 4 ≤ 6561 * Real.sqrt t := by
  have ht0 : 0 ≤ t := by linarith
  have h8 : Real.log t ≤ t ^ (1 / 8 : ℝ) / (1 / 8) := Real.log_le_rpow_div ht0 (by norm_num)
  have h1 : 1 ≤ t ^ (1 / 8 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hlog : 0 ≤ Real.log t := Real.log_nonneg ht
  have h9 : 1 + Real.log t ≤ 9 * t ^ (1 / 8 : ℝ) := by linarith
  have hpow : (t ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht0]
    norm_num
  calc (1 + Real.log t) ^ 4 ≤ (9 * t ^ (1 / 8 : ℝ)) ^ 4 := by
        gcongr
    _ = 6561 * Real.sqrt t := by rw [mul_pow, hpow]; norm_num

end Erdos950Interval

open Finset
open scoped Nat.Prime

namespace Erdos950Interval

/-- The primes in the window are either small, or they survive the interval sieve. -/
private lemma window_bound (x t : ℕ) (ht : 2 ≤ t) (z : ℝ) (hz : 1 < z) :
    (π x : ℝ) - π (x - t) ≤
      z + (2 * t / Real.log z + 5 * z * (1 + Real.log z) ^ 3) := by
  classical
  let a := x - t + 1
  let S := (Icc a (a+t)).filter fun d => ∀ p : ℕ, p.Prime → (p : ℝ) ≤ z → ¬ p ∣ d
  have ha : 0 < a := Nat.succ_pos _
  have hsieve := BrunTitchmarsh.siftedSum_le (a : ℝ) (t : ℝ) z
    (by exact_mod_cast ha) (by exact_mod_cast (show 0 < t by omega)) hz
  rw [BrunTitchmarsh.siftedSum_eq_card] at hsieve
  simp only [Nat.ceil_natCast, ← Nat.cast_add, Nat.floor_natCast] at hsieve
  have hsub : x.primesLE \ (x-t).primesLE ⊆ Icc 1 ⌊z⌋₊ ∪ S := by
    intro p hp
    obtain ⟨hpx, hnot⟩ := mem_sdiff.mp hp
    obtain ⟨hpx, hprime⟩ := Nat.mem_primesLE.mp hpx
    have hp0 : x-t < p := lt_of_not_ge fun h => hnot (Nat.mem_primesLE.mpr ⟨h,hprime⟩)
    by_cases hsmall : (p : ℝ) ≤ z
    · exact mem_union_left _ (mem_Icc.mpr ⟨hprime.one_lt.le, Nat.le_floor hsmall⟩)
    · apply mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩)
      · dsimp [a]
        omega
      · intro q hq hqz hqp
        have heq := (Nat.dvd_prime_two_le hprime hq.two_le).mp hqp
        exact hsmall (heq ▸ hqz)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (Nat.primesLE_mono (Nat.sub_le x t)),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
    Nat.card_Icc, Nat.add_sub_cancel] at hcard
  have hreal : (π x : ℝ) - π (x-t) ≤ (⌊z⌋₊ : ℝ) + S.card := by
    rw [← Nat.cast_sub (Nat.monotone_primeCounting (Nat.sub_le x t))]
    exact_mod_cast hcard
  exact hreal.trans (add_le_add (Nat.floor_le (by linarith)) hsieve)

private lemma absorb_error {t : ℝ} (ht : 1 < t) :
    let z := Real.sqrt t
    z + (2 * t / Real.log z + 5 * z * (1 + Real.log z)^3) ≤ 40000 * t / Real.log t := by
  dsimp only
  let z := Real.sqrt t
  have ht0 : 0 ≤ t := by linarith
  have hz : 1 < z := by simpa only [z, Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) ht
  have hz0 : 0 ≤ z := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have hzlog : Real.log z = Real.log t / 2 := Real.log_sqrt ht0
  have hlt : Real.log z ≤ Real.log t := by linarith
  have hpow : (1 + Real.log z)^3 ≤ (1 + Real.log t)^3 := by
    gcongr
    linarith [Real.log_pos hz]
  have hone : 1 ≤ (1 + Real.log t)^3 := one_le_pow₀ (by linarith)
  have hfour : (1 + Real.log t)^3 * Real.log t ≤ (1 + Real.log t)^4 := by
    rw [show (1 + Real.log t)^4 = (1 + Real.log t)^3 * (1 + Real.log t) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hprod := hfour.trans (one_add_log_pow_four_le ht.le)
  have hzz : z * z = t := Real.mul_self_sqrt ht0
  have herr : (z + 5*z*(1 + Real.log z)^3) * Real.log t ≤ 39366*t := by
    calc
      _ ≤ (6*z*(1 + Real.log t)^3) * Real.log t := by
        apply mul_le_mul_of_nonneg_right _ hlog.le
        linarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 5*z by positivity),
          mul_le_mul_of_nonneg_left hone hz0]
      _ = 6*z*((1 + Real.log t)^3 * Real.log t) := by ring
      _ ≤ 6*z*(6561*z) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 39366*t := by rw [← hzz]; ring
  change z + (2*t/Real.log z + 5*z*(1+Real.log z)^3) ≤ _
  have hmain : 2*t/Real.log z = 4*t/Real.log t := by rw [hzlog]; ring
  rw [hmain]
  have her := (le_div_iff₀ hlog).mpr herr
  linarith [show 4*t/Real.log t + 39366*t/Real.log t ≤ 40000*t/Real.log t by
    rw [← add_div]; apply div_le_div_of_nonneg_right _ hlog.le; linarith]

end Erdos950Interval

theorem OmegaPrimes.windowPrimeCount (x t : ℕ) (ht : 2 ≤ t) :
    (Nat.primeCounting x : ℝ) - Nat.primeCounting (x-t) ≤ 40000*t/Real.log t := by
  have h : 1 < (t : ℝ) := by exact_mod_cast (show 1 < t by omega)
  exact (Erdos950Interval.window_bound x t ht (Real.sqrt t) (by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h)).trans
    (Erdos950Interval.absorb_error h)
namespace OmegaPrimes

/-- Count the prime integers selected by the next `d` binary digits after an arbitrary prefix. -/
def primeExtensions (a d : ℕ) : ℕ :=
  ((Finset.range (2 ^ d)).filter (fun k => Nat.Prime (a * 2 ^ d + k))).card

/-- The fraction of `d`-digit suffixes giving a prime is bounded by a constant divided by `d`,
uniformly in the preceding binary prefix. -/
theorem primeExtensions_bound (a d : ℕ) (hd : 0 < d) :
    (primeExtensions a d : ℝ) / (2 : ℝ) ^ d ≤ (40000 / Real.log 2) / d := by
  let h := 2 ^ d
  let b := a * h
  have hh : 2 ≤ h := by
    exact Nat.le_of_dvd (pow_pos (by decide) _) (dvd_pow_self 2 (Nat.ne_of_gt hd))
  have hcnt : primeExtensions a d + Nat.primeCounting' b = Nat.primeCounting' (b+h) := by
    change ((Finset.range h).filter (fun k => Nat.Prime (b+k))).card + _ = _
    change ((Finset.range h).filter (fun k => Nat.Prime (b+k))).card + Nat.count Nat.Prime b = Nat.count Nat.Prime (b+h)
    rw [← Nat.count_eq_card_filter_range, Nat.count_add]
    exact Nat.add_comm _ _
  have eqsub : b+h-1-h = b-1 := by omega
  have hwindow := windowPrimeCount (b+h-1) h hh
  rw [eqsub, Nat.primeCounting_sub_one, Nat.primeCounting_sub_one] at hwindow
  have hcntR : (primeExtensions a d : ℝ) + Nat.primeCounting' b = Nat.primeCounting' (b+h) := by
    exact_mod_cast hcnt
  have hb : (primeExtensions a d : ℝ) ≤ 40000 * (h:ℝ) / Real.log (h:ℝ) := by linarith
  have hcast : (h:ℝ) = (2:ℝ)^d := by simp [h]
  rw [hcast, Real.log_pow] at hb
  apply (div_le_iff₀ (pow_pos (by norm_num) _)).mpr
  calc
    (primeExtensions a d : ℝ) ≤ 40000 * (2:ℝ)^d / (d * Real.log 2) := hb
    _ = ((40000 / Real.log 2) / d) * (2:ℝ)^d := by ring

end OmegaPrimes

end

section

open Finset
namespace PrimePrefix.Moment

noncomputable def ind {Ω : Type*} (e : Set Ω) (x : Ω) : ℝ := by
  classical exact if x ∈ e then 1 else 0

def expect {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

noncomputable def mass {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (e : Set Ω) : ℝ :=
  expect w (ind e)

noncomputable def hits {Ω : Type*} (A : ℕ → Set Ω) (S : Finset ℕ) (x : Ω) : ℝ :=
  ∑ n ∈ S, ind (A n) x

noncomputable def harmonicSum (N : ℕ) : ℝ := ∑ k ∈ Icc 1 N, (k : ℝ)⁻¹

theorem expect_sum {Ω ι : Type*} [Fintype Ω] (w : Ω → ℝ) (S : Finset ι) (f : ι → Ω → ℝ) :
    expect w (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, expect w (f i) := by
  simp only [expect, Finset.mul_sum]
  exact Finset.sum_comm

theorem expect_hits {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : ℕ → Set Ω) (S : Finset ℕ) :
    expect w (hits A S) = ∑ n ∈ S, mass w (A n) := expect_sum _ _ _

theorem mass_nonneg {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (e : Set Ω) :
    0 ≤ mass w e := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (by
      classical
      by_cases h : x ∈ e <;> simp [ind,h])

private theorem ind_mul {Ω : Type*} (B C : Set Ω) (x : Ω) :
    ind B x * ind C x = ind (B ∩ C) x := by
  classical
  by_cases hB : x ∈ B <;> by_cases hC : x ∈ C <;> simp [ind,hB,hC]

theorem expect_hits_sq {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (A : ℕ → Set Ω) (S : Finset ℕ) :
    expect w (fun x => hits A S x ^ 2) = ∑ n ∈ S, ∑ m ∈ S, mass w (A n ∩ A m) := by
  have point (x : Ω) : hits A S x ^ 2 = ∑ n ∈ S, ∑ m ∈ S, ind (A n ∩ A m) x := by
    simp only [hits, pow_two, Finset.sum_mul, Finset.mul_sum, ind_mul]
    exact Finset.sum_comm
  simp only [point]
  rw [expect_sum]
  exact Finset.sum_congr rfl fun n _ => expect_sum w S (fun m => ind (A n ∩ A m))

private theorem shift_le_harmonic (S : Finset ℕ) (n N : ℕ) (hN : ∀ m ∈ S, m ≤ N) :
    (∑ m ∈ S.filter (n < ·), ((m - n : ℕ) : ℝ)⁻¹) ≤ harmonicSum N := by
  let T := S.filter (n < ·)
  let f (m : ℕ) := m - n
  have hf : ∀ a ∈ T, ∀ b ∈ T, f a = f b → a = b := by
    intro a ha b hb eq
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    dsimp [f] at eq
    omega
  have sub : T.image f ⊆ Icc 1 N := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hmS,hmn⟩ := mem_filter.mp hm
    have hupper := hN m hmS
    simpa only [mem_Icc, f] using (show 1 ≤ m-n ∧ m-n ≤ N by omega)
  calc
    _ = ∑ k ∈ T.image f, (k : ℝ)⁻¹ := (Finset.sum_image hf).symm
    _ ≤ harmonicSum N := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity)

/-- A one-sided overlap bound controls the second moment of a count of occurrences.
The finite set of prefix lengths can be any subset of `[0,N]`. -/
theorem second_moment_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A : ℕ → Set Ω) (S : Finset ℕ) (N : ℕ) (hN : ∀ m ∈ S, m ≤ N)
    {C : ℝ} (hC : 0 ≤ C)
    (overlap : ∀ n ∈ S, ∀ m ∈ S, n < m →
      mass w (A n ∩ A m) ≤ mass w (A n) * C / ((m-n : ℕ) : ℝ)) :
    expect w (fun x => hits A S x ^ 2) ≤ expect w (hits A S) * (1 + 2*C*harmonicSum N) := by
  classical
  let u (n m : ℕ) : ℝ := if n < m then mass w (A n ∩ A m) else 0
  have partition (n m : ℕ) : mass w (A n ∩ A m) =
      ((if m = n then mass w (A n) else 0) + u n m) + u m n := by
    rcases lt_trichotomy n m with h | h | h
    · simp [u,h,h.ne',h.not_gt]
    · subst m; simp [u]
    · simp [u,h,h.ne,h.not_gt,Set.inter_comm (A m) (A n)]
  have row (n : ℕ) (hn : n ∈ S) : ∑ m ∈ S, u n m ≤ mass w (A n) * C * harmonicSum N := by
    have factor := mul_nonneg (mass_nonneg hw (A n)) hC
    calc
      ∑ m ∈ S, u n m = ∑ m ∈ S.filter (n < ·), mass w (A n ∩ A m) := by
        simp only [u, Finset.sum_filter]
      _ ≤ ∑ m ∈ S.filter (n < ·), mass w (A n) * C / ((m-n : ℕ) : ℝ) :=
        Finset.sum_le_sum fun m hm => overlap n hn m (mem_filter.mp hm).1 (mem_filter.mp hm).2
      _ = mass w (A n) * C * (∑ m ∈ S.filter (n < ·), ((m-n : ℕ) : ℝ)⁻¹) := by
        simp only [div_eq_mul_inv, Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (shift_le_harmonic S n N hN) factor
  have roweq (n : ℕ) (hn : n ∈ S) : (∑ m ∈ S, mass w (A n ∩ A m)) =
      (mass w (A n) + ∑ m ∈ S, u n m) + ∑ m ∈ S, u m n := by
    simp only [partition n, Finset.sum_add_distrib, sum_ite_eq', hn, if_true]
  let total := ∑ n ∈ S, ∑ m ∈ S, u n m
  have bound : total ≤ (∑ n ∈ S, mass w (A n)) * C * harmonicSum N := by
    simpa only [total, Finset.sum_mul] using (Finset.sum_le_sum row)
  have swap : (∑ n ∈ S, ∑ m ∈ S, u m n) = total := Finset.sum_comm
  rw [expect_hits_sq, expect_hits]
  have eq := Finset.sum_congr (s₁ := S) rfl roweq
  rw [eq, Finset.sum_add_distrib, Finset.sum_add_distrib, swap]
  change (_ + total) + total ≤ _
  linarith only [bound]

/-- Weighted Cauchy–Schwarz, in a division-free form that includes the zero case. -/
theorem occurrence_lower_bound {Ω : Type*} [Fintype Ω] (w Z : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) :
    (expect w Z)^2 ≤ mass w {x | Z x ≠ 0} * expect w (fun x => Z x ^ 2) := by
  classical
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro x _
    by_cases h : Z x = 0 <;> simp [ind,h,hw]
  · exact fun x _ => mul_nonneg (hw x) (sq_nonneg _)
  · intro x _
    by_cases h : Z x = 0
    · simp [ind,h]
    · simp [ind,h,pow_two,mul_comm,mul_left_comm]

theorem hits_pos_iff {Ω : Type*} (A : ℕ → Set Ω) (S : Finset ℕ) (x : Ω) :
    0 < hits A S x ↔ ∃ n ∈ S, x ∈ A n := by
  classical
  have nonneg (n : ℕ) : 0 ≤ ind (A n) x := by by_cases hn : x ∈ A n <;> simp [ind,hn]
  rw [hits, Finset.sum_pos_iff_of_nonneg (fun n _ => nonneg n)]
  have pos (n : ℕ) : 0 < ind (A n) x ↔ x ∈ A n := by
    by_cases hx : x ∈ A n <;> simp [ind,hx]
  simp only [pos]

theorem block_union_bound {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (A : ℕ → Set Ω) (S : Finset ℕ) (N : ℕ) (hN : ∀ m ∈ S, m ≤ N)
    {C : ℝ} (hC : 0 ≤ C)
    (overlap : ∀ n ∈ S, ∀ m ∈ S, n < m →
      mass w (A n ∩ A m) ≤ mass w (A n) * C / ((m-n : ℕ) : ℝ)) :
    (∑ n ∈ S, mass w (A n)) ≤ mass w (⋃ n ∈ S, A n) * (1 + 2*C*harmonicSum N) := by
  classical
  let μ := expect w (hits A S)
  let p := mass w (⋃ n ∈ S, A n)
  let K := 1 + 2*C*harmonicSum N
  have hn (x : Ω) : 0 ≤ hits A S x := Finset.sum_nonneg fun n _ => by
    by_cases hx : x ∈ A n <;> simp [ind,hx]
  have event : {x | hits A S x ≠ 0} = ⋃ n ∈ S, A n := by
    ext x
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, ne_comm,
      ← lt_iff_le_and_ne] using (show hits A S x ≠ 0 ↔ ∃ n ∈ S, x ∈ A n by
        rw [← (hn x).lt_iff_ne', hits_pos_iff])
  have hμ : 0 ≤ μ := Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (hn x)
  have hp : 0 ≤ p := mass_nonneg hw _
  have hK : 0 ≤ K := by
    have hH : 0 ≤ harmonicSum N := Finset.sum_nonneg fun n _ => by positivity
    dsimp [K]; positivity
  rw [← expect_hits]
  change μ ≤ p * K
  rcases hμ.eq_or_lt with hz | hpos
  · rw [← hz]; exact mul_nonneg hp hK
  · have h1 := occurrence_lower_bound w (hits A S) hw
    rw [event, pow_two] at h1
    have h2 := second_moment_bound w hw A S N hN hC overlap
    have hh : μ * μ ≤ μ * (p * K) := calc
      μ * μ ≤ p * expect w (fun x => hits A S x^2) := h1
      _ ≤ p * (μ * K) := mul_le_mul_of_nonneg_left h2 hp
      _ = _ := by ring
    exact le_of_mul_le_mul_left hh hpos

end PrimePrefix.Moment

end

section

open Finset Filter
namespace PrimePrefix.Moment

theorem harmonicSum_eq (n : ℕ) : harmonicSum n = (harmonic n : ℝ) := by
  simp [harmonicSum, harmonic_eq_sum_Icc]

theorem harmonicSum_range (n : ℕ) :
    harmonicSum n = ∑ i ∈ range n, (((i+1 : ℕ) : ℝ))⁻¹ := by
  rw [harmonicSum_eq, harmonic]
  push_cast
  rfl

theorem tendsto_harmonicSum : Tendsto harmonicSum atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => Real.log ((n+1:ℕ):ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  apply tendsto_atTop_mono (fun n => ?_) hlog
  rw [harmonicSum_eq]
  exact log_add_one_le_harmonic n

theorem tail_reciprocal_lower {M N : ℕ} (hMN : M ≤ N) :
    harmonicSum N - harmonicSum M ≤ ∑ i ∈ Icc M N, ((i:ℝ) + 1)⁻¹ := by
  have eq := Finset.sum_range_add_sum_Ico (fun i : ℕ => (((i+1:ℕ):ℝ))⁻¹) hMN
  rw [← harmonicSum_range, ← harmonicSum_range] at eq
  have sub : Ico M N ⊆ Icc M N := fun i hi =>
    mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => (((i+1:ℕ):ℝ))⁻¹)
    sub (fun i _ _ => by positivity)
  push_cast at eq hle
  linarith

/-- This threshold is independent of how far out the block of levels begins. -/
noncomputable def uniformMass (K C : ℝ) : ℝ := K / (2 * (1+2*C))

theorem uniformMass_pos {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C) : 0 < uniformMass K C := by
  unfold uniformMass; positivity

theorem eventually_harmonic_tail {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (M : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      uniformMass K C * (1+2*C*harmonicSum N) ≤ ∑ n ∈ Icc M N, K / ((n:ℝ)+1) := by
  filter_upwards [eventually_ge_atTop M, tendsto_harmonicSum.eventually_ge_atTop 1,
    tendsto_harmonicSum.eventually_ge_atTop (2 * harmonicSum M)] with N hMN hN hM
  have hnear := tail_reciprocal_lower hMN
  have hfirst : harmonicSum N / 2 ≤ ∑ i ∈ Icc M N, ((i:ℝ)+1)⁻¹ := by linarith
  have hden : 1 + 2*C*harmonicSum N ≤ (1+2*C)*harmonicSum N := by nlinarith
  have he : uniformMass K C * (1 + 2 * C) = K / 2 := by
    have hne : 1 + 2*C ≠ 0 := by positivity
    unfold uniformMass
    field_simp
  calc
    _ ≤ uniformMass K C * ((1+2*C)*harmonicSum N) :=
      mul_le_mul_of_nonneg_left hden (uniformMass_pos hK hC).le
    _ = K * (harmonicSum N / 2) := by rw [← mul_assoc,he]; ring
    _ ≤ K * (∑ i ∈ Icc M N, ((i:ℝ)+1)⁻¹) := mul_le_mul_of_nonneg_left hfirst hK.le
    _ = _ := by simp only [div_eq_mul_inv, Finset.mul_sum]

/-- The probabilities may vary with the terminal level `N`, as they do on finite
spaces of strings.  The burn-in `L` may depend on the prescribed initial cylinder. -/
theorem eventually_uniform_first_moment {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (M L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ → ℝ,
      (∀ n ∈ Icc M N, 0 ≤ p n) → (∀ n ∈ Icc (max M L) N, K / ((n:ℝ)+1) ≤ p n) →
      uniformMass K C * (1+2*C*harmonicSum N) ≤ ∑ n ∈ Icc M N, p n := by
  filter_upwards [eventually_harmonic_tail hK hC (max M L)] with N hN
  intro p hp low
  exact hN.trans ((Finset.sum_le_sum low).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc (le_max_left M L) le_rfl) (fun i hi _ => hp i hi)))

/-- Every sufficiently long finite experiment with these marginals and overlaps hits
at least one event in `[M,N]` with a lower bound independent of both cutoff indices. -/
theorem eventually_uniform_hit {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C) (M L : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (A : ℕ → Set Ω),
      (∀ x, 0 ≤ w x) → (∀ n ∈ Icc (max M L) N, K / ((n:ℝ)+1) ≤ mass w (A n)) →
      (∀ n ∈ Icc M N, ∀ m ∈ Icc M N, n < m →
        mass w (A n ∩ A m) ≤ mass w (A n) * C / ((m-n : ℕ) : ℝ)) →
      uniformMass K C ≤ mass w (⋃ n ∈ Icc M N, A n) := by
  filter_upwards [eventually_uniform_first_moment hK hC M L] with N hN
  intro Ω inst w A hw hlow hpairs
  have hfirst := hN (fun n => mass w (A n)) (fun n _ => mass_nonneg hw _) hlow
  have hup := block_union_bound w hw A (Icc M N) N (fun i hi => (mem_Icc.mp hi).2) hC hpairs
  have hn : 0 ≤ harmonicSum N := Finset.sum_nonneg fun _ _ => by positivity
  exact le_of_mul_le_mul_right (hfirst.trans hup) (by positivity)

end PrimePrefix.Moment

end

section

open Finset
namespace PrimePrefix.Block

/-- Average over all extensions of a fixed binary prefix `a` by `k` bits. -/
noncomputable def avg (a k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ x : Fin (2^k), f (a * 2^k + x.val)) / (2:ℝ)^k

private def join (k l : ℕ) : Fin (2^k) × Fin (2^l) ≃ Fin (2^(k+l)) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 k l).symm)

private theorem join_val (k l : ℕ) (i : Fin (2^k)) (j : Fin (2^l)) :
    (join k l (i,j)).val = j.val + 2^l * i.val := rfl

theorem avg_add (a k l : ℕ) (f : ℕ → ℝ) :
    avg a (k+l) f = avg a k (fun b => avg b l f) := by
  unfold avg
  rw [← (join k l).sum_comp, Fintype.sum_prod_type]
  simp only [join_val, pow_add]
  have idx (i : Fin (2^k)) (j : Fin (2^l)) :
      a * (2^k * 2^l) + (j.val + 2^l * i.val) = (a * 2^k + i.val)*2^l + j.val := by ring
  simp_rw [idx]
  rw [← Finset.sum_div]
  ring

theorem avg_anc (a k : ℕ) (f : ℕ → ℝ) : avg a k (fun w => f (w / 2^k)) = f a := by
  have part (i : Fin (2^k)) : (a * 2^k + i.val) / 2^k = a := by
    rw [Nat.mul_comm a (2^k), Nat.mul_add_div (by positivity : 0 < 2^k), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  simp [avg, part]

theorem avg_mono (a k : ℕ) {f g : ℕ → ℝ} (h : ∀ x, f x ≤ g x) : avg a k f ≤ avg a k g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h _) (by positivity)

theorem avg_const_mul (a k : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avg a k (fun w => c * f w) = c * avg a k f := by
  unfold avg
  rw [← Finset.mul_sum]
  ring

theorem avg_event (a k l : ℕ) (f : ℕ → ℝ) :
    avg a (k+l) (fun w => f (w/2^l)) = avg a k f := by
  rw [avg_add]
  simp only [avg_anc]

/-- A uniform bound for descendants of each successful parent gives the pair bound. -/
theorem avg_pair (a k l : ℕ) (f g : ℕ → ℝ) (c : ℝ)
    (hf : ∀ b, 0 ≤ f b) (upper : ∀ b, f b ≠ 0 → avg b l g ≤ c) :
    avg a (k+l) (fun w => f (w/2^l) * g w) ≤ c * avg a k f := by
  rw [avg_add, ← avg_const_mul]
  apply avg_mono
  intro b
  have part (i : Fin (2^l)) : (b * 2^l + i.val) / 2^l = b := by
    rw [Nat.mul_comm b (2^l), Nat.mul_add_div (by positivity : 0 < 2^l), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  have collapse : avg b l (fun w => f (w/2^l) * g w) = f b * avg b l g := by
    simp only [avg, part, ← Finset.mul_sum, mul_div_assoc]
  rw [collapse, mul_comm c]
  by_cases hz : f b = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (upper b hz) (hf b)

end PrimePrefix.Block
open Finset
namespace PrimePrefix.Block

/-- Numeric indicator of primality. -/
def primeFlag (j : ℕ) : ℝ := if Nat.Prime j then 1 else 0

noncomputable def weight (N : ℕ) (_ : Fin (2^N)) : ℝ := (2^N : ℝ)⁻¹

def event (a N n : ℕ) : Set (Fin (2^N)) :=
  {i | Nat.Prime ((a*2^N + i.val) / 2^(N-n))}

theorem flag_nonneg (j : ℕ) : 0 ≤ primeFlag j := by
  simp only [primeFlag]; split <;> norm_num

theorem avg_prime (a k : ℕ) : avg a k primeFlag =
    (((Finset.range (2^k)).filter (fun i => Nat.Prime (a*2^k+i))).card : ℝ) / 2^k := by
  unfold avg
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => primeFlag (a*2^k+i))]
  simp [primeFlag, Finset.sum_boole]

private theorem mass_eq_avg (a N : ℕ) (e : Set (Fin (2^N))) (f : ℕ → ℝ)
    (h : ∀ i : Fin (2^N), Moment.ind e i = f (a*2^N + i.val)) :
    Moment.mass (weight N) e = avg a N f := by
  unfold Moment.mass Moment.expect avg
  simp_rw [h, weight, ← Finset.mul_sum, div_eq_inv_mul]

theorem event_mass (a N n : ℕ) (hn : n ≤ N) :
    Moment.mass (weight N) (event a N n) = avg a n primeFlag := by
  rw [mass_eq_avg a N _ (fun w => primeFlag (w/2^(N-n))) (by
    intro i
    by_cases h : Nat.Prime ((a*2^N+i.val)/2^(N-n)) <;> simp [Moment.ind,event,primeFlag,h])]
  convert avg_event a n (N-n) primeFlag using 1
  rw [Nat.add_sub_of_le hn]

theorem pair_mass (a N n m : ℕ) (hnm : n < m) (hmN : m ≤ N) (c : ℝ)
    (upper : ∀ b, Nat.Prime b → avg b (m-n) primeFlag ≤ c) :
    Moment.mass (weight N) (event a N n ∩ event a N m) ≤
      Moment.mass (weight N) (event a N n) * c := by
  have fac (w : ℕ) : w/2^(N-n) = w/2^(N-m)/2^(m-n) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, show N-m+(m-n) = N-n by omega]
  have eqn (i : Fin (2^N)) : Moment.ind (event a N n ∩ event a N m) i =
      primeFlag (((a*2^N+i.val)/2^(N-m))/2^(m-n)) * primeFlag ((a*2^N+i.val)/2^(N-m)) := by
    by_cases hn : Nat.Prime (((a*2^N+i.val)/2^(N-m))/2^(m-n)) <;>
      by_cases hm : Nat.Prime ((a*2^N+i.val)/2^(N-m)) <;>
      simp [Moment.ind,event,primeFlag,fac,hn,hm]
  rw [mass_eq_avg a N _ (fun w => primeFlag ((w/2^(N-m))/2^(m-n)) * primeFlag (w/2^(N-m))) eqn,
    event_mass a N n (by omega)]
  have cut := avg_event a m (N-m) (fun w => primeFlag (w/2^(m-n)) * primeFlag w)
  rw [Nat.add_sub_of_le hmN] at cut
  rw [cut, mul_comm]
  have hp := avg_pair a n (m-n) primeFlag primeFlag c flag_nonneg (by
    intro b hb
    apply upper b
    by_contra h
    exact hb (by simp [primeFlag,h]))
  rwa [Nat.add_sub_of_le hnm.le] at hp

end PrimePrefix.Block
open Filter Finset
namespace PrimePrefix.Block

/-- Primes have a fixed positive probability of appearing somewhere in every sufficiently
long block of extensions of any fixed prefix. The constant is independent of that prefix. -/
theorem eventually_hit_block {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (lower : ∀ a : ℕ, ∀ᶠ n : ℕ in atTop, K / ((n : ℝ)+1) ≤ avg a n primeFlag)
    (upper : ∀ (b d : ℕ), 0 < d → avg b d primeFlag ≤ C / d)
    (a M : ℕ) : ∀ᶠ N : ℕ in atTop,
      Moment.uniformMass K C ≤ Moment.mass (weight N) (⋃ n ∈ Icc M N, event a N n) := by
  obtain ⟨L, hL⟩ := eventually_atTop.mp (lower a)
  filter_upwards [Moment.eventually_uniform_hit hK hC M L] with N hN
  apply hN (Fin (2^N)) (weight N) (event a N)
  · intro x
    unfold weight
    positivity
  · intro n hn
    obtain ⟨hnL,hnN⟩ := Finset.mem_Icc.mp hn
    rw [event_mass a N n hnN]
    exact hL n ((le_max_right M L).trans hnL)
  · intro n _ m hm hnm
    rw [mul_div_assoc]
    exact pair_mass a N n m hnm (Finset.mem_Icc.mp hm).2 _ (fun b _ => upper b _ (by omega))

end PrimePrefix.Block

end

section

namespace PrimePrefixes

/-- Enumerate all words obtained by adjoining exactly the indicated number of bits. -/
def extensions (s : List Bool) : ℕ → List (List Bool)
  | 0 => [s]
  | n + 1 => extensions (s ++ [false]) n ++ extensions (s ++ [true]) n

theorem append_mem_extensions (s t : List Bool) : s ++ t ∈ extensions s t.length := by
  induction t generalizing s with
  | nil => simp [extensions]
  | cons b t ih =>
    simp only [List.length_cons, extensions, List.mem_append]
    cases b
    · exact Or.inl (by simpa [List.append_assoc] using ih (s ++ [false]))
    · exact Or.inr (by simpa [List.append_assoc] using ih (s ++ [true]))

theorem length_extensions (s : List Bool) (n : ℕ) : (extensions s n).length = 2 ^ n := by
  induction n generalizing s with
  | zero => simp [extensions]
  | succ n ih => simp [extensions, ih, pow_succ, Nat.mul_two]

/-- The fraction of descendants at depth n that still satisfy the prefix test. -/
noncomputable def survival (bad : List Bool → Bool) (s : List Bool) (n : ℕ) : ℝ :=
  (((extensions s n).filter bad).length : ℝ) / 2 ^ n

theorem survival_zero (bad : List Bool → Bool) (s : List Bool) :
    survival bad s 0 = if bad s then 1 else 0 := by
  cases h : bad s <;> simp [survival, extensions, h]

theorem survival_succ (bad : List Bool → Bool) (s : List Bool) (n : ℕ) :
    survival bad s (n + 1) =
      (survival bad (s ++ [false]) n + survival bad (s ++ [true]) n) / 2 := by
  simp only [survival, extensions, List.filter_append, List.length_append, Nat.cast_add, pow_succ]
  field_simp

theorem survival_le_one (bad : List Bool → Bool) (s : List Bool) (n : ℕ) :
    survival bad s n ≤ 1 := by
  induction n generalizing s with
  | zero => rw [survival_zero]; split <;> norm_num
  | succ n ih =>
    rw [survival_succ]
    linarith [ih (s ++ [false]), ih (s ++ [true])]

theorem survival_antitone {bad : List Bool → Bool}
    (parent : ∀ s b, bad (s ++ [b]) = true → bad s = true) (s : List Bool) :
    Antitone (survival bad s) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero =>
    by_cases h : bad s = true
    · simpa only [survival_zero, h, if_true] using
        (show survival bad s 1 ≤ 1 from survival_le_one _ _ _)
    · have hc b : bad (s ++ [b]) = false := by
        cases e : bad (s ++ [b]) with
        | false => rfl
        | true => exact (h (parent s b e)).elim
      simp [survival_succ, survival_zero, hc, h]
  | succ n ih =>
    rw [survival_succ bad s (n + 1), survival_succ bad s n]
    linarith [ih (s ++ [false]), ih (s ++ [true])]

/-- If every prefix admits a level with survival at most q, uniformize the waiting times
at any fixed level and contract the total mass at that level by the same factor. -/
theorem exists_survival_contraction {bad : List Bool → Bool} {q : ℝ}
    (parent : ∀ s b, bad (s ++ [b]) = true → bad s = true)
    (local_bound : ∀ s, ∃ n, survival bad s n ≤ q) (s : List Bool) (n : ℕ) :
    ∃ k, survival bad s (n + k) ≤ q * survival bad s n := by
  induction n generalizing s with
  | zero =>
    by_cases h : bad s = true
    · obtain ⟨k,hk⟩ := local_bound s
      exact ⟨k, by simpa [survival_zero, h] using hk⟩
    · exact ⟨0, by simp [survival_zero, h]⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih (s ++ [false])
    obtain ⟨b, hb⟩ := ih (s ++ [true])
    let k := max a b
    have hleft := (survival_antitone parent (s ++ [false])
      (Nat.add_le_add_left (le_max_left a b) n)).trans ha
    have hright := (survival_antitone parent (s ++ [true])
      (Nat.add_le_add_left (le_max_right a b) n)).trans hb
    refine ⟨k, ?_⟩
    rw [show n+1+k = (n+k)+1 by omega, survival_succ, survival_succ bad s n]
    dsimp only [k]
    linarith

/-- A computable, prefix-closed survival test with a fixed saving after some number of
extensions of each prefix has arbitrarily small surviving lists at arbitrarily late levels. -/
theorem sparse_levels {bad : List Bool → Bool} {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1)
    (parent : ∀ s b, bad (s ++ [b]) = true → bad s = true)
    (local_bound : ∀ s, ∃ n, survival bad s n ≤ q)
    (s : List Bool) (k N : ℕ) : ∃ n ≥ N, ((extensions s n).filter bad).length * 2^k ≤ 2^n := by
  have iterate (j : ℕ) : ∃ n, survival bad s n ≤ q ^ j := by
    induction j with
    | zero => exact ⟨0, by simpa using survival_le_one bad s 0⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := exists_survival_contraction parent local_bound s n
      exact ⟨n+m, hm.trans (by simpa [pow_succ, mul_comm] using
        mul_le_mul_of_nonneg_left hn hq₀)⟩
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (2:ℝ)^k by positivity) hq
  obtain ⟨n, hn⟩ := iterate j
  let m := max n N
  refine ⟨m, le_max_right _ _, ?_⟩
  have h := ((survival_antitone parent s (show n ≤ m from le_max_left _ _)).trans hn).trans hj.le
  change (((extensions s m).filter bad).length : ℝ) / 2 ^ m ≤ 1 / (2 : ℝ) ^ k at h
  have hc := (div_le_div_iff₀ (show (0:ℝ) < 2^m by positivity)
    (show (0:ℝ) < 2^k by positivity)).mp h
  rw [one_mul] at hc
  exact_mod_cast hc

end PrimePrefixes

end

section

open scoped BigOperators
namespace PrimePrefixes

/-- The MSB-first value of a fixed-width word, retaining leading zeroes. -/
def bitsNat (s : List Bool) : ℕ := s.foldl (fun n b => 2*n + b.toNat) 0

@[simp] theorem bitsNat_nil : bitsNat [] = 0 := rfl

theorem bitsNat_append_bit (s : List Bool) (b : Bool) :
    bitsNat (s ++ [b]) = 2 * bitsNat s + b.toNat := by simp [bitsNat]

theorem bitsNat_append (s t : List Bool) :
    bitsNat (s ++ t) = bitsNat s * 2 ^ t.length + bitsNat t := by
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t b ih =>
    rw [← List.append_assoc, bitsNat_append_bit, ih, bitsNat_append_bit]
    simp only [List.length_append, List.length_singleton, pow_succ]
    ring

theorem bitsNat_lt_pow_length (s : List Bool) : bitsNat s < 2 ^ s.length := by
  induction s using List.reverseRecOn with
  | nil => decide
  | append_singleton s b ih =>
    rw [bitsNat_append_bit]
    simp only [List.length_append, List.length_singleton, pow_succ]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem bitsNat_append_div (s t : List Bool) :
    bitsNat (s ++ t) / 2 ^ t.length = bitsNat s := by
  rw [bitsNat_append, Nat.mul_comm (bitsNat s), Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (bitsNat_lt_pow_length t), Nat.add_zero]

theorem bitsNat_take (s : List Bool) (k : ℕ) :
    bitsNat (s.take k) = bitsNat s / 2 ^ (s.length - k) := by
  simpa only [List.take_append_drop, List.length_drop] using
    (bitsNat_append_div (s.take k) (s.drop k)).symm

theorem bitsNat_take_of_length {s : List Bool} {k d : ℕ} (h : s.length = k + d) :
    bitsNat (s.take k) = bitsNat s / 2 ^ d := by
  simpa [h] using bitsNat_take s k

/-- Codes of the complete binary subtree form a consecutive interval in increasing order. -/
theorem map_bitsNat_extensions (s : List Bool) (d : ℕ) :
    (extensions s d).map bitsNat = List.range' (bitsNat s * 2 ^ d) (2 ^ d) := by
  induction d generalizing s with
  | zero => simp [extensions]
  | succ d ih =>
    rw [extensions, List.map_append, ih, ih, bitsNat_append_bit, bitsNat_append_bit]
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero, pow_succ]
    rw [show (2 * bitsNat s + 1) * 2^d = (2 * bitsNat s) * 2^d + 2^d by ring,
      List.range'_append_1]
    congr 1 <;> ring

theorem length_of_mem_extensions {s t : List Bool} {d : ℕ} (ht : t ∈ extensions s d) :
    t.length = s.length + d := by
  induction d generalizing s with
  | zero => simpa [extensions] using congrArg List.length (show t = s by simpa [extensions] using ht)
  | succ d ih =>
    rcases List.mem_append.mp ht with h | h
    · simpa [List.length_append, Nat.add_right_comm, Nat.add_assoc] using ih h
    · simpa [List.length_append, Nat.add_right_comm, Nat.add_assoc] using ih h

theorem sum_over_extensions {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : List Bool) (d : ℕ) :
    ((extensions s d).map (fun w => f (bitsNat w))).sum =
      ∑ i : Fin (2^d), f (bitsNat s * 2^d + i.val) := by
  have h : ((List.range' (bitsNat s * 2^d) (2^d)).map f) =
      List.ofFn (fun i : Fin (2^d) => f (bitsNat s * 2^d + i.val)) := by
    apply List.ext_getElem
    · simp
    · intro i _ _
      simp
  calc
    _ = (((extensions s d).map bitsNat).map f).sum := by simp [List.map_map, Function.comp_def]
    _ = _ := by rw [map_bitsNat_extensions, h, List.sum_ofFn]

private theorem length_filter_eq_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else (0 : ℕ)).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, Nat.add_comm]

theorem count_extensions_eq_sum (p : ℕ → Bool) (s : List Bool) (d : ℕ) :
    ((extensions s d).filter fun w => p (bitsNat w)).length =
      ∑ i : Fin (2^d), if p (bitsNat s * 2^d + i.val) then 1 else (0 : ℕ) := by
  rw [length_filter_eq_sum]
  exact sum_over_extensions (fun n => if p n then 1 else (0 : ℕ)) s d

/-- A word test can be counted on a fixed-width block using any numerical predicate
that agrees with it on that level. -/
theorem survival_eq_block_average (bad : List Bool → Bool) (p : ℕ → Bool)
    (s : List Bool) (d : ℕ)
    (eqv : ∀ w ∈ extensions s d, bad w = p (bitsNat w)) :
    survival bad s d =
      (∑ i : Fin (2^d), if p (bitsNat s * 2^d + i.val) then (1 : ℝ) else 0) / 2^d := by
  rw [survival, List.filter_congr eqv, count_extensions_eq_sum]
  push_cast
  rfl

end PrimePrefixes

end

section

namespace PrimePrefixes

/-- Reject any word with a prime-valued prefix at or beyond the absolute cutoff. -/
def avoidsPrimeFrom (M : ℕ) (s : List Bool) : Bool :=
  (List.range (s.length + 1)).all (fun k => decide (k < M ∨ ¬ (bitsNat (s.take k)).Prime))

/-- The same finite check on a value of known binary width. -/
def avoidsValueFrom (M width v : ℕ) : Bool :=
  (List.range (width + 1)).all (fun k => decide (k < M ∨ ¬ (v / 2 ^ (width-k)).Prime))

theorem avoidsPrimeFrom_iff (M : ℕ) (s : List Bool) :
    avoidsPrimeFrom M s = true ↔ ∀ k, M ≤ k → k ≤ s.length → ¬ (bitsNat (s.take k)).Prime := by
  simp only [avoidsPrimeFrom, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff]
  constructor
  · intro h k hk hlen
    exact ((h k hlen).resolve_left (Nat.not_lt.mpr hk))
  · intro h k hk
    by_cases hm : k < M
    · exact Or.inl hm
    · exact Or.inr (h k (Nat.le_of_not_gt hm) hk)

theorem avoidsPrimeFrom_eq_value (M : ℕ) (s : List Bool) :
    avoidsPrimeFrom M s = avoidsValueFrom M s.length (bitsNat s) := by
  simp only [avoidsPrimeFrom, avoidsValueFrom, bitsNat_take]

theorem avoidsValueFrom_iff (M width v : ℕ) :
    avoidsValueFrom M width v = true ↔
      ∀ k, M ≤ k → k ≤ width → ¬ (v / 2 ^ (width-k)).Prime := by
  simp only [avoidsValueFrom, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.lt_succ_iff]
  constructor
  · intro h k hk hlen
    exact (h k hlen).resolve_left (Nat.not_lt.mpr hk)
  · intro h k hk
    by_cases hm : k < M
    · exact Or.inl hm
    · exact Or.inr (h k (Nat.le_of_not_gt hm) hk)

theorem avoidsPrimeFrom_parent (M : ℕ) (s : List Bool) (b : Bool)
    (h : avoidsPrimeFrom M (s ++ [b]) = true) : avoidsPrimeFrom M s = true := by
  apply (avoidsPrimeFrom_iff M s).mpr
  intro k hM hk
  have h' := (avoidsPrimeFrom_iff M _).mp h k hM
    (show k ≤ (s ++ [b]).length by simp; omega)
  simpa only [List.take_append_of_le_length hk] using h'

end PrimePrefixes

end

section

open Set
open scoped BigOperators
namespace PrimePrefixes

/-- An absolute surviving word misses every prime hit at one of the indicated
relative extension levels. Both sides use the actual uniform finite block. -/
theorem survival_le_one_sub_hit_mass (M : ℕ) (s : List Bool) (N : ℕ) :
    survival (avoidsPrimeFrom M) s N ≤ 1 -
      PrimePrefix.Moment.mass (PrimePrefix.Block.weight N)
        (⋃ n ∈ Finset.Icc M N, PrimePrefix.Block.event (bitsNat s) N n) := by
  classical
  let a := bitsNat s
  let p := avoidsValueFrom M (s.length + N)
  let A := ⋃ n ∈ Finset.Icc M N, PrimePrefix.Block.event a N n
  let val (i : Fin (2^N)) := a * 2^N + i.val
  have frac : survival (avoidsPrimeFrom M) s N =
      (∑ i : Fin (2^N), if p (val i) then (1 : ℝ) else 0) / 2^N := by
    apply survival_eq_block_average
    intro w hw
    rw [avoidsPrimeFrom_eq_value, length_of_mem_extensions hw]
  have exclusive (i : Fin (2^N)) (hi : p (val i) = true) : i ∉ A := by
    intro h
    obtain ⟨n, hn, hprime⟩ := mem_iUnion₂.mp h
    obtain ⟨hM,hN⟩ := Finset.mem_Icc.mp hn
    have hbad := (avoidsValueFrom_iff M (s.length+N) (val i)).mp hi
      (s.length+n) (by omega) (by omega)
    rw [Nat.add_sub_add_left] at hbad
    exact hbad hprime
  have point (i : Fin (2^N)) :
      (if p (val i) then (1 : ℝ) else 0) + PrimePrefix.Moment.ind A i ≤ 1 := by
    by_cases hp : p (val i) = true
    · simp [hp, PrimePrefix.Moment.ind, exclusive i hp]
    · by_cases ha : i ∈ A <;> simp [hp, PrimePrefix.Moment.ind, ha]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at total
  have mass_eq : PrimePrefix.Moment.mass (PrimePrefix.Block.weight N) A =
      (∑ i : Fin (2^N), PrimePrefix.Moment.ind A i) / 2^N := by
    simp only [PrimePrefix.Moment.mass, PrimePrefix.Moment.expect, PrimePrefix.Block.weight,
      ← Finset.mul_sum, div_eq_mul_inv, mul_comm]
  change survival (avoidsPrimeFrom M) s N ≤ 1 - PrimePrefix.Moment.mass _ A
  rw [frac, mass_eq]
  apply (le_sub_iff_add_le).mpr
  rw [← add_div]
  apply (div_le_iff₀ (show (0:ℝ) < 2^N by positivity)).mpr
  simpa only [one_mul] using total

/-- A uniform positive probability of a later prime hit gives arbitrarily sparse,
explicitly enumerable lists of words avoiding primes from an absolute cutoff. -/
theorem sparse_prime_avoidance (M : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hit : ∀ a : ℕ, ∃ N : ℕ, δ ≤ PrimePrefix.Moment.mass (PrimePrefix.Block.weight N)
      (⋃ n ∈ Finset.Icc M N, PrimePrefix.Block.event a N n))
    (s : List Bool) (k L : ℕ) :
    ∃ n ≥ L, ((extensions s n).filter (avoidsPrimeFrom M)).length * 2^k ≤ 2^n := by
  apply sparse_levels (q := max 0 (1-δ)) (le_max_left _ _)
    (max_lt zero_lt_one (by linarith)) (avoidsPrimeFrom_parent M) _ s k L
  intro t
  obtain ⟨n, hn⟩ := hit (bitsNat t)
  exact ⟨n, ((survival_le_one_sub_hit_mass M t n).trans
    (sub_le_sub_left hn 1)).trans (le_max_right _ _)⟩

end PrimePrefixes

end

section

namespace PrimePrefixes

/-- Integer division of the dyadic floor discards the last d binary digits. -/
theorem dyadic_floor_div (x : ℝ) (k d : ℕ) :
    ⌊(2:ℝ)^(k+d)*x⌋₊ / 2^d = ⌊(2:ℝ)^k*x⌋₊ := by
  rw [← Nat.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  congr 1
  field_simp

/-- The length-n dyadic floor belongs to the full list of n-bit words. -/
theorem exists_floor_word {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    ∃ w ∈ extensions [] n, w.length = n ∧ bitsNat w = ⌊(2:ℝ)^n*x⌋₊ := by
  have hsmall : ⌊(2:ℝ)^n*x⌋₊ < 2^n := by
    apply (Nat.floor_lt (by positivity)).mpr
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_lt_mul_of_pos_left hx' (by positivity)).trans_eq (mul_one _)
  have hmem : ⌊(2:ℝ)^n*x⌋₊ ∈ (extensions [] n).map bitsNat := by
    rw [map_bitsNat_extensions, bitsNat_nil, Nat.zero_mul, ← List.range_eq_range']
    exact List.mem_range.mpr hsmall
  obtain ⟨w,hw,hvalue⟩ := List.mem_map.mp hmem
  exact ⟨w,hw,by simpa using length_of_mem_extensions hw,hvalue⟩

theorem floor_word_take {x : ℝ} {n k : ℕ} {w : List Bool} (hlen : w.length = n)
    (hword : bitsNat w = ⌊(2:ℝ)^n*x⌋₊) (hk : k ≤ n) :
    bitsNat (w.take k) = ⌊(2:ℝ)^k*x⌋₊ := by
  have hn : n = k+(n-k) := by omega
  rw [bitsNat_take_of_length (hlen.trans hn), hword]
  conv_lhs => rw [show (2:ℝ)^n*x = 2^(k+(n-k))*x by rw [← hn]]
  exact dyadic_floor_div x k (n-k)

/-- One cutoff applies to the prefixes of every dyadic floor word for this real. -/
theorem finite_prime_floors_avoid {x : ℝ}
    (h : {k : ℕ | (⌊(2:ℝ)^k*x⌋₊).Prime}.Finite) :
    ∃ M : ℕ, ∀ {n : ℕ} {w : List Bool}, w.length = n → bitsNat w = ⌊(2:ℝ)^n*x⌋₊ →
      ∀ k, M ≤ k → k ≤ n → ¬ (bitsNat (w.take k)).Prime := by
  obtain ⟨m, hm⟩ := h.bddAbove
  refine ⟨m+1, fun hn hw k hk hkn => ?_⟩
  rw [floor_word_take hn hw hkn]
  intro hp
  have hkm := hm (show k ∈ {i : ℕ | (⌊(2:ℝ)^i*x⌋₊).Prime} from hp)
  omega

end PrimePrefixes

end

section

namespace PrimePrefixes

/-- Every finite dyadic prefix survives the same no-prime test if only finitely many
of the real's prefix floors are prime. -/
theorem finite_prime_floors_bad_words {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (h : {k : ℕ | (⌊(2:ℝ)^k*x⌋₊).Prime}.Finite) :
    ∃ M : ℕ, ∀ n : ℕ, ∃ w ∈ extensions [] n,
      w.length = n ∧ bitsNat w = ⌊(2:ℝ)^n*x⌋₊ ∧ avoidsPrimeFrom M w = true := by
  obtain ⟨M, hM⟩ := finite_prime_floors_avoid h
  refine ⟨M, fun n => ?_⟩
  obtain ⟨w,hw,hn,hv⟩ := exists_floor_word hx hx' n
  refine ⟨w,hw,hn,hv,(avoidsPrimeFrom_iff M w).mpr (fun k hk hkn => ?_)⟩
  exact hM hn hv k hk (hn ▸ hkn)

/-- Direct coverage hypothesis for the sparse-level decoder. -/
theorem finite_prime_floors_mem_bad_level {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (h : {k : ℕ | (⌊(2:ℝ)^k*x⌋₊).Prime}.Finite) :
    ∃ M : ℕ, ∀ n : ℕ, ⌊(2:ℝ)^n*x⌋₊ ∈
      ((extensions [] n).filter (avoidsPrimeFrom M)).map bitsNat := by
  obtain ⟨M,hM⟩ := finite_prime_floors_bad_words hx hx' h
  refine ⟨M, fun n => ?_⟩
  obtain ⟨w,hw,_,hv,hb⟩ := hM n
  exact List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,hb⟩,hv⟩

end PrimePrefixes

end

section

/-
Copyright (c) 2024 Alexey Milovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Milovanov

The prefix filtering, unary tagging, and uniform computability proofs below are
adapted from Alexey Milovanov's kolmogorov-complexity-lean,
revision 76a956bbe7bffdb9b51e4017cf7ac5f2bd2370c2. The selected declarations
come from Core/Basic, Core/Invariance, Core/UniversalDecompressor,
Prefix/Basic, Prefix/Machine, Prefix/Encoding, Prefix/Combinators, Prefix/Optimal,
and Prefix/OptimalExistence. They have been condensed into this namespace.
The final argument specializes the conditional machine to the empty context
and proves the program-by-program simulation in the statement's notation.
-/
namespace OMA.S_mse_2285471.Machine

open List

abbrev BitString := List Bool

abbrev Map := BitString × BitString →. BitString

abbrev isDecompressor (D : Map) : Prop := Partrec D

abbrev produces (D : Map) (p y x : BitString) : Prop := x ∈ D (p, y)

def IsPrefixFree (S : Set BitString) : Prop :=
  ∀ ⦃p : BitString⦄, p ∈ S → ∀ ⦃q : BitString⦄, q ∈ S → p <+: q → p = q

def domainAt (M : Map) (y : BitString) : Set BitString :=
  {p | (M (p, y)).Dom}

def IsPrefixMachine (M : Map) : Prop :=
  ∀ y, IsPrefixFree (domainAt M y)

def IsPrefixDecompressor (M : Map) : Prop :=
  isDecompressor M ∧ IsPrefixMachine M

/-- A prefix decompressor is, in particular, a decompressor. -/
theorem IsPrefixDecompressor.isDecompressor {M : Map}
    (h : IsPrefixDecompressor M) : isDecompressor M :=
  h.1

/-- A prefix decompressor is, in particular, a prefix machine. -/
theorem IsPrefixDecompressor.isPrefixMachine {M : Map}
    (h : IsPrefixDecompressor M) : IsPrefixMachine M :=
  h.2

lemma exists_code_of_isDecompressor (D : Map) (hD : isDecompressor D) :
    ∃ code : Nat.Partrec.Code, ∀ p y,
      (code.eval (Encodable.encode (p, y))).map
        (fun r => (Encodable.decode r : Option BitString).getD []) = D (p, y) := by
  obtain ⟨code, hc⟩ := Nat.Partrec.Code.exists_code.mp hD
  exact ⟨code, fun p y => by
    ext out
    rw [hc]
    simp [Encodable.encodek]⟩

lemma takeWhile_id_length_eq_findIdx (s : List Bool) :
    (s.takeWhile id).length = s.findIdx (fun b => !b) := by
  induction s with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | false => simp [List.findIdx_cons]
    | true =>
      simp only [List.takeWhile_cons, id_eq, List.findIdx_cons]; simp [ih]

def natCode (n : ℕ) : BitString := List.replicate n true ++ [false]

/-- The unary code of `n` has length `n + 1`. -/
@[simp] theorem length_natCode (n : ℕ) : (natCode n).length = n + 1 := by
  simp [natCode]

theorem natCode_prefix_iff {m n : ℕ} : natCode m <+: natCode n ↔ m = n := by
  constructor
  · intro h
    have hle : m ≤ n := by
      have hlen := h.length_le
      rw [length_natCode, length_natCode] at hlen
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    suffices hk : k = 0 by omega
    by_contra hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    simp only [natCode, List.replicate_add, List.append_assoc,
      List.prefix_append_right_inj] at h
    -- `h : [false] <+: replicate (j + 1) true ++ [false]`
    obtain ⟨t, ht⟩ := h
    rw [List.replicate_succ] at ht
    simp at ht
  · rintro rfl
    exact List.prefix_refl _

@[simp] theorem length_takeWhile_natCode_append (n : ℕ) (p : BitString) :
    ((natCode n ++ p).takeWhile id).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((natCode n ++ p).takeWhile id).length + 1 = n + 1
    omega

/-- Dropping the unary tag: discarding the first `n + 1` bits of `natCode n ++ p`
(the `n` ones plus the terminating `false`) recovers the tail `p`. -/
@[simp] theorem drop_natCode_append (n : ℕ) (p : BitString) :
    (natCode n ++ p).drop (n + 1) = p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (natCode n ++ p).drop (n + 1) = p
    exact ih


/-- The **tagged union** of a family `M : ℕ → Map`. On program `p` in context
`y`, it reads the index `i` as the length of the leading run of `true`s, then runs
`M i` on the bits after the unary tag `1ⁱ0`. The guard `i < p.length` ensures the
tag is actually terminated by a `false`: an all-`true` program (`replicate n true`,
which is `natCode n` without its trailing `0`) never halts. That guard is what
keeps the construction prefix-free. -/
def taggedUnion (M : ℕ → Map) : Map := fun pr =>
  if (pr.1.takeWhile id).length < pr.1.length then
    M ((pr.1.takeWhile id).length) (pr.1.drop ((pr.1.takeWhile id).length + 1), pr.2)
  else Part.none


/-- If the leading `true`-run of `p` is strictly shorter than `p` (so `p` is not
all-`true`), then `p` splits as the unary tag for that run length followed by the
remaining bits. This is the combinatorial inverse of the unary tagging. -/
theorem eq_natCode_append_drop {p : BitString}
    (hlt : (p.takeWhile id).length < p.length) :
    p = natCode (p.takeWhile id).length ++ p.drop ((p.takeWhile id).length + 1) := by
  set i := (p.takeWhile id).length with hi
  have happ : p.takeWhile id ++ p.dropWhile id = p := takeWhile_append_dropWhile
  -- The leading run is a block of `true`s.
  have htw : p.takeWhile id = List.replicate i true := by
    rw [List.eq_replicate_iff]
    refine ⟨hi.symm, ?_⟩
    intro b hb
    have := List.mem_takeWhile_imp hb
    simpa using this
  -- The remaining bits are nonempty, and their head fails the predicate, i.e. is `false`.
  have hlen : i + (p.dropWhile id).length = p.length := by
    rw [hi, ← List.length_append, happ]
  have hdpos : 0 < (p.dropWhile id).length := by omega
  have hne : p.dropWhile id ≠ [] := List.ne_nil_of_length_pos hdpos
  have hhead : (p.dropWhile id).head hne = false := by
    have := List.head_dropWhile_not id hne
    simpa using this
  have hcons : p.dropWhile id = false :: (p.dropWhile id).tail := by
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [hhead]
  -- Reassemble `p = natCode i ++ tail`.
  have hp_eq : p = natCode i ++ (p.dropWhile id).tail := by
    conv_lhs => rw [← happ, htw, hcons]
    simp [natCode, List.append_assoc]
  -- And the explicit drop recovers that same tail.
  have hdrop : p.drop (i + 1) = (p.dropWhile id).tail := by
    conv_lhs => rw [hp_eq]
    rw [drop_natCode_append]
  rw [hdrop]
  exact hp_eq

/-- If `taggedUnion M` halts on `p` in context `y`, then `p` parses as a unary tag
`natCode i` followed by a tail `q` on which the `i`-th machine `M i` halts. -/
theorem taggedUnion_dom_decompose {M : ℕ → Map} {p y : BitString}
    (h : (taggedUnion M (p, y)).Dom) :
    ∃ i q, p = natCode i ++ q ∧ (M i (q, y)).Dom := by
  by_cases hlt : (p.takeWhile id).length < p.length
  · refine ⟨(p.takeWhile id).length, p.drop ((p.takeWhile id).length + 1),
      eq_natCode_append_drop hlt, ?_⟩
    have heq : taggedUnion M (p, y)
        = M ((p.takeWhile id).length) (p.drop ((p.takeWhile id).length + 1), y) := by
      simp only [taggedUnion]
      rw [if_pos hlt]
    rwa [heq] at h
  · exfalso
    have heq : taggedUnion M (p, y) = Part.none := by
      simp only [taggedUnion]
      rw [if_neg hlt]
    rw [heq] at h
    exact h


/-- **Gluing lemma.** If every `M i` is a prefix machine, then the tagged union
`taggedUnion M` is a prefix machine. Two halting tagged programs in a prefix
relation must carry comparable unary tags, hence (by prefix-freeness of the unary
code) the *same* tag `i`; cancelling the common tag reduces the prefix relation to
one between halting programs of `M i`, which prefix-freeness of `M i`'s domain
forces to be equal. -/
theorem taggedUnion_isPrefixMachine {M : ℕ → Map}
    (hM : ∀ i, IsPrefixMachine (M i)) :
    IsPrefixMachine (taggedUnion M) := by
  intro y p hp q hq hpre
  obtain ⟨i, a, hpa, hai⟩ := taggedUnion_dom_decompose hp
  obtain ⟨j, b, hqb, hbj⟩ := taggedUnion_dom_decompose hq
  subst hpa
  subst hqb
  -- The two unary tags are both prefixes of the longer program, hence comparable,
  -- hence equal by prefix-freeness of the unary code.
  have hi_pre : natCode i <+: natCode j ++ b :=
    (List.prefix_append (natCode i) a).trans hpre
  have hij : i = j := by
    rcases List.prefix_or_prefix_of_prefix hi_pre (List.prefix_append (natCode j) b) with hc | hc
    · exact natCode_prefix_iff.mp hc
    · exact (natCode_prefix_iff.mp hc).symm
  subst hij
  -- Cancel the common tag and apply prefix-freeness of `M i`'s domain.
  have hab : a <+: b := (List.prefix_append_right_inj (natCode i)).mp hpre
  have : a = b := hM i y hai hbj hab
  rw [this]


/-- **Simulation.** Prepending the unary tag `natCode i` makes `taggedUnion M`
reproduce the behaviour of `M i`: whatever `M i` produces from `q`, the tagged
program `natCode i ++ q` produces under `taggedUnion M`. -/
theorem taggedUnion_produces_natCode {M : ℕ → Map} {i : ℕ} {q y x : BitString}
    (h : produces (M i) q y x) :
    produces (taggedUnion M) (natCode i ++ q) y x := by
  have hlt : i < (natCode i ++ q).length := by
    simp only [List.length_append, length_natCode]; omega
  have heq : taggedUnion M (natCode i ++ q, y) = M i (q, y) := by
    simp only [taggedUnion, length_takeWhile_natCode_append, drop_natCode_append]
    rw [if_pos hlt]
  change x ∈ taggedUnion M (natCode i ++ q, y)
  rw [heq]
  exact h

open Nat.Partrec (Code)


/-- The candidate program (if any) "appearing" at dovetail index `n` in context
`y` for the fixed code `c`: decode `n.unpair.1` to a program `p`, and accept it
iff `c` halts on `(p, y)` within `n.unpair.2 + 1` steps. -/
def appearsAt (c : Code) (y : BitString) (n : ℕ) : Option BitString :=
  (Encodable.decode n.unpair.1 : Option BitString).bind fun p =>
    if (Code.evaln (n.unpair.2 + 1) c (Encodable.encode (p, y))).isSome then
      some p
    else
      none

/-- The local prefix-freeness test at index `n`: the program appearing at `n`
(if any) must not be a distinct prefix-comparable competitor of `p`. -/
def goodAt (c : Code) (y p : BitString) (n : ℕ) : Bool :=
  match appearsAt c y n with
  | none => true
  | some q => decide ¬ (q ≠ p ∧ (q <+: p ∨ p <+: q))

/-- The accumulated acceptance test over the first `N` dovetail indices: every
program appearing strictly before index `N` passes the local test against `p`. -/
def acceptBefore (c : Code) (y p : BitString) (N : ℕ) : Bool :=
  (List.range N).foldr (fun n acc => goodAt c y p n && acc) true

/-- The **prefix-filtered machine** of a code `c`. On `(p, y)` it searches for the
first index `N` at which `p` appears (diverging if `p` never halts), checks that no
earlier-appearing comparable competitor exists (`acceptBefore`), and if so returns
the decoded output of `c`; otherwise it diverges. -/
def prefixFiltered (c : Code) : Map := fun pr =>
  (Nat.rfind fun n => Part.some (decide (appearsAt c pr.2 n = some pr.1))).bind fun N =>
    bif acceptBefore c pr.2 pr.1 N then
      (c.eval (Encodable.encode pr)).map
        (fun r => (Encodable.decode r : Option BitString).getD [])
    else
      Part.none


/-- If a program appears at index `n`, it is exactly the decoding of `n.unpair.1`. -/
theorem appearsAt_eq_some_decode {c : Code} {y : BitString} {n : ℕ} {p : BitString}
    (h : appearsAt c y n = some p) :
    (Encodable.decode n.unpair.1 : Option BitString) = some p := by
  unfold appearsAt at h
  cases hd : (Encodable.decode n.unpair.1 : Option BitString) with
  | none => rw [hd] at h; simp at h
  | some p' => rw [hd] at h; simp only [Option.bind] at h; split at h <;> simp_all

/-- If a program appears at index `n`, then `c` halts on it within the recorded
step bound. -/
theorem appearsAt_isSome {c : Code} {y : BitString} {n : ℕ} {p : BitString}
    (h : appearsAt c y n = some p) :
    (Code.evaln (n.unpair.2 + 1) c (Encodable.encode (p, y))).isSome = true := by
  have hd := appearsAt_eq_some_decode h
  unfold appearsAt at h
  rw [hd] at h
  simp only [Option.bind] at h
  split at h
  · assumption
  · simp at h

/-- If a program appears at some index, then `c` halts on it. -/
theorem appearsAt_eval_dom {c : Code} {y : BitString} {n : ℕ} {p : BitString}
    (h : appearsAt c y n = some p) :
    (c.eval (Encodable.encode (p, y))).Dom := by
  have hs := appearsAt_isSome h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  exact Part.dom_iff_mem.mpr ⟨x, Nat.Partrec.Code.evaln_complete.mpr ⟨_, hx⟩⟩

/-- A program appears at some index iff `c` halts on it. -/
theorem exists_appearsAt_iff_eval_dom {c : Code} {y p : BitString} :
    (∃ n, appearsAt c y n = some p) ↔ (c.eval (Encodable.encode (p, y))).Dom := by
  constructor
  · rintro ⟨n, hn⟩; exact appearsAt_eval_dom hn
  · intro h
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp h
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    refine ⟨Nat.pair (Encodable.encode p) k, ?_⟩
    unfold appearsAt
    simp only [Nat.unpair_pair, Encodable.encodek]
    have hh : (Code.evaln (k + 1) c (Encodable.encode (p, y))).isSome = true := by
      rw [Option.isSome_iff_exists]
      exact ⟨x, Nat.Partrec.Code.evaln_mono (Nat.le_succ k) hk⟩
    change (if (Code.evaln (k + 1) c (Encodable.encode (p, y))).isSome then some p else none)
        = some p
    rw [if_pos hh]


/-- A conjunctive `foldr` over a list is `true` iff each entry is `true`. -/
private theorem foldr_and_true_iff (l : List ℕ) (f : ℕ → Bool) :
    (l.foldr (fun n acc => f n && acc) true) = true ↔ ∀ n ∈ l, f n = true := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

/-- `acceptBefore` holds iff every index below `N` passes the local test. -/
theorem acceptBefore_eq_true_iff {c : Code} {y p : BitString} {N : ℕ} :
    acceptBefore c y p N = true ↔ ∀ n < N, goodAt c y p n = true := by
  unfold acceptBefore
  rw [foldr_and_true_iff]
  simp [List.mem_range]

/-- The local test fails at `n` exactly when a distinct comparable competitor of
`p` appears at `n`. -/
theorem goodAt_eq_false_iff {c : Code} {y p : BitString} {n : ℕ} :
    goodAt c y p n = false ↔
      ∃ q, appearsAt c y n = some q ∧ q ≠ p ∧ (q <+: p ∨ p <+: q) := by
  unfold goodAt
  cases h : appearsAt c y n with
  | none => simp
  | some q =>
    constructor
    · intro hf
      refine ⟨q, rfl, ?_⟩
      simp only [decide_eq_false_iff_not, not_not] at hf
      exact hf
    · rintro ⟨q', hq', hne, hcomp⟩
      obtain rfl := Option.some.inj hq'
      simp only [decide_eq_false_iff_not, not_not]
      exact ⟨hne, hcomp⟩


/-- Membership in `prefixFiltered c (p, y)`: there is a first appearance index `N`
of `p`, no earlier comparable competitor exists, and the output is the decoded
result of `c`. -/
theorem mem_prefixFiltered_iff {c : Code} {p y x : BitString} :
    x ∈ prefixFiltered c (p, y) ↔
      ∃ N, (appearsAt c y N = some p ∧ ∀ m < N, appearsAt c y m ≠ some p) ∧
        acceptBefore c y p N = true ∧
        x ∈ (c.eval (Encodable.encode (p, y))).map
              (fun r => (Encodable.decode r : Option BitString).getD []) := by
  unfold prefixFiltered
  rw [Part.mem_bind_iff]
  constructor
  · rintro ⟨N, hfind, hmem⟩
    have hfind' := Nat.mem_rfind.mp hfind
    have hNmem := hfind'.1
    have hNdec : decide (appearsAt c y N = some p) = true := by
      rw [Part.mem_some_iff] at hNmem
      exact hNmem.symm
    have hN : appearsAt c y N = some p := of_decide_eq_true hNdec
    have hlt : ∀ m < N, appearsAt c y m ≠ some p := by
      intro m hm
      have hmFalse := hfind'.2 hm
      rw [Part.mem_some_iff] at hmFalse
      exact of_decide_eq_false hmFalse.symm
    refine ⟨N, ⟨hN, hlt⟩, ?_⟩
    cases hb : acceptBefore c y p N with
    | true => rw [hb] at hmem; exact ⟨rfl, by simpa using hmem⟩
    | false => rw [hb] at hmem; simp at hmem
  · rintro ⟨N, ⟨hN, hlt⟩, hacc, hmem⟩
    have hNmem : true ∈ Part.some (decide (appearsAt c y N = some p)) := by
      rw [Part.mem_some_iff]
      exact (decide_eq_true hN).symm
    have hltmem : ∀ {m}, m < N →
        false ∈ Part.some (decide (appearsAt c y m = some p)) := by
      intro m hm
      rw [Part.mem_some_iff]
      exact (decide_eq_false (hlt m hm)).symm
    have hfind : N ∈ Nat.rfind
        (fun n => Part.some (decide (appearsAt c y n = some p))) :=
      Nat.mem_rfind.mpr ⟨hNmem, hltmem⟩
    refine ⟨N, hfind, ?_⟩
    rw [hacc]
    simpa using hmem


/-- The filtered machine has a prefix-free halting domain in every context. -/
theorem prefixFiltered_isPrefixMachine (c : Code) :
    IsPrefixMachine (prefixFiltered c) := by
  intro y p hp q hq hpre
  by_contra hne
  obtain ⟨xp, hxp⟩ := Part.dom_iff_mem.mp hp
  obtain ⟨Np, ⟨hNp, _⟩, haccp, _⟩ := mem_prefixFiltered_iff.mp hxp
  obtain ⟨xq, hxq⟩ := Part.dom_iff_mem.mp hq
  obtain ⟨Nq, ⟨hNq, _⟩, haccq, _⟩ := mem_prefixFiltered_iff.mp hxq
  have hNneq : Np ≠ Nq := by
    intro h; rw [h] at hNp; rw [hNp] at hNq; exact hne (Option.some.inj hNq)
  rcases lt_or_gt_of_ne hNneq with hlt | hgt
  · have hgood := (acceptBefore_eq_true_iff.mp haccq) Np hlt
    have hbad : goodAt c y q Np = false := by
      rw [goodAt_eq_false_iff]; exact ⟨p, hNp, hne, Or.inl hpre⟩
    rw [hbad] at hgood; simp at hgood
  · have hgood := (acceptBefore_eq_true_iff.mp haccp) Nq hgt
    have hbad : goodAt c y p Nq = false := by
      rw [goodAt_eq_false_iff]; exact ⟨q, hNq, fun h => hne h.symm, Or.inr hpre⟩
    rw [hbad] at hgood; simp at hgood


/-- If `c` codes a map `M` whose halting domain is prefix-free, the filter is the
identity on `M`. -/
theorem prefixFiltered_eq_of_isPrefixDecompressor {M : Map} (c : Code)
    (hM : IsPrefixDecompressor M)
    (hc : ∀ p y,
      (c.eval (Encodable.encode (p, y))).map
        (fun r => (Encodable.decode r : Option BitString).getD []) = M (p, y)) :
    prefixFiltered c = M := by
  funext pr
  obtain ⟨p, y⟩ := pr
  apply Part.ext
  intro x
  rw [mem_prefixFiltered_iff, ← hc p y]
  constructor
  · rintro ⟨N, _, _, hmem⟩; exact hmem
  · intro hmem
    obtain ⟨a, ha, _⟩ := (Part.mem_map_iff _).mp hmem
    have hpdom : (c.eval (Encodable.encode (p, y))).Dom := Part.dom_iff_mem.mpr ⟨a, ha⟩
    have h_ex : ∃ n, appearsAt c y n = some p := exists_appearsAt_iff_eval_dom.mpr hpdom
    classical
    refine ⟨Nat.find h_ex, ⟨Nat.find_spec h_ex, fun m hm => Nat.find_min h_ex hm⟩, ?_, hmem⟩
    rw [acceptBefore_eq_true_iff]
    intro n hn
    by_contra hbad
    rw [Bool.not_eq_true] at hbad
    obtain ⟨q, hq_app, hqne, hcomp⟩ := goodAt_eq_false_iff.mp hbad
    have hqdom_eval : (c.eval (Encodable.encode (q, y))).Dom := appearsAt_eval_dom hq_app
    have hqdom : (M (q, y)).Dom := by
      rw [← hc q y]
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hqdom_eval
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hv⟩
    have hpdomM : (M (p, y)).Dom := by
      rw [← hc p y]
      obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hpdom
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hv⟩
    have hpref := hM.isPrefixMachine y
    have hqmem : q ∈ domainAt M y := hqdom
    have hpmem : p ∈ domainAt M y := hpdomM
    rcases hcomp with h1 | h2
    · exact hqne (hpref hqmem hpmem h1)
    · exact hqne (hpref hpmem hqmem h2).symm


/-- Equality of two values is a primitive recursive predicate (as a `Bool`). -/
private theorem primrec_decide_eq {α} [Primcodable α] [DecidableEq α] :
    Primrec (fun p : α × α => decide (p.1 = p.2)) := by
  obtain ⟨inst, h⟩ := (Primrec.eq : PrimrecRel (@Eq α))
  exact h.of_eq (fun p => by congr 1)

/-- `a` is a prefix of `b` iff appending the dropped tail of `b` reconstructs `b`. -/
theorem prefix_iff_append_drop (a b : BitString) :
    a <+: b ↔ a ++ b.drop a.length = b := by
  constructor
  · rintro ⟨t, rfl⟩; simp
  · intro h; exact ⟨b.drop a.length, h⟩

/-- Dropping a prefix of given length from a bit string is primitive recursive. -/
theorem list_drop_primrec :
    Primrec₂ (fun (l : BitString) (n : ℕ) => l.drop n) := by
  have h : (fun (l : BitString) (n : ℕ) => l.drop n)
      = fun l n => Nat.rec l (fun _ ih => ih.tail) n := by
    funext l n
    induction n with
    | zero => rfl
    | succ n ih => rw [← List.tail_drop, ih]
  rw [h]
  exact Primrec.nat_rec' Primrec.snd Primrec.fst
    (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)).to₂

/-- The prefix relation on bitstrings is a primitive recursive predicate. -/
theorem decide_prefix_primrec :
    Primrec (fun ab : BitString × BitString => decide (ab.1 <+: ab.2)) := by
  have happ : Primrec (fun ab : BitString × BitString =>
      ((ab.1 ++ ab.2.drop ab.1.length, ab.2) : BitString × BitString)) :=
    (Primrec.list_append.comp Primrec.fst
      (list_drop_primrec.comp Primrec.snd (Primrec.list_length.comp Primrec.fst))).pair
      Primrec.snd
  exact (primrec_decide_eq.comp happ).of_eq
    (fun ab => decide_eq_decide.mpr (prefix_iff_append_drop ab.1 ab.2).symm)

/-- Decoding a natural number to a bitstring (defaulting to `[]`). -/
def decodeGetD (r : ℕ) : BitString := (Encodable.decode r : Option BitString).getD []

private theorem decodeGetD_computable : Computable decodeGetD := by
  have h : decodeGetD =
      fun r => Option.casesOn (Encodable.decode r : Option BitString) ([] : BitString) id := by
    funext r; unfold decodeGetD; cases (Encodable.decode r : Option BitString) <;> rfl
  rw [h]
  exact Computable.option_casesOn Computable.decode (Computable.const []) Computable.snd.to₂

/-- The local prefix-freeness test as an explicit boolean combination. -/
def goodBool (q p : BitString) : Bool :=
  !((!decide (q = p)) && (decide (q <+: p) || decide (p <+: q)))

private theorem goodBool_eq (q p : BitString) :
    goodBool q p = decide ¬ (q ≠ p ∧ (q <+: p ∨ p <+: q)) := by
  unfold goodBool
  by_cases h1 : q = p <;> by_cases h2 : q <+: p <;> by_cases h3 : p <+: q <;> simp_all

private theorem goodBool_primrec : Primrec₂ goodBool := by
  unfold goodBool
  have hdeq : Primrec (fun s : BitString × BitString => decide (s.1 = s.2)) := primrec_decide_eq
  have hdqp : Primrec (fun s : BitString × BitString => decide (s.1 <+: s.2)) :=
    decide_prefix_primrec
  have hdpq : Primrec (fun s : BitString × BitString => decide (s.2 <+: s.1)) :=
    decide_prefix_primrec.comp (Primrec.snd.pair Primrec.fst)
  have h1 : Primrec (fun s : BitString × BitString => !(decide (s.1 = s.2))) :=
    Primrec.not.comp hdeq
  have h2 : Primrec (fun s : BitString × BitString =>
      decide (s.1 <+: s.2) || decide (s.2 <+: s.1)) := Primrec.or.comp hdqp hdpq
  exact Primrec.not.comp (Primrec.and.comp h1 h2)

/-- `appearsAt` is uniformly primitive recursive in the code, context, and index. -/
theorem appearsAt_uniform_primrec :
    Primrec (fun t : Code × BitString × ℕ => appearsAt t.1 t.2.1 t.2.2) := by
  unfold appearsAt
  have hf : Primrec (fun t : Code × BitString × ℕ =>
      (Encodable.decode t.2.2.unpair.1 : Option BitString)) :=
    Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)))
  have hevaln : Primrec (fun q : (Code × BitString × ℕ) × BitString =>
      Code.evaln (q.1.2.2.unpair.2 + 1) q.1.1 (Encodable.encode (q.2, q.1.2.1))) := by
    have hk : Primrec (fun q : (Code × BitString × ℕ) × BitString => q.1.2.2.unpair.2 + 1) :=
      Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    have hc : Primrec (fun q : (Code × BitString × ℕ) × BitString => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hi : Primrec (fun q : (Code × BitString × ℕ) × BitString =>
        Encodable.encode (q.2, q.1.2.1)) :=
      Primrec.encode.comp
        (Primrec.pair Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    exact Nat.Partrec.Code.primrec_evaln.comp ((hk.pair hc).pair hi)
  have hg : Primrec₂ (fun (t : Code × BitString × ℕ) (p : BitString) =>
      if (Code.evaln (t.2.2.unpair.2 + 1) t.1 (Encodable.encode (p, t.2.1))).isSome then
        some p else none) := by
    have hbool : Primrec (fun q : (Code × BitString × ℕ) × BitString =>
        (Code.evaln (q.1.2.2.unpair.2 + 1) q.1.1 (Encodable.encode (q.2, q.1.2.1))).isSome) :=
      Primrec.option_isSome.comp hevaln
    have hsome : Primrec (fun q : (Code × BitString × ℕ) × BitString =>
        (some q.2 : Option BitString)) := Primrec.option_some.comp Primrec.snd
    have hnone : Primrec (fun _ : (Code × BitString × ℕ) × BitString =>
        (none : Option BitString)) := Primrec.const none
    exact (Primrec.cond hbool hsome hnone).of_eq (fun q => cond_eq_ite _ _ _)
  exact Primrec.option_bind hf hg

/-- `goodAt` rewritten via `goodBool`, suitable for computability. -/
theorem goodAt_eq (c : Code) (y p : BitString) (n : ℕ) :
    goodAt c y p n = Option.casesOn (appearsAt c y n) true (fun q => goodBool q p) := by
  cases h : appearsAt c y n with
  | none => simp [goodAt, h]
  | some q => simp [goodAt, h, goodBool_eq]

/-- `goodAt` is uniformly primitive recursive. -/
theorem goodAt_uniform_primrec :
    Primrec (fun t : Code × BitString × BitString × ℕ =>
      goodAt t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have hmap : Primrec (fun t : Code × BitString × BitString × ℕ =>
      ((t.1, t.2.1, t.2.2.2) : Code × BitString × ℕ)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have happ : Primrec (fun t : Code × BitString × BitString × ℕ =>
      appearsAt t.1 t.2.1 t.2.2.2) :=
    (appearsAt_uniform_primrec.comp hmap).of_eq (fun t => rfl)
  have hgb : Primrec (fun p : BitString × BitString => goodBool p.1 p.2) := goodBool_primrec
  have hpair : Primrec (fun s : (Code × BitString × BitString × ℕ) × BitString =>
      ((s.2, s.1.2.2.1) : BitString × BitString)) :=
    Primrec.snd.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hg : Primrec₂ (fun (t : Code × BitString × BitString × ℕ) (q : BitString) =>
      goodBool q t.2.2.1) := (hgb.comp hpair).of_eq (fun s => rfl)
  have hcase := Primrec.option_casesOn happ (Primrec.const true) hg
  exact hcase.of_eq (fun t => (goodAt_eq t.1 t.2.1 t.2.2.1 t.2.2.2).symm)

/-- `acceptBefore` is uniformly primitive recursive. -/
theorem acceptBefore_uniform_primrec :
    Primrec (fun t : Code × BitString × BitString × ℕ =>
      acceptBefore t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  unfold acceptBefore
  have hf : Primrec (fun t : Code × BitString × BitString × ℕ => List.range t.2.2.2) :=
    Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hgc : Primrec (fun _ : Code × BitString × BitString × ℕ => true) := Primrec.const true
  have hmap : Primrec (fun s : (Code × BitString × BitString × ℕ) × (ℕ × Bool) =>
      ((s.1.1, s.1.2.1, s.1.2.2.1, s.2.1) : Code × BitString × BitString × ℕ)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair
          (Primrec.fst.comp Primrec.snd)))
  have hgoodc : Primrec (fun s : (Code × BitString × BitString × ℕ) × (ℕ × Bool) =>
      goodAt s.1.1 s.1.2.1 s.1.2.2.1 s.2.1) :=
    (goodAt_uniform_primrec.comp hmap).of_eq (fun s => rfl)
  have hh : Primrec₂ (fun (t : Code × BitString × BitString × ℕ) (bs : ℕ × Bool) =>
      goodAt t.1 t.2.1 t.2.2.1 bs.1 && bs.2) :=
    (Primrec.and.comp hgoodc (Primrec.snd.comp Primrec.snd)).of_eq (fun s => rfl)
  exact Primrec.list_foldr hf hgc hh

/-- The filter is uniformly partial recursive in the code and input. -/
theorem prefixFiltered_uniform_partrec :
    Partrec (fun t : Code × BitString × BitString => prefixFiltered t.1 t.2) := by
  have hcheck : Computable₂ (fun (t : Code × BitString × BitString) (n : ℕ) =>
      decide (appearsAt t.1 t.2.2 n = some t.2.1)) := by
    have hmap : Computable (fun s : (Code × BitString × BitString) × ℕ =>
        ((s.1.1, s.1.2.2, s.2) : Code × BitString × ℕ)) :=
      (Computable.fst.comp Computable.fst).pair
        ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)
    have happ : Computable (fun s : (Code × BitString × BitString) × ℕ =>
        appearsAt s.1.1 s.1.2.2 s.2) :=
      ((Primrec.to_comp appearsAt_uniform_primrec).comp hmap).of_eq (fun s => rfl)
    have hsome : Computable (fun s : (Code × BitString × BitString) × ℕ =>
        (some s.1.2.1 : Option BitString)) :=
      Computable.option_some.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
    exact ((Primrec.to_comp primrec_decide_eq).comp (happ.pair hsome)).of_eq (fun s => rfl)
  have hrfind : Partrec (fun t : Code × BitString × BitString =>
      Nat.rfind (fun n => Part.some (decide (appearsAt t.1 t.2.2 n = some t.2.1)))) :=
    Partrec.rfind hcheck.partrec₂
  have hbindfn : Partrec₂ (fun (t : Code × BitString × BitString) (N : ℕ) =>
      bif acceptBefore t.1 t.2.2 t.2.1 N then
        (t.1.eval (Encodable.encode t.2)).map decodeGetD else Part.none) := by
    have hacc : Computable (fun s : (Code × BitString × BitString) × ℕ =>
        acceptBefore s.1.1 s.1.2.2 s.1.2.1 s.2) := by
      have hmap : Computable (fun s : (Code × BitString × BitString) × ℕ =>
          ((s.1.1, s.1.2.2, s.1.2.1, s.2) : Code × BitString × BitString × ℕ)) :=
        (Computable.fst.comp Computable.fst).pair
          ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
            ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
      exact ((Primrec.to_comp acceptBefore_uniform_primrec).comp hmap).of_eq (fun s => rfl)
    have heval : Partrec (fun s : (Code × BitString × BitString) × ℕ =>
        s.1.1.eval (Encodable.encode s.1.2)) :=
      Nat.Partrec.Code.eval_part.comp (Computable.fst.comp Computable.fst)
        (Computable.encode.comp (Computable.snd.comp Computable.fst))
    have hmapp : Partrec (fun s : (Code × BitString × BitString) × ℕ =>
        (s.1.1.eval (Encodable.encode s.1.2)).map decodeGetD) :=
      heval.map (decodeGetD_computable.comp Computable.snd).to₂
    exact Partrec.cond hacc hmapp Partrec.none
  exact hrfind.bind hbindfn

/-- The filtered machine is partial recursive. -/
theorem prefixFiltered_isDecompressor (c : Code) :
    isDecompressor (prefixFiltered c) := by
  have h := prefixFiltered_uniform_partrec.comp
    ((Computable.const c).pair Computable.id)
  exact h

/-- The filtered machine is always a prefix decompressor. -/
theorem prefixFiltered_isPrefixDecompressor (c : Code) :
    IsPrefixDecompressor (prefixFiltered c) :=
  ⟨prefixFiltered_isDecompressor c, prefixFiltered_isPrefixMachine c⟩


/-- Enumerated family of prefix decompressors. -/
def enumeratedPrefixMachine (i : ℕ) : Map :=
  match Encodable.decode i with
  | some c => prefixFiltered c
  | none => fun _ => Part.none

private theorem enumeratedPrefixMachine_isPrefixDecompressor (i : ℕ) :
    IsPrefixDecompressor (enumeratedPrefixMachine i) := by
  unfold enumeratedPrefixMachine
  cases (Encodable.decode i : Option Code) with
  | none =>
    exact ⟨Partrec.none, by
      intro y p hp q hq hpre
      exact False.elim hp⟩
  | some c =>
    exact prefixFiltered_isPrefixDecompressor c

theorem exists_enumeratedPrefixMachine_eq {M : Map} (hM : IsPrefixDecompressor M) :
    ∃ i, enumeratedPrefixMachine i = M := by
  obtain ⟨c, hc⟩ := exists_code_of_isDecompressor M hM.isDecompressor
  use Encodable.encode c
  unfold enumeratedPrefixMachine
  rw [Encodable.encodek]
  exact prefixFiltered_eq_of_isPrefixDecompressor c hM hc

/-- The enumerated family, rewritten as an option-bind on the decoded code. -/
theorem enumeratedPrefixMachine_eq_bind (i : ℕ) (z : BitString × BitString) :
    enumeratedPrefixMachine i z =
      (Part.ofOption (Encodable.decode i : Option Code)).bind
        (fun c => prefixFiltered c z) := by
  unfold enumeratedPrefixMachine
  cases (Encodable.decode i : Option Code) with
  | none => simp
  | some c => simp

/-- The enumerated family is uniformly partial recursive in the index and input. -/
theorem enumeratedPrefixMachine_uniform_partrec :
    Partrec (fun t : ℕ × BitString × BitString => enumeratedPrefixMachine t.1 t.2) := by
  have hrw : (fun t : ℕ × BitString × BitString => enumeratedPrefixMachine t.1 t.2)
      = fun t => (Part.ofOption (Encodable.decode t.1 : Option Code)).bind
          (fun c => prefixFiltered c t.2) :=
    funext fun t => enumeratedPrefixMachine_eq_bind t.1 t.2
  rw [hrw]
  apply Partrec.bind
  · exact Computable.ofOption (Computable.decode.comp Computable.fst)
  · have hmap : Computable (fun s : (ℕ × BitString × BitString) × Code =>
        ((s.2, s.1.2) : Code × BitString × BitString)) :=
      Computable.snd.pair (Computable.snd.comp Computable.fst)
    exact (prefixFiltered_uniform_partrec.comp hmap).of_eq (fun s => rfl)


/-- Strict comparison of naturals is primitive recursive. -/
lemma primrec_decide_nat_lt : Primrec (fun q : ℕ × ℕ => decide (q.1 < q.2)) := by
  obtain ⟨_, h⟩ := Primrec.nat_lt
  exact h.of_eq (fun q => by congr)

/-- A tagged union of a uniformly partial-recursive family is partial recursive. -/
theorem taggedUnion_isDecompressor_of_uniform {M : ℕ → Map}
    (hM : Partrec (fun t : ℕ × BitString × BitString => M t.1 t.2)) :
    isDecompressor (taggedUnion M) := by
  have hidxP : Primrec (fun pr : BitString × BitString => (pr.1.takeWhile id).length) :=
    (Primrec.list_findIdx Primrec.fst (Primrec.not.comp Primrec.snd).to₂).of_eq
      (fun pr => (takeWhile_id_length_eq_findIdx pr.1).symm)
  have hdropP : Primrec (fun pr : BitString × BitString =>
      pr.1.drop ((pr.1.takeWhile id).length + 1)) :=
    list_drop_primrec.comp Primrec.fst (Primrec.succ.comp hidxP)
  have hguard : Computable (fun pr : BitString × BitString =>
      decide ((pr.1.takeWhile id).length < pr.1.length)) :=
    (Primrec.to_comp primrec_decide_nat_lt).comp
      ((Primrec.to_comp hidxP).pair (Primrec.to_comp (Primrec.list_length.comp Primrec.fst)))
  have hcall : Partrec (fun pr : BitString × BitString =>
      M ((pr.1.takeWhile id).length) (pr.1.drop ((pr.1.takeWhile id).length + 1), pr.2)) := by
    have hmap : Computable (fun pr : BitString × BitString =>
        (((pr.1.takeWhile id).length, (pr.1.drop ((pr.1.takeWhile id).length + 1), pr.2)) :
          ℕ × BitString × BitString)) :=
      (Primrec.to_comp hidxP).pair ((Primrec.to_comp hdropP).pair Computable.snd)
    exact (hM.comp hmap).of_eq (fun pr => rfl)
  refine (Partrec.cond hguard hcall Partrec.none).of_eq (fun pr => ?_)
  simp only [taggedUnion]
  by_cases h : (pr.1.takeWhile id).length < pr.1.length <;> simp [h]

/-- The universal prefix machine. -/
def universalPrefixMachine : Map := taggedUnion enumeratedPrefixMachine

/-- The effective tagged union of the enumerated filtered machines is partial
recursive. -/
theorem universalPrefixMachine_isDecompressor :
    isDecompressor universalPrefixMachine :=
  taggedUnion_isDecompressor_of_uniform enumeratedPrefixMachine_uniform_partrec

private theorem universalPrefixMachine_isPrefixDecompressor :
    IsPrefixDecompressor universalPrefixMachine := by
  exact ⟨universalPrefixMachine_isDecompressor,
    taggedUnion_isPrefixMachine
      (fun i => (enumeratedPrefixMachine_isPrefixDecompressor i).isPrefixMachine)⟩

def emptyContextMachine (p : BitString) : Part BitString :=
  universalPrefixMachine (p, [])

theorem emptyContextMachine_optimal : IsOptimalMachine emptyContextMachine := by
  have hU := universalPrefixMachine_isPrefixDecompressor
  constructor
  · constructor
    · exact hU.1.comp (Computable.id.pair (Computable.const []))
    · rintro p q hp hq ⟨tail, htail⟩
      exact hU.2 [] hp hq ⟨tail, htail.symm⟩
  · intro other hOther
    let M : Map := fun z => other z.1
    have hM : IsPrefixDecompressor M := by
      refine ⟨hOther.1.comp Computable.fst, ?_⟩
      intro ctx p hp q hq hpre
      rcases hpre with ⟨suffix, h⟩
      exact hOther.2 p q hp hq ⟨suffix, h.symm⟩
    obtain ⟨i, hi⟩ := exists_enumeratedPrefixMachine_eq hM
    refine ⟨i + 1, ?_⟩
    intro program output h
    refine ⟨natCode i ++ program, ?_, ?_⟩
    · apply taggedUnion_produces_natCode (M := enumeratedPrefixMachine)
      rw [hi]
      exact h
    · simp [Nat.add_comm]

theorem exists_optimalMachine : ∃ machine : List Bool →. List Bool, IsOptimalMachine machine :=
  ⟨emptyContextMachine, emptyContextMachine_optimal⟩

end OMA.S_mse_2285471.Machine

end

section

/-
The unique-decodability proof is adapted from Alexey Milovanov's
KolmogorovMathlib/Prefix/UniquelyDecodable.lean, Apache License 2.0,
revision 76a956bbe7bffdb9b51e4017cf7ac5f2bd2370c2.
-/
namespace OMA.S_mse_2285471.Machine
open InformationTheory
open scoped BigOperators
/-- **The bridge.** A prefix-free set of bitstrings that does *not* contain the empty
string is uniquely decodable: two lists of codewords with equal concatenations are
equal. The proof inducts on the first list, peeling matching heads. Two heads `a`, `b`
in a prefix relation (forced by the common concatenation) must be equal by
prefix-freeness; the empty-string hypothesis rules out a `[]` head meeting an empty
list. -/
theorem IsPrefixFree.uniquelyDecodable {S : Set BitString} (hS : IsPrefixFree S)
    (hnil : [] ∉ S) : UniquelyDecodable S := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ _ h₂ hflat
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      exfalso
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      -- `[] = b ++ bs.flatten` forces `b = []`, contradicting `[] ∉ S`.
      have hb : b = [] := (List.append_eq_nil_iff.mp hflat.symm).1
      exact hnil (hb ▸ h₂ b List.mem_cons_self)
  | cons a as ih =>
    intro L₂ h₁ h₂ hflat
    cases L₂ with
    | nil =>
      exfalso
      simp only [List.flatten_nil, List.flatten_cons] at hflat
      have ha : a = [] := (List.append_eq_nil_iff.mp hflat).1
      exact hnil (ha ▸ h₁ a List.mem_cons_self)
    | cons b bs =>
      simp only [List.flatten_cons] at hflat
      -- `hflat : a ++ as.flatten = b ++ bs.flatten`
      have haS : a ∈ S := h₁ a List.mem_cons_self
      have hbS : b ∈ S := h₂ b List.mem_cons_self
      -- One head is a prefix of the other; prefix-freeness collapses them to equal.
      have hab : a = b := by
        rcases List.append_eq_append_iff.mp hflat with ⟨a', hb_eq, _⟩ | ⟨c', ha_eq, _⟩
        · exact hS haS hbS ⟨a', hb_eq.symm⟩
        · exact (hS hbS haS ⟨c', ha_eq.symm⟩).symm
      subst hab
      have hrest : as.flatten = bs.flatten := List.append_cancel_left hflat
      have htail : as = bs :=
        ih bs (fun w hw => h₁ w (List.mem_cons_of_mem _ hw))
           (fun w hw => h₂ w (List.mem_cons_of_mem _ hw)) hrest
      rw [htail]

noncomputable def haltingWeight (U : BitString →. BitString) (p : BitString) : ℝ := by
  classical exact if (U p).Dom then (1/2 : ℝ)^p.length else 0

theorem haltingWeight_nonneg (U : BitString →. BitString) (p : BitString) :
    0 ≤ haltingWeight U p := by classical unfold haltingWeight; split <;> positivity

theorem haltingWeight_of_mem {U : BitString →. BitString} {p y} (h : y ∈ U p) :
    haltingWeight U p = (1/2 : ℝ)^p.length := by
  classical simp [haltingWeight, Part.dom_iff_mem.mpr ⟨_,h⟩]

theorem finite_kraft (t : Finset BitString) (hp : IsPrefixFree (t : Set BitString)) :
    ∑ p ∈ t, (1/2 : ℝ)^p.length ≤ 1 := by
  classical
  by_cases hn : [] ∈ t
  · have ht : t = {[]} := by
      ext p
      constructor
      · intro h
        simpa using (hp (p := []) hn h List.nil_prefix).symm
      · intro h
        simp only [Finset.mem_singleton] at h
        simpa [h] using hn
    simp [ht]
  · simpa using InformationTheory.kraft_mcmillan_inequality (hp.uniquelyDecodable hn)


theorem haltingWeight_sum_le_one {U : BitString →. BitString} (hU : IsPrefixFreeMachine U)
    (s : Finset BitString) : ∑ p ∈ s, haltingWeight U p ≤ 1 := by
  classical
  let t := s.filter fun p => (U p).Dom
  have hp : IsPrefixFree (t : Set BitString) := by
    rintro p hp q hq ⟨suffix,h⟩
    exact hU.2 p q (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 ⟨suffix,h.symm⟩
  have he : ∑ p ∈ s, haltingWeight U p = ∑ p ∈ t, (1/2 : ℝ)^p.length := by
    simp [t, Finset.sum_filter, haltingWeight]
  rw [he]
  exact finite_kraft t hp

theorem haltingWeight_summable {U : BitString →. BitString} (hU : IsPrefixFreeMachine U) :
    Summable (haltingWeight U) :=
  summable_of_sum_le (haltingWeight_nonneg U) (haltingWeight_sum_le_one hU)

theorem prob_eq_tsum (U : BitString →. BitString) :
    haltingProbability U = ∑' p, haltingWeight U p := rfl

theorem exists_reserved_word : ∃ w : BitString, ∀ p,
    (emptyContextMachine p).Dom → ¬(p <+: w ∨ w <+: p) := by
  let N : Map := fun _ => Part.none
  have hN : IsPrefixDecompressor N := ⟨Partrec.none, fun _ _ h => False.elim h⟩
  obtain ⟨i, hi⟩ := exists_enumeratedPrefixMachine_eq hN
  refine ⟨natCode i, ?_⟩
  intro p hp hcomp
  obtain ⟨j,q,hpq,hjq⟩ := taggedUnion_dom_decompose hp
  rw [hpq] at hcomp
  have hj : j = i := by
    rcases hcomp with h | h
    · exact natCode_prefix_iff.mp ((List.prefix_append _ _).trans h)
    · rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (natCode j) q) with hij | hji
      · exact (natCode_prefix_iff.mp hij).symm
      · exact natCode_prefix_iff.mp hji
  subst j
  rw [hi] at hjq
  exact hjq

theorem optimal_probability_bounds :
    0 ≤ haltingProbability emptyContextMachine ∧ haltingProbability emptyContextMachine < 1 := by
  classical
  obtain ⟨w, hw⟩ := exists_reserved_word
  change 0 ≤ (∑' p, haltingWeight emptyContextMachine p) ∧ (∑' p, haltingWeight emptyContextMachine p) < 1
  refine ⟨tsum_nonneg (haltingWeight_nonneg _), ?_⟩
  have hle : ∑' p, haltingWeight emptyContextMachine p ≤ 1 - (1/2 : ℝ)^w.length := by
    apply Real.tsum_le_of_sum_le (haltingWeight_nonneg _)
    intro s
    let t := s.filter fun p => (emptyContextMachine p).Dom
    have hwt : w ∉ t := by
      intro h
      exact hw w (Finset.mem_filter.mp h).2 (Or.inl (List.prefix_refl _))
    have h : IsPrefixFree (↑(insert w t) : Set BitString) := by
      intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with hpe | hpt
      · rcases Finset.mem_insert.mp hq with hqe | hqt
        · exact hpe.trans hqe.symm
        · exact False.elim (hw q (Finset.mem_filter.mp hqt).2 (Or.inr (hpe ▸ hpq)))
      · rcases Finset.mem_insert.mp hq with hqe | hqt
        · exact False.elim (hw p (Finset.mem_filter.mp hpt).2 (Or.inl (hqe ▸ hpq)))
        · exact emptyContextMachine_optimal.1.2 p q (Finset.mem_filter.mp hpt).2
            (Finset.mem_filter.mp hqt).2 ⟨hpq.choose,hpq.choose_spec.symm⟩
    have hb := finite_kraft _ h
    rw [Finset.sum_insert hwt] at hb
    have he : ∑ p ∈ s, haltingWeight emptyContextMachine p = ∑ p ∈ t, (1/2 : ℝ)^p.length := by
      simp [haltingWeight,t,Finset.sum_filter]
    rw [he]; linarith
  exact hle.trans_lt (sub_lt_self _ (by positivity))

open Nat.Partrec (Code)

abbrev TraceRow := BitString × BitString × ℕ

def rowKeys (L : List TraceRow) : List BitString := L.map Prod.fst

def rowBound (L : List TraceRow) : ℕ := ((rowKeys L).map List.length).sum

def rowNumerator (L : List TraceRow) : ℕ :=
  ((rowKeys L).map fun p => 2 ^ (rowBound L - p.length)).sum

def freshOutput (L : List TraceRow) : BitString :=
  List.replicate (((L.map fun r => r.2.1.length).sum) + 1) false

def rowValid (c : Code) (r : TraceRow) : Prop :=
  Code.evaln r.2.2 c (Encodable.encode r.1) = some (Encodable.encode r.2.1)

def wellFormed (c : Code) (L : List TraceRow) : Prop :=
  (rowKeys L).Nodup ∧ ∀ r ∈ L, rowValid c r

def passes (c : Code) (na : ℕ × ℕ) (L : List TraceRow) : Prop :=
  wellFormed c L ∧ na.2 * 2 ^ rowBound L < 2 ^ na.1 * rowNumerator L + 2 ^ rowBound L

private lemma primrec_sum_nat : Primrec (List.sum : List ℕ → ℕ) := by
  have h : Primrec (fun l : List ℕ => l.foldr (·+·) 0) :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  exact h.of_eq (by intro l; induction l <;> simp_all)

private lemma primrec_two_pow : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  have h : Primrec (fun n : ℕ => (Nat.rec (motive := fun _ => ℕ) 1 (fun _ v => v * 2) n)) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)).to₂
  exact h.of_eq (by intro n; induction n <;> simp_all [pow_succ])

private theorem primrec_rowKeys : Primrec rowKeys :=
  Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂

private theorem primrec_rowBound : Primrec rowBound :=
  primrec_sum_nat.comp (Primrec.list_map primrec_rowKeys (Primrec.list_length.comp Primrec.snd).to₂)

private theorem primrec_rowNumerator : Primrec rowNumerator :=
  primrec_sum_nat.comp (Primrec.list_map primrec_rowKeys
    (primrec_two_pow.comp (Primrec.nat_sub.comp (primrec_rowBound.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd))).to₂)

private theorem primrec_freshOutput : Primrec freshOutput := by
  have h : Primrec (fun L : List TraceRow => (L.map fun r => r.2.1.length).sum + 1) :=
    Primrec.succ.comp (primrec_sum_nat.comp (Primrec.list_map Primrec.id
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to₂))
  have ff : Primrec (fun l : List TraceRow => (List.range (((l.map fun r => r.2.1.length).sum)+1)).map (fun _ => false)) :=
    Primrec.list_map (Primrec.list_range.comp h) (Primrec.const false).to₂
  exact ff.of_eq (by intro l; simp [freshOutput])

private def noRepeats : List BitString → Bool
  | [] => true
  | p :: t => !decide (p ∈ t) && noRepeats t

private lemma noRepeats_iff (l : List BitString) : noRepeats l = true ↔ l.Nodup := by
  induction l <;> simp [noRepeats, *]

private lemma primrec_noRepeats : Primrec noRepeats := by
  have hm : PrimrecRel (fun (t : List BitString) (p : BitString) => p ∈ t) :=
    (PrimrecRel.exists_mem_list (Primrec.eq : PrimrecRel (@Eq BitString))).of_eq (by simp)
  have hh : Primrec (fun q : List BitString × (BitString × List BitString × Bool) =>
      !decide (q.2.1 ∈ q.2.2.1) && q.2.2.2) :=
    Primrec.and.comp (Primrec.not.comp (hm.decide.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd))) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_rec Primrec.id (Primrec.const true) hh.to₂).of_eq
    (by intro l; induction l <;> simp_all [noRepeats])

private lemma primrec_wellFormed (c : Code) : PrimrecPred (wellFormed c) := by
  have hv : PrimrecPred (rowValid c) :=
    Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.snd.comp Primrec.snd).pair (Primrec.const c)).pair (Primrec.encode.comp Primrec.fst)))
      (Primrec.option_some.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))
  have hn : PrimrecPred fun L : List TraceRow => (rowKeys L).Nodup :=
    (Primrec.eq.comp (primrec_noRepeats.comp primrec_rowKeys) (Primrec.const true)).of_eq
      (by intro l; exact noRepeats_iff _)
  exact hn.and hv.forall_mem_list

private lemma primrec_passes (c : Code) : PrimrecRel (passes c) := by
  exact ((primrec_wellFormed c).comp Primrec.snd).and (Primrec.nat_lt.comp
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
      (primrec_two_pow.comp (primrec_rowBound.comp Primrec.snd)))
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (primrec_two_pow.comp (Primrec.fst.comp Primrec.fst))
        (primrec_rowNumerator.comp Primrec.snd))
      (primrec_two_pow.comp (primrec_rowBound.comp Primrec.snd))))

/-- A certificate is sought by its ordinary natural code. -/
noncomputable def probe (c : Code) (na : ℕ × ℕ) (z : ℕ) : Option BitString := by
  classical
  exact (Encodable.decode (α := List TraceRow) z).bind fun rows =>
    if passes c na rows then some (freshOutput rows) else none

noncomputable def prefixDiagonal (c : Code) (na : ℕ × ℕ) : Part BitString :=
  Nat.rfindOpt (probe c na)

theorem partrec_prefixDiagonal (c : Code) : Partrec (prefixDiagonal c) := by
  classical
  apply Partrec.rfindOpt
  apply Primrec.to_comp
  apply Primrec.option_bind (Primrec.decode.comp Primrec.snd)
  apply Primrec.ite
  · exact (primrec_passes c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  · exact Primrec.option_some.comp (primrec_freshOutput.comp Primrec.snd)
  · exact Primrec.const none

theorem probe_spec {c : Code} {na : ℕ × ℕ} {z : ℕ} {out : BitString}
    (h : out ∈ probe c na z) : ∃ L, passes c na L ∧ out = freshOutput L := by
  classical
  unfold probe at h
  cases hd : Encodable.decode (α := List TraceRow) z with
  | none => simp [hd] at h
  | some L =>
    by_cases hp : passes c na L
    · exact ⟨L,hp, by simpa [hd,hp] using h.symm⟩
    · simp [hd,hp] at h

theorem probe_complete {c : Code} {na : ℕ × ℕ} {L : List TraceRow}
    (h : passes c na L) : (prefixDiagonal c na).Dom := by
  classical
  apply Nat.rfindOpt_dom.mpr
  refine ⟨Encodable.encode L, freshOutput L, ?_⟩
  simp [probe,h]

def CodesMachine (c : Code) (U : BitString →. BitString) : Prop :=
  ∀ p y, y ∈ U p ↔ ∃ t, Code.evaln t c (Encodable.encode p) = some (Encodable.encode y)

theorem exists_codesMachine {U : BitString →. BitString} (h : Partrec U) :
    ∃ c, CodesMachine c U := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp h
  refine ⟨c, ?_⟩
  intro p y
  have he : c.eval (Encodable.encode p) = (U p).map Encodable.encode := by
    rw [hc]
    simp
  change y ∈ U p ↔ ∃ t, Encodable.encode y ∈ Code.evaln t c (Encodable.encode p)
  rw [← Code.evaln_complete, he, Part.mem_map_iff]
  constructor
  · intro hy; exact ⟨y,hy,rfl⟩
  · rintro ⟨z,hz,heq⟩
    rwa [Encodable.encode_injective heq] at hz

theorem row_input_mem {c : Code} {L : List TraceRow} {U : BitString →. BitString}
    (hc : CodesMachine c U) (hL : wellFormed c L) {p : BitString} (hp : p ∈ rowKeys L) :
    ∃ y, y ∈ U p ∧ y ≠ freshOutput L := by
  obtain ⟨r,hr,hpr⟩ := List.mem_map.mp hp
  subst p
  refine ⟨r.2.1, (hc _ _).mpr ⟨r.2.2,hL.2 r hr⟩, ?_⟩
  intro h
  have hle : r.2.1.length ≤ (L.map fun r => r.2.1.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : TraceRow => r.2.1.length) hr)
  have he := congrArg List.length h
  simp [freshOutput] at he
  omega

theorem rowNumerator_eq (L : List TraceRow) (h : (rowKeys L).Nodup) :
    (rowNumerator L : ℝ) = 2^(rowBound L) *
      ∑ p ∈ (rowKeys L).toFinset, (1/2 : ℝ)^p.length := by
  rw [Finset.mul_sum]
  rw [rowNumerator, Nat.cast_list_sum, List.map_map, List.sum_toFinset _ h]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  have hle : p.length ≤ rowBound L :=
    List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hp)
  change ((2^(rowBound L - p.length) : ℕ):ℝ) = _
  push_cast
  have he : rowBound L = rowBound L - p.length + p.length := (Nat.sub_add_cancel hle).symm
  conv_rhs => arg 1; rw [he,pow_add]
  rw [div_pow]
  field_simp
  simp

theorem passes_iff_weight {L : List TraceRow} {c : Code} (hL : wellFormed c L) (n a : ℕ) :
    passes c (n,a) L ↔ (a : ℝ) < 2^n *
      (∑ p ∈ (rowKeys L).toFinset, (1/2 : ℝ)^p.length) + 1 := by
  have hd : 0 < (2 : ℝ)^rowBound L := by positivity
  have he := rowNumerator_eq L hL.1
  unfold passes
  simp only [hL,true_and]
  constructor
  · intro h
    have h' : (a : ℝ) * 2^rowBound L < 2^n * (rowNumerator L : ℝ) + 2^rowBound L := by
      exact_mod_cast h
    rw [he] at h'
    apply lt_of_mul_lt_mul_right (a := (2:ℝ)^rowBound L) _ hd.le
    calc
      _ < 2^n * (2^rowBound L * ∑ p ∈ (rowKeys L).toFinset, (1/2:ℝ)^p.length) + 2^rowBound L := h'
      _ = _ := by ring
  · intro h
    have h' := mul_lt_mul_of_pos_right h hd
    have hv : (a : ℝ) * 2^rowBound L < 2^n * (rowNumerator L : ℝ) + 2^rowBound L := by
      rw [he]
      calc
        _ < (2^n * (∑ p ∈ (rowKeys L).toFinset, (1/2:ℝ)^p.length) + 1) * 2^rowBound L := h'
        _ = _ := by ring
    exact_mod_cast hv

theorem exists_trace_above {U : BitString →. BitString} {c : Code} (hc : CodesMachine c U)
    {r : ℝ} (hr : r < haltingProbability U) : ∃ L : List TraceRow, wellFormed c L ∧
      r < ∑ p ∈ (rowKeys L).toFinset, (1/2 : ℝ)^p.length := by
  classical
  have hs : ∃ s : Finset BitString, r < ∑ p ∈ s, haltingWeight U p := by
    by_contra! hn
    exact hr.not_ge (Real.tsum_le_of_sum_le (haltingWeight_nonneg U) hn)
  obtain ⟨s,hs⟩ := hs
  let t := s.filter fun p => (U p).Dom
  let row (p : BitString) : TraceRow :=
    if h : (U p).Dom then (p, (U p).get h, Nat.find ((hc _ _).mp (Part.get_mem h))) else (p, [], 0)
  have hfirst (p) : (row p).1 = p := by simp only [row]; split <;> rfl
  let L := t.toList.map row
  have hkeys : rowKeys L = t.toList := by
    simp [L,rowKeys,List.map_map,Function.comp_def,hfirst]
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · rw [hkeys]; exact t.nodup_toList
  · intro rr hrr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hrr
    have hdom := (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
    simp only [row, dif_pos hdom, rowValid]
    exact Nat.find_spec ((hc _ _).mp (Part.get_mem hdom))
  · rw [hkeys, Finset.toList_toFinset]
    simpa [t, Finset.sum_filter, haltingWeight] using hs

theorem exists_prefix_diagonal {U : List Bool →. List Bool} (hU : IsOptimalMachine U) :
    ∃ D : ℕ × ℕ →. List Bool, Partrec D ∧ ∀ n,
      ∃ out ∈ D (n, ⌊(2:ℝ)^n * haltingProbability U⌋₊),
        ∀ p, out ∈ U p → n ≤ p.length := by
  classical
  obtain ⟨c,hc⟩ := exists_codesMachine hU.1.1
  refine ⟨prefixDiagonal c, partrec_prefixDiagonal c, ?_⟩
  intro n
  let a := ⌊(2:ℝ)^n * haltingProbability U⌋₊
  have powpos : 0 < (2:ℝ)^n := by positivity
  have hprob : 0 ≤ haltingProbability U := tsum_nonneg (haltingWeight_nonneg U)
  have ha : (a : ℝ) ≤ 2^n * haltingProbability U := Nat.floor_le (mul_nonneg powpos.le hprob)
  have ha' : 2^n * haltingProbability U < (a:ℝ) + 1 := Nat.lt_floor_add_one _
  have hr : ((a:ℝ) - 1)/2^n < haltingProbability U := by
    apply (div_lt_iff₀ powpos).mpr
    linarith
  obtain ⟨L,hL,hw⟩ := exists_trace_above hc hr
  have hpassed : passes c (n,a) L :=
    (passes_iff_weight hL n a).mpr (by
      have := (div_lt_iff₀ powpos).mp hw
      linarith)
  have hdom := probe_complete hpassed
  obtain ⟨out,hout⟩ := Part.dom_iff_mem.mp hdom
  refine ⟨out,hout,?_⟩
  obtain ⟨z,hz⟩ := Nat.rfindOpt_spec hout
  obtain ⟨L',hP,ho⟩ := probe_spec hz
  have hL' := hP.1
  have hlow := (passes_iff_weight hL' n a).mp hP
  intro p hp
  by_contra! hshort
  let keys := (rowKeys L').toFinset
  have hnot : p ∉ keys := by
    intro hh
    obtain ⟨y,hy,hdiff⟩ := row_input_mem hc hL' (List.mem_toFinset.mp hh)
    exact hdiff ((Part.mem_unique hy hp).trans ho)
  have hsum : ∑ q ∈ keys, haltingWeight U q = ∑ q ∈ keys, (1/2:ℝ)^q.length := by
    apply Finset.sum_congr rfl
    intro q hq
    obtain ⟨y,hy,_⟩ := row_input_mem hc hL' (List.mem_toFinset.mp hq)
    exact haltingWeight_of_mem hy
  have htotal := (haltingWeight_summable hU.1).sum_le_tsum (insert p keys)
    (fun q _ => haltingWeight_nonneg U q)
  rw [Finset.sum_insert hnot, haltingWeight_of_mem hp, hsum] at htotal
  change (1/2:ℝ)^p.length + ∑ q ∈ keys, (1/2:ℝ)^q.length ≤ haltingProbability U at htotal
  have ht := mul_le_mul_of_nonneg_left htotal powpos.le
  have hlen : 2 * (2:ℝ)^p.length ≤ (2:ℝ)^n := by
    rw [mul_comm, ←pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hshort
  have hpw : 2 ≤ (2:ℝ)^n * (1/2:ℝ)^p.length := by
    rw [div_pow, one_pow, mul_one_div]; exact (le_div_iff₀ (by positivity)).mpr hlen
  change (a:ℝ) < 2^n * (∑ q ∈ keys, (1/2:ℝ)^q.length) + 1 at hlow
  rw [mul_add] at ht
  linarith

end OMA.S_mse_2285471.Machine

end

section

namespace OMA.S_mse_2285471.Machine

/-- Value of a fixed-width payload, most significant bit first. -/
def rankBits (w : List Bool) : ℕ := w.foldl (fun a b => 2*a + b.toNat) 0

theorem rankBits_prim : Primrec rankBits := by
  have hb : Primrec Bool.toNat := (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
    (by intro b; cases b <;> rfl)
  apply Primrec.list_foldl (h := fun (_ : List Bool) (t : ℕ × Bool) => 2*t.1+t.2.toNat) Primrec.id (Primrec.const 0)
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp Primrec.snd))
    (hb.comp (Primrec.snd.comp Primrec.snd))).to₂

theorem rankBits_onto (d j : ℕ) (hj : j < 2^d) : ∃ w : List Bool, w.length = d ∧ rankBits w = j := by
  induction d generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    exact ⟨[], rfl, this.symm⟩
  | succ d ih =>
    have hdiv : j / 2 < 2^d := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hj)
    obtain ⟨w, hw, hv⟩ := ih (j/2) hdiv
    let b := decide (j % 2 = 1)
    refine ⟨w ++ [b], by simp [hw], ?_⟩
    change (w ++ [b]).foldl _ 0 = j
    rw [List.foldl_append]
    change 2 * rankBits w + b.toNat = j
    rw [hv]
    by_cases h : j % 2 = 1
    · simp [b, h]; omega
    · simp [b, h]; omega

theorem twoPow_prim : Primrec (fun n : ℕ => 2^n : ℕ → ℕ) := by
  have h := Primrec.nat_rec₁ 1 (show Primrec₂ (fun (_ : ℕ) (a : ℕ) => a * 2) from
    Primrec.nat_mul.comp Primrec.snd (Primrec.const 2))
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa [Nat.rec, pow_succ] using congrArg (fun x : ℕ => x * 2) ih

/-- A searchable small level: all indices refer to ordinary integer-prefix lists. -/
def LevelFits (L : ℕ → List ℕ) (k n : ℕ) : Prop :=
  2*k+2 ≤ n ∧ (L n).length ≤ 2^(n-2*k-2)

instance (L : ℕ → List ℕ) (k n : ℕ) : Decidable (LevelFits L k n) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem selected_level {L : ℕ → List ℕ} (hL : Computable L)
    (hs : ∀ k, ∃ n, LevelFits L k n) :
    ∃ N : ℕ → ℕ, Computable N ∧ ∀ k, LevelFits L k (N k) := by
  let N (k : ℕ) := Nat.find (hs k)
  have twice : Computable (fun t : ℕ × ℕ => 2*t.1) :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.fst
  have start : Computable (fun t : ℕ × ℕ => 2*t.1 + 2) :=
    Primrec.nat_add.to_comp.comp twice (Computable.const 2)
  have width : Computable (fun t : ℕ × ℕ => t.2-2*t.1-2) :=
    Primrec.nat_sub.to_comp.comp (Primrec.nat_sub.to_comp.comp Computable.snd twice) (Computable.const 2)
  have ck : Computable (fun t : ℕ × ℕ => decide (LevelFits L t.1 t.2)) := by
    apply (Primrec.and.to_comp.comp
      (Primrec.nat_le.decide.to_comp.comp start Computable.snd)
      (Primrec.nat_le.decide.to_comp.comp (Computable.list_length.comp (hL.comp Computable.snd))
        (twoPow_prim.to_comp.comp width))).of_eq
    intro t
    by_cases a : 2*t.1+2 ≤ t.2 <;> by_cases b : (L t.2).length ≤ 2^(t.2-2*t.1-2) <;> simp [LevelFits, a, b]
  have search := Partrec.rfind ck.to₂.partrec₂
  refine ⟨N, search.of_eq_tot ?_, fun k => Nat.find_spec (hs k)⟩
  intro k
  refine Nat.mem_rfind.mpr ⟨?_, fun {m} hm => ?_⟩
  · simpa using Nat.find_spec (hs k)
  · simp [Nat.find_min (hs k) hm]

def tagLen (p : List Bool) := (p.takeWhile id).length
def tailCode (p : List Bool) := p.drop (tagLen p + 1)
def widthAt (N : ℕ → ℕ) (k : ℕ) := N k - 2*k - 2

def sparseDecode (L : ℕ → List ℕ) (N : ℕ → ℕ) (p : List Bool) : Part (ℕ × ℕ) :=
  let k := tagLen p
  if k < p.length ∧ (tailCode p).length = widthAt N k then
    Part.some (N k, ((L (N k))[rankBits (tailCode p)]?).getD 0)
  else Part.none

theorem sparseDecode_partrec {L : ℕ → List ℕ} {N : ℕ → ℕ} (hL : Computable L) (hN : Computable N) :
    Partrec (sparseDecode L N) := by
  have tag : Primrec tagLen := Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)
  have tail : Primrec tailCode := Primrec.list_drop.comp (Primrec.succ.comp tag) Primrec.id
  have wd : Computable (fun p => widthAt N (tagLen p)) := Primrec.nat_sub.to_comp.comp
    (Primrec.nat_sub.to_comp.comp (hN.comp tag.to_comp) (Primrec.nat_mul.to_comp.comp (Computable.const 2) tag.to_comp))
    (Computable.const 2)
  have guard : Computable fun p : List Bool => decide (tagLen p < p.length ∧ (tailCode p).length = widthAt N (tagLen p)) := by
    apply (Primrec.and.to_comp.comp (Primrec.nat_lt.decide.to_comp.comp tag.to_comp Computable.list_length)
      (Primrec.eq.decide.to_comp.comp (Computable.list_length.comp tail.to_comp) wd)).of_eq
    intro p; simp
  have val : Computable fun p => ((L (N (tagLen p)))[rankBits (tailCode p)]?).getD 0 :=
    Computable.option_getD (Computable.list_getElem?.comp (hL.comp (hN.comp tag.to_comp))
      (rankBits_prim.to_comp.comp tail.to_comp)) (Computable.const 0)
  have hg := Computable.cond guard (Computable.option_some.comp ((hN.comp tag.to_comp).pair val)) (Computable.const none)
  apply (Computable.ofOption hg).of_eq
  intro p
  by_cases h : tagLen p < p.length ∧ (tailCode p).length = widthAt N (tagLen p) <;> simp [sparseDecode, h]

theorem sparseDecode_dom {L : ℕ → List ℕ} {N : ℕ → ℕ} {p : List Bool} :
    (sparseDecode L N p).Dom ↔ tagLen p < p.length ∧ (tailCode p).length = widthAt N (tagLen p) := by
  by_cases h : tagLen p < p.length ∧ (tailCode p).length = widthAt N (tagLen p) <;> simp [sparseDecode, h]

theorem sparseDecode_prefix {L : ℕ → List ℕ} {N : ℕ → ℕ} {p q : List Bool}
    (hp : (sparseDecode L N p).Dom) (hq : (sparseDecode L N q).Dom) (h : p <+: q) : p = q := by
  obtain ⟨tp, lp⟩ := sparseDecode_dom.mp hp
  obtain ⟨tq, lq⟩ := sparseDecode_dom.mp hq
  have pform : p = natCode (tagLen p) ++ tailCode p := eq_natCode_append_drop tp
  have qform : q = natCode (tagLen q) ++ tailCode q := eq_natCode_append_drop tq
  have pt : natCode (tagLen p) <+: p := ⟨tailCode p, pform.symm⟩
  have qt : natCode (tagLen q) <+: q := ⟨tailCode q, qform.symm⟩
  have same : tagLen p = tagLen q := by
    rcases List.prefix_or_prefix_of_prefix (pt.trans h) qt with h | h
    · exact natCode_prefix_iff.mp h
    · exact (natCode_prefix_iff.mp h).symm
  apply h.eq_of_length
  have hpl := congrArg List.length pform
  have hql := congrArg List.length qform
  simp only [List.length_append, length_natCode] at hpl hql
  rw [same] at lp hpl
  omega

theorem sparse_decoder {L : ℕ → List ℕ} (hL : Computable L) (hs : ∀ k, ∃ n, LevelFits L k n) :
    ∃ (decode : List Bool →. (ℕ × ℕ)) (N : ℕ → ℕ), Partrec decode ∧
      (∀ p q, (decode p).Dom → (decode q).Dom → p <+: q → p = q) ∧
      ∀ k, LevelFits L k (N k) ∧ ∀ a ∈ L (N k), ∃ p,
        (N k, a) ∈ decode p ∧ p.length ≤ N k - k - 1 := by
  obtain ⟨N, hN, hfit⟩ := selected_level hL hs
  refine ⟨sparseDecode L N, N, sparseDecode_partrec hL hN, fun _ _ => sparseDecode_prefix, ?_⟩
  intro k
  refine ⟨hfit k, ?_⟩
  intro a ha
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem ha
  obtain ⟨w, hw, hv⟩ := rankBits_onto (widthAt N k) j (hj.trans_le (hfit k).2)
  refine ⟨natCode k ++ w, ?_, ?_⟩
  · have pos : tagLen (natCode k ++ w) < (natCode k ++ w).length := by simp [tagLen]; omega
    have t : tagLen (natCode k ++ w) = k := length_takeWhile_natCode_append _ _
    have d : tailCode (natCode k ++ w) = w := by simp [tailCode, t]
    have hlen : k < k + 1 + widthAt N k := by omega
    simp [sparseDecode, t, d, hw, hv, List.getElem?_eq_getElem hj, he, hlen]
  · have := (hfit k).1
    simp only [List.length_append, length_natCode, hw, widthAt]
    omega

end OMA.S_mse_2285471.Machine

end

section

namespace PrimePrefixes

private def bitWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitWords n).map (false :: ·) ++ (bitWords n).map (true :: ·)

private theorem extensions_eq_words (s : List Bool) (n : ℕ) :
    extensions s n = (bitWords n).map (s ++ ·) := by
  induction n generalizing s with
  | zero => simp [extensions, bitWords]
  | succ n ih =>
    simp [extensions, bitWords, ih, List.map_map, List.append_assoc, Function.comp_def]

private theorem bitWords_prim : Primrec bitWords := by
  have prepend (b : Bool) : Primrec (fun L : List (List Bool) => L.map (b :: ·)) :=
    Primrec.list_map Primrec.id ((Primrec.list_cons.comp (Primrec.const b) Primrec.snd).to₂)
  let step := fun (_ : ℕ) (L : List (List Bool)) => L.map (false :: ·) ++ L.map (true :: ·)
  have hs : Primrec₂ step := Primrec.list_append.comp ((prepend false).comp Primrec.snd)
    ((prepend true).comp Primrec.snd)
  apply (Primrec.nat_rec₁ [[]] hs).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Nat.rec, bitWords] using congrArg (step n) ih

theorem bitsNat_prim : Primrec bitsNat := OMA.S_mse_2285471.Machine.rankBits_prim

private theorem prime_prim : PrimrecPred Nat.Prime := by
  have dvdP : PrimrecRel (fun m n : ℕ => m ∣ n) := by
    have hp : PrimrecRel (fun m n : ℕ => n % m = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)
    apply PrimrecRel.of_eq hp
    intro m n
    exact Nat.dvd_iff_mod_eq_zero.symm
  have cond : PrimrecRel (fun m n : ℕ => m ∣ n → m = 1) := by
    have hp : PrimrecRel (fun m n : ℕ => ¬m ∣ n ∨ m = 1) :=
      PrimrecPred.or (PrimrecPred.not dvdP) (Primrec.eq.comp Primrec.fst (Primrec.const 1))
    apply PrimrecRel.of_eq hp
    intro m n
    exact imp_iff_not_or.symm
  exact ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (cond.forall_lt.comp Primrec.id Primrec.id)).of_eq (fun _ => Nat.prime_def_lt.symm)

private theorem avoidsPrimeFrom_pred (M : ℕ) :
    PrimrecPred (fun w => avoidsPrimeFrom M w = true) := by
  have cond : PrimrecRel (fun k (w : List Bool) => k < M ∨ ¬(bitsNat (w.take k)).Prime) :=
    (Primrec.nat_lt.comp Primrec.fst (Primrec.const M)).or
      ((prime_prim.comp (bitsNat_prim.comp Primrec.list_take)).not)
  apply (cond.forall_mem_list.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length))
    Primrec.id).of_eq
  intro w
  simp [avoidsPrimeFrom]

/-- Integer values, in lexicographic order, of words avoiding prime prefixes from M on. -/
def avoidLevel (M n : ℕ) : List ℕ :=
  ((extensions [] n).filter (avoidsPrimeFrom M)).map bitsNat

theorem avoidLevel_computable (M : ℕ) : Computable (avoidLevel M) := by
  have hwords : Primrec (extensions []) := bitWords_prim.of_eq (fun n => by
    simpa using (extensions_eq_words [] n).symm)
  have hf : Primrec (fun n => (extensions [] n).filter (avoidsPrimeFrom M)) := by
    apply ((Primrec.listFilter (avoidsPrimeFrom_pred M)).comp hwords).of_eq
    intro n
    simp
  exact (Primrec.list_map hf ((bitsNat_prim.comp Primrec.snd).to₂)).to_comp

theorem levelFits_of_sparse (M k : ℕ) (h : ∃ n ≥ 2*k+2,
    ((extensions [] n).filter (avoidsPrimeFrom M)).length * 2^(2*k+2) ≤ 2^n) :
    ∃ n, OMA.S_mse_2285471.Machine.LevelFits (avoidLevel M) k n := by
  obtain ⟨n, hn, hc⟩ := h
  refine ⟨n, hn, ?_⟩
  change (avoidLevel M n).length ≤ 2^(n-2*k-2)
  simp only [avoidLevel, List.length_map]
  have he : n = (n-2*k-2) + (2*k+2) := by omega
  conv_rhs at hc => rw [he, pow_add]
  exact Nat.le_of_mul_le_mul_right hc (by positivity)

end PrimePrefixes

end

section

namespace OMA.S_mse_2285471.Machine

/-- An optimal machine's halting probability cannot follow a uniformly computable
sequence of sparse lists at every level. -/
theorem exists_prefix_outside_sparse {U : List Bool →. List Bool}
    (hU : IsOptimalMachine U) {L : ℕ → List ℕ} (hL : Computable L)
    (hs : ∀ k, ∃ n, LevelFits L k n) :
    ∃ n, ⌊(2 : ℝ)^n * haltingProbability U⌋₊ ∉ L n := by
  classical
  by_contra! hin
  obtain ⟨D, hD, hdiag⟩ := exists_prefix_diagonal hU
  obtain ⟨decode, N, hdec, hfree, hlevels⟩ := sparse_decoder hL hs
  let combine (p : List Bool) := (decode p).bind D
  have hcombine : IsPrefixFreeMachine combine := by
    constructor
    · exact hdec.bind (hD.comp Computable.snd).to₂
    · rintro p q hp hq ⟨tail, ht⟩
      exact hfree p q (Part.bind_dom.mp hp).choose (Part.bind_dom.mp hq).choose ⟨tail, ht.symm⟩
  obtain ⟨c, hc⟩ := hU.2 combine hcombine
  obtain ⟨hsize, compress⟩ := hlevels c
  obtain ⟨p, hp, hlen⟩ := compress _ (hin (N c))
  obtain ⟨out, hout, hlong⟩ := hdiag (N c)
  have hh : out ∈ combine p := Part.mem_bind_iff.mpr ⟨_, hp, hout⟩
  obtain ⟨q, hq, hqsize⟩ := hc p out hh
  have hlarge := hlong q hq
  have hlevel := hsize.1
  omega

end OMA.S_mse_2285471.Machine

end

section

open Filter
open scoped Asymptotics Topology BigOperators
namespace PrimePrefixes

/-- The computable no-hit tree has arbitrarily sparse levels, at every cutoff. -/
theorem prime_free_levels_sparse
    (pnt : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] (fun x => x / Real.log x))
    (M k N : ℕ) : ∃ n ≥ N, ((extensions [] n).filter (avoidsPrimeFrom M)).length * 2^k ≤ 2^n := by
  let K : ℝ := 1/8
  let C : ℝ := 40000 / Real.log 2
  have hK : 0 < K := by norm_num [K]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let δ := PrimePrefix.Moment.uniformMass K C
  have hδ : 0 < δ := PrimePrefix.Moment.uniformMass_pos hK hC
  apply sparse_prime_avoidance M hδ _ [] k N
  intro a
  have lower (a : ℕ) : ∀ᶠ n : ℕ in atTop,
      K / ((n:ℝ)+1) ≤ PrimePrefix.Block.avg a n PrimePrefix.Block.primeFlag := by
    filter_upwards [PrimePrefix.eventual_prime_extensions_lower pnt 0 a] with n hn
    simpa [K, PrimePrefix.Block.avg_prime] using hn
  have upper (b d : ℕ) (hd : 0 < d) :
      PrimePrefix.Block.avg b d PrimePrefix.Block.primeFlag ≤ C / d := by
    simpa only [C, PrimePrefix.Block.avg_prime, OmegaPrimes.primeExtensions] using
      OmegaPrimes.primeExtensions_bound b d hd
  exact (PrimePrefix.Block.eventually_hit_block hK hC lower upper a M).exists

end PrimePrefixes

end

section

/-- Every optimal-machine halting probability in the unit interval avoids the computable
null classes of binary sequences with no prime prefixes after a specified cutoff. -/
theorem OMA.solution : type_of% @OMA.S_mse_2285471.main := by
  let U := OMA.S_mse_2285471.Machine.emptyContextMachine
  have opt : OMA.S_mse_2285471.IsOptimalMachine U := OMA.S_mse_2285471.Machine.emptyContextMachine_optimal
  refine ⟨U,opt,?_⟩
  intro finite
  obtain ⟨h₀,h₁⟩ := OMA.S_mse_2285471.Machine.optimal_probability_bounds
  obtain ⟨M, hM⟩ := PrimePrefixes.finite_prime_floors_mem_bad_level h₀ h₁ finite
  have small (k : ℕ) := PrimePrefixes.levelFits_of_sparse M k
    (PrimePrefixes.prime_free_levels_sparse PrimePrefixPNT.prime_count_asymptotic M (2*k+2) (2*k+2))
  obtain ⟨n,hn⟩ := OMA.S_mse_2285471.Machine.exists_prefix_outside_sparse opt
    (PrimePrefixes.avoidLevel_computable M) small
  exact hn (hM n)

end
