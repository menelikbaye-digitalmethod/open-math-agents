import OMAStatements.S_oeis_a074794
import Mathlib

/-
The proof of θ(x) ~ x (and of the weak prime number theorem it rests on, via the Wiener-Ikehara
tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
  https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
Files used, in this order (each in its own section below):
  PrimeNumberTheoremAnd/Mathlib/Algebra/Notation/Support.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/Asymptotics/Asymptotics.lean
  PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean
  PrimeNumberTheoremAnd/Sobolev.lean
  PrimeNumberTheoremAnd/Fourier.lean
  PrimeNumberTheoremAnd/SmoothExistence.lean
  PrimeNumberTheoremAnd/Wiener.lean (up to and including theorem WeakPNT)
  PrimeNumberTheoremAnd/Consequences.lean (only add_isLittleO'', WeakPNT', WeakPNT'',
    isLittleO_sqrt_mul_log and chebyshev_asymptotic)
Modifications: imports merged into the single import above; blueprint annotations and all
attributes (blueprint, ext, continuity, fun_prop, gcongr, norm_cast) and option settings removed,
with the call sites that relied on them adjusted (an explicit CS.ext lemma, explicit continuity
facts handed to fun_prop, an explicit monotonicity step in place of gcongr); the proofs of
second_fourier and limiting_cor_aux were rewritten so that they compile without the
backward.isDefEq.respectTransparency option; four unproved and unused lemmas of Wiener.lean
(prelim_decay_2, prelim_decay_3, decay_alt and the definition AbsolutelyContinuous) were deleted.
The progression argument also adapts the arithmetic-progression consequence from the same project.
Library block OMALib.PNT (fleet/lib/PNT.lean), assembled from the fleet's merged proofs
Erdos12.erdos_12.variants.example (the Wiener-Ikehara development, Consequences.lean lemmas, and
the arithmetic-progression consequence WeakPNT_AP / chebyshev_asymptotic_pnt, also adapted from
PrimeNumberTheoremAnd) and Erdos170.erdos170.existing_bounds.R1.H1 (exists_prime_of_theta_lt and
exists_prime_Ioc_mul, written for this fleet, credit @marcusbuffett). Changes for the library:
everything put in namespace OMALib.PNT except the lemmas that extend Mathlib namespaces
(section PNTX_Base and eleven lemmas such as Filter.EventuallyEq.summable, which keep their
original root names so that dot notation still finds them); WeakPNT_AP made public; comments removed; unused declarations removed.
-/

-- Credit for the construction: @leandrohcggo-maker (proofs/oeis-a071234.lean, PR 116306)

section
/-!
Compatibility lemmas for A071234, adapted from the Lean community's Mathlib
(Apache-2.0), revision 02a839bc624a28155c9f37ede1e7945c955633f4.
-/

open Set Filter MeasureTheory Finset Asymptotics
open scoped Topology BigOperators FourierTransform ContDiff

lemma A071234.exists_bound_iteratedFDeriv
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hc : HasCompactSupport f) (hs : ContDiff ℝ ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C := by
  have bounds i : ∃ C, ∀ y, ‖iteratedFDeriv ℝ i f y‖ ≤ C :=
    (hs.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose bound hbound using bounds
  refine ⟨max 0 ((range (m + 1)).sup' ⟨0, by simp⟩ bound),
      le_max_left _ _, fun i hi y ↦ ?_⟩
  exact (hbound i y).trans
    ((le_sup' bound (mem_range.mpr (Nat.lt_succ_of_le hi))).trans (le_max_right _ _))

lemma A071234.integrableOn_comp_log_Ioi_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (Real.log x)) (Ioi 0) ↔ Integrable g := by
  have expChange (f : ℝ → E) :
      Integrable (fun x ↦ Real.exp x • f (Real.exp x)) ↔ IntegrableOn f (Ioi 0) := by
    rw [← integrableOn_univ, ← Real.range_exp, ← image_univ]
    symm
    simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
      .univ (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      Real.exp_injective.injOn f
  simpa using (expChange (fun x ↦ x⁻¹ • g (Real.log x))).symm

lemma A071234.integral_cexp_neg_mul_Ioi_neg_log
    {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-Real.log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

lemma A071234.LSeriesSummable_of_sum_range_le_and_nonneg {f : ℕ → ℝ} {C : ℝ}
    {s : ℂ} (hO : ∀ n, ∑ k ∈ range n, f k ≤ C * n) (hf : ∀ n, 0 ≤ f n)
    (hs : 1 < s.re) : LSeriesSummable (fun n ↦ f n) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hf zero_le_one hs
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k), Real.rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ range (2 * n), f k :=
      sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hf k
    _ ≤ _ := (hO (2 * n)).trans_eq (by push_cast; ring)

lemma A071234.fourierChar_mul_log_div_two_pi {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (𝐞 (t * Real.log x / (2 * Real.pi)) : ℂ) = (x : ℂ) ^ (t * Complex.I) := by
  rw [Real.fourierChar_apply, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le]
  congr 1
  push_cast
  field_simp

lemma A071234.tendsto_integral_cpow_mul_I_smul_atTop
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℝ → E) :
    Tendsto (fun x : ℝ ↦ ∫ t : ℝ, (x : ℂ) ^ (t * Complex.I) • f t) atTop (𝓝 0) := by
  have h : Tendsto (fun x ↦ -(Real.log x / (2 * Real.pi))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_log_atTop.atTop_div_const (by positivity))).mono_right atBot_le_cocompact
  refine ((Real.zero_at_infty_fourier f).comp h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, Real.fourier_real_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [← mul_div_assoc, Circle.smul_def, A071234.fourierChar_mul_log_div_two_pi hx]

lemma A071234.sum_mul_le_sum_mul_of_sum_range_le {f c g : ℕ → ℝ} {n : ℕ}
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) :=
    by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul]
  rw [show (∑ i ∈ range n, (c i - f i) * g i) =
      ∑ i ∈ range n, g i • (c i - f i) from
    sum_congr rfl fun i _ ↦ mul_comm _ _]
  rw [sum_range_by_parts, sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hg₀ (n - 1)) (hD n le_rfl))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by omega)) (Set.mem_Iio.2 (by omega)) (Nat.le_succ i)))
    (hD (i + 1) (by omega))

lemma A071234.comp_exp_support {E : Type*} [Zero E] {f : ℝ → E}
    (hf : HasCompactSupport f) (h : 0 ∉ tsupport f) :
    HasCompactSupport (f ∘ Real.exp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop, Filter.EventuallyEq, eventually_sup] at hf ⊢
  exact ⟨Real.tendsto_exp_atBot <| notMem_tsupport_iff_eventuallyEq.mp h,
    Real.tendsto_exp_atTop hf.2⟩

lemma A071234.integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

lemma A071234.hasCompactSupport_indicator {R : Type*} [Zero R]
    {s : Set ℝ} {f : ℝ → R} (hs : IsCompact (closure s)) :
    HasCompactSupport (s.indicator f) := by
  apply HasCompactSupport.intro hs
  intro x hx
  exact Set.indicator_of_notMem (fun hm ↦ hx (subset_closure hm)) _

lemma HasCompactSupport.a071234_summable_mul_natCast_div {x : ℝ}
    {g : ℝ → ℝ} (hg : HasCompactSupport g)
    (f : ℕ → ℝ) (hx : x ≠ 0) : Summable fun n : ℕ ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.isCompact.isBounded.subset_closedBall 0
  refine summable_of_hasFiniteSupport <| (Set.finite_Iic ⌈M * |x|⌉₊).subset fun n hn ↦ ?_
  have hmem := hM (subset_tsupport _ (right_ne_zero_of_mul hn))
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_div, Nat.abs_cast,
    div_le_iff₀ (abs_pos.mpr hx)] at hmem
  exact Nat.cast_le.mp (hmem.trans (Nat.le_ceil _))

lemma A071234.tsum_mul_indicator_Ico_natCast_div
    {x u v : ℝ} {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n : ℕ, f n * (Set.Ico u v).indicator 1 (n / x) =
      ∑ n ∈ Finset.Ico ⌈u * x⌉₊ ⌈v * x⌉₊, f n := by
  rw [tsum_eq_sum (s := Finset.Ico ⌈u * x⌉₊ ⌈v * x⌉₊)]
  · refine sum_congr rfl fun n hn ↦ ?_
    simp_all [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀]
  · simp +contextual [Nat.ceil_le, Nat.lt_ceil, le_div_iff₀, div_lt_iff₀, hx]

lemma AntitoneOn.a071234_sum_le_integral {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}
    (hf : AntitoneOn f (Set.Ioc x₀ (x₀ + a))) (hfi : IntegrableOn f (Set.Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x := by
  have hii (k : ℕ) (hk : k + 1 ≤ a) :
      IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
    refine (hfi.mono_set ?_).intervalIntegrable
    rw [Set.uIcc_of_le (by simp)]
    apply Set.Icc_subset_Icc <;> simp [-Nat.cast_add, hk]
  calc
    _ = ∑ i ∈ Finset.range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
    _ ≤ ∑ i ∈ Finset.range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
      gcongr with i hi
      rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
      have hint := hii _ hi
      rify at hi hint ⊢
      exact intervalIntegral.integral_mono_on_of_le_Ioo (by simp) (by simp) hint
        (fun _ _ ↦ by apply hf <;> grind)
    _ = _ := by
      convert intervalIntegral.sum_integral_adjacent_intervals hii
      simp [-Nat.cast_add]

lemma A071234.eventually_integral_Ioi_eq {ψ : ℝ → ℂ} (hψ : ψ =ᶠ[𝓝 0] 0) :
    ∀ᶠ b in 𝓝 (0 : ℝ), ∫ x in Set.Ioi b, ψ x = ∫ x in Set.Ioi 0, ψ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hψ
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with b hb
  have hb' : |b| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  apply congrArg (fun g : ℝ → ℂ ↦ ∫ x, g x)
  funext x
  simp only [Set.indicator_apply, Set.mem_Ioi]
  by_cases hbx : b < x <;> by_cases h0x : 0 < x <;> simp [hbx, h0x]
  · apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at *
    exact ⟨by linarith [neg_abs_le b], by linarith⟩
  · symm
    apply hball
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at *
    exact ⟨by linarith, by linarith [le_abs_self b]⟩

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/


/-!
# Compactly supported functions are dense in Schwartz space

This file shows that the compactly supported Schwartz functions are dense in `𝓢(E, F)`, by
multiplying a Schwartz function by a rescaled smooth cutoff.

## Main statements

* `SchwartzMap.tendsto_smulLeftCLM_comp_smul`: if `φ` is smooth, compactly supported, and equal
  to `1` near the origin, then `(fun x ↦ φ (ε • x)) • f → f` in the Schwartz topology as `ε → 0`.
* `SchwartzMap.dense_hasCompactSupport`: compactly supported Schwartz functions are dense.
-/

noncomputable section

open scoped Topology ContDiff
open Filter Metric Real Finset Function

namespace SchwartzMap

variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφ1 : φ =ᶠ[𝓝 0] 1)
  (f : 𝓢(E, F))

include hφ hφc hφ1 in
/-- Multiplying a Schwartz function `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to
`f` in each Schwartz seminorm as `ε → 0`, when `φ` is smooth, compactly supported, and equal to
`1` near the origin. -/
lemma tendsto_seminorm_smulLeftCLM_comp_smul_sub (k n : ℕ) :
    Tendsto
      (fun ε : ℝ ↦ (smulLeftCLM F (fun x ↦ φ (ε • x)) f - f).seminorm ℝ k n) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, hr, hφr⟩ := eventually_nhds_iff_ball.mp hφ1
  obtain ⟨A, hA0, hA⟩ := A071234.exists_bound_iteratedFDeriv hφc hφ n
  have hψ : ∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i (fun z ↦ φ z - 1) y‖ ≤ A + 1 := by
    rintro (- | i) hi y
    · grind [norm_iteratedFDeriv_zero, norm_sub_le, norm_one, hA 0 hi y]
    · rw [fun_iteratedFDeriv_sub_apply (hφ.contDiffAt.of_le (mod_cast le_top)) contDiffAt_const,
        iteratedFDeriv_succ_const, Pi.zero_apply, sub_zero]
      linarith [hA _ hi y]
  refine squeeze_zero' (g := fun ε ↦
      ‖ε‖ * (∑ i ∈ range (n + 1), n.choose i * (A + 1) * f.seminorm ℝ (k + 1) (n - i)) / r)
    (.of_forall fun _ ↦ apply_nonneg _ _) ?_
    (by simpa only [zero_mul, zero_div] using (tendsto_norm_zero.mul_const _).div_const r)
  filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with ε hε
  have hg : ∀ i ≤ n, ∀ x, ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ ≤ A + 1 := by
    intro i hi x
    rw [iteratedFDeriv_comp_const_smul (f := fun z ↦ φ z - 1) _
      ((hφ.sub contDiff_const).of_le (mod_cast le_top)), norm_smul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hε))).trans (hψ i hi _)
  have hsmul : ⇑(smulLeftCLM F (fun x ↦ φ (ε • x)) f - f) = fun x ↦ (φ (ε • x) - 1) • f x := by
    ext x
    simp [show (fun x ↦ φ (ε • x)).HasTemperateGrowth by fun_prop, sub_smul]
  refine seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  rw [hsmul, le_div_iff₀ hr]
  rcases lt_or_ge ‖ε • x‖ r with hx | hx
  · have : (fun y ↦ (φ (ε • y) - 1) • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_ball.preimage (continuous_const_smul ε)).mem_nhds
        (mem_ball_zero_iff.mpr hx)] with y hy
      simp [hφr (ε • y) hy]
    calc
      _ = (0 : ℝ) := by simp [(this.iteratedFDeriv ℝ n).eq_of_nhds]
      _ ≤ _ := by positivity
  · rw [norm_smul] at hx
    calc
      _ ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ (φ (ε • y) - 1) • f y) x‖ * (‖ε‖ * ‖x‖) := by
          gcongr
      _ ≤ ‖ε‖ * ∑ i ∈ range (n + 1), n.choose i *
            ‖iteratedFDeriv ℝ i (fun y ↦ φ (ε • y) - 1) x‖ *
            (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) f x‖) := by
          grw [norm_iteratedFDeriv_smul_le (by fun_prop) (f.smooth ⊤) x (mod_cast le_top)]
          simp only [mul_sum, sum_mul]
          exact (sum_congr rfl fun _ _ ↦ by ring).le
      _ ≤ _ := by
          gcongr with i hi
          · exact hg i (by grind) x
          · exact le_seminorm ℝ _ _ f x

include hφ hφc hφ1 in
/-- As `ε → 0`, multiplying `f` by the rescaled cutoff `fun x ↦ φ (ε • x)` converges to `f` in
the Schwartz topology, for any smooth, compactly supported `φ` equal to `1` near the origin. -/
theorem tendsto_smulLeftCLM_comp_smul :
    Tendsto (fun ε : ℝ ↦ smulLeftCLM F (fun x ↦ φ (ε • x)) f) (𝓝 0) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℝ E F).tendsto_nhds]
  rintro ⟨k, n⟩ δ hδ
  simpa using (tendsto_seminorm_smulLeftCLM_comp_smul_sub hφ hφc hφ1 f k n).eventually
    (isOpen_Iio.mem_nhds hδ)

/-- Compactly supported Schwartz functions are dense in `𝓢(E, F)`. -/
theorem dense_hasCompactSupport [FiniteDimensional ℝ E] :
    Dense {f : 𝓢(E, F) | HasCompactSupport (f : E → F)} := by
  intro f
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  refine mem_closure_of_tendsto ((tendsto_smulLeftCLM_comp_smul b.contDiff b.hasCompactSupport
    b.eventuallyEq_one f).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hcs : HasCompactSupport (fun x ↦ b (ε • x)) := b.hasCompactSupport.comp_smul hε
  rw [smulLeftCLM_apply <| hcs.hasTemperateGrowth <| b.contDiff.comp <| contDiff_const_smul _]
  exact hcs.smul_right

end SchwartzMap

end
/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/

/-!
# The Wiener-Ikehara Tauberian theorem

Let `f : ℕ → ℝ` be non-negative with `∑ n ≤ x, f n ≪ x`, whose `L`-series `F` extends
continuously to `Re s ≥ 1` after subtracting `A / (s - 1)`.  Then
`∑ n < N, f n = A * N + o(N)`. These hypotheses are bundled in `IsWienerIkehara f C A G`, where
`C` is the implied constant in `∑ n ≤ x, f n ≪ x` and `G` is the continuous extension.

The classical theorem does not need the bound `∑ n ≤ x, f n ≪ x`, only the convergence of `F(s)`
for `Re s > 1` (which the bound implies); it is assumed here because it simplifies the proof.

## Main results

* `WienerIkehara.tendsto_sum_div`, `WienerIkehara.tendsto_sum_range_div`: the Wiener-Ikehara
Tauberian theorem, summing over reals `n ≤ x` and over naturals `n < N` respectively.
* `WienerIkehara.tendsto_sum_div_smooth`, `WienerIkehara.tendsto_sum_div_smooth_real`: versions
for smooth cutoffs.
* `IsWienerIkehara.A_nonneg`: the residue `A` is non-negative.

## Proof outline

Writing `ψ̂` for the Fourier transform, the proof studies `remainder f A σ ψ̂ x`, the difference
between `∑' n, term f σ n * ψ̂ (log (n / x) / (2 * π))` and its polar counterpart.  Rewriting both
halves as Fourier integrals (`smoothedSum_fourier_eq`, `poleTerm_fourier_eq`) cancels the
pole and expresses `remainder` through `G` (`remainder_fourier_eq`); letting `σ → 1` and applying
the Riemann-Lebesgue lemma gives `remainder f A 1 ψ̂ x → 0`, first for compactly supported test
functions (`tendsto_remainder_one_fourier_of_hasCompactSupport`) and then for all Schwartz
functions (`tendsto_remainder_one_fourier`).
Surjectivity of the Fourier transform on Schwartz space upgrades this to a smoothed form of the
theorem (`tendsto_sum_div_smooth_real`), and non-negativity of `f` together with smooth cutoffs
(`Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo`) replaces the smooth cutoff by the
indicator of an interval, whence the theorem (`tendsto_sum_div`).

This file is adapted from the `PrimeNumberTheoremAnd` project.
-/

noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap Function
open scoped Topology ContDiff ComplexConjugate

/-- The hypotheses of the Wiener-Ikehara theorem: `f : ℕ → ℝ` is non-negative and obeys the
Chebyshev-type bound `∑ i < n, f i ≤ C * n`, and `G` is a continuous extension of
`s ↦ LSeries f s - A / (s - 1)` from the open half-plane `1 < re s` to the closed half-plane
`1 ≤ re s`. -/
structure IsWienerIkehara (f : ℕ → ℝ) (C A : ℝ) (G : ℂ → ℂ) : Prop where
  /-- `f` is non-negative. -/
  nonneg : 0 ≤ f
  /-- The partial sums of `f` grow at most linearly, with constant `C`. -/
  sum_range_le (n : ℕ) : ∑ i ∈ .range n, f i ≤ C * n
  /-- `G` is continuous on the closed half-plane `1 ≤ re s`. -/
  continuousOn : ContinuousOn G {s | 1 ≤ s.re}
  /-- `G` agrees with `LSeries f s - A / (s - 1)` on the open half-plane `1 < re s`. -/
  eqOn : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}

namespace IsWienerIkehara

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ}

/-- The constant `C` in the hypotheses of the Wiener-Ikehara theorem is non-negative. -/
lemma C_nonneg (h : IsWienerIkehara f C A G) : 0 ≤ C :=
  (h.nonneg 0).trans (by simpa using h.sum_range_le 1)

end IsWienerIkehara

namespace WienerIkehara

section FourierSeminorm

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

/-- A bespoke seminorm on Schwartz functions `ψ` controlling the decay of their Fourier transform:
`‖𝓕 ψ u‖ ≤ fourierSeminorm ψ / (1 + u ^ 2)`, see `norm_fourier_le_fourierSeminorm_mul`. -/
abbrev fourierSeminorm : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

lemma fourierSeminorm_nonneg : 0 ≤ fourierSeminorm ψ := by
  positivity

lemma continuous_fourierSeminorm : Continuous fourierSeminorm := by
  have hF : Continuous (fun f : 𝓢(ℝ, ℂ) ↦ 𝓕 f) := continuous_fourier
  exact (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp hF).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp hF)

lemma norm_fourier_le_fourierSeminorm_mul : ‖𝓕 ψ u‖ ≤ fourierSeminorm ψ * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), fourierSeminorm]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖term f 1 n * 𝓕 ψ ((2 * π)⁻¹ * log (n / x))‖ ≤
      fourierSeminorm ψ * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) := by
  rw [norm_mul, term_of_ne_zero' one_ne_zero, cpow_one, norm_div, Complex.norm_natCast]
  calc
    _ ≤ (‖f n‖ / ↑n) * (fourierSeminorm ψ * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left (norm_fourier_le_fourierSeminorm_mul ψ _) (by positivity)
    _ = _ := by ring

lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 ψ ((2 * π)⁻¹ * u)‖ ≤
      fourierSeminorm ψ * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ fourierSeminorm ψ * (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ norm_fourier_le_fourierSeminorm_mul ψ _)).trans
    (setIntegral_le_integral hint
      (.of_forall fun _ ↦ mul_nonneg (fourierSeminorm_nonneg ψ) (by positivity)))

end FourierSeminorm

section Weight

/-- A weight function appearing in the analysis. -/
def weight (t : ℝ) : ℝ := (t * (1 + ((2 * π)⁻¹ * log t) ^ 2))⁻¹

variable {a c t x : ℝ} {n : ℕ}

lemma weight_nonneg (ht : 0 ≤ t) : 0 ≤ weight t := by rw [weight]; positivity

lemma hasDerivAt_weight (ht : t ≠ 0) : HasDerivAt weight
    (-((2 * π)⁻¹ ^ 2 * (log t + 1) ^ 2 + (1 - (2 * π)⁻¹) * (1 + (2 * π)⁻¹)) * weight t ^ 2) t := by
  let c : ℝ := (2 * π)⁻¹
  have hlog : HasDerivAt (fun x : ℝ ↦ c * log x) (c * t⁻¹) t :=
    (hasDerivAt_log ht).const_mul c
  have hsum := (hlog.pow 2).const_add (1 : ℝ)
  have hprod : HasDerivAt (fun x : ℝ ↦ x * (1 + (c * log x) ^ 2))
      (1 + (c * log t) ^ 2 + t * (2 * (c * log t) * (c * t⁻¹))) t := by
    simpa using! (hasDerivAt_id' t).mul hsum
  have hne : t * (1 + (c * log t) ^ 2) ≠ 0 := mul_ne_zero ht (by positivity)
  have hinv := hprod.inv hne
  have hcalc : 1 + (c * log t) ^ 2 + t * (2 * (c * log t) * (c * t⁻¹)) =
      c ^ 2 * (log t + 1) ^ 2 + (1 - c) * (1 + c) := by
    field_simp [ht]
    ring
  rw [hcalc, div_eq_mul_inv, ← inv_pow] at hinv
  exact hinv

lemma antitoneOn_weight : AntitoneOn weight (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_weight (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_weight (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < 1 - (2 * π)⁻¹ := by grind [two_le_pi, inv_lt_one_of_one_lt₀]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

lemma integrableOn_mul_weight_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * weight (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) :
      t⁻¹ • (a * c * (1 + ((2 * π)⁻¹ * (log t - log c)) ^ 2)⁻¹) = a * weight (t / c) := by
    simp [weight, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((A071234.integrableOn_comp_log_Ioi_zero _).2
    (((A071234.integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    (fun t ht ↦ this t ht) measurableSet_Ioi

lemma antitoneOn_inv_mul_weight_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * weight (t / x)) (Ioc 0 n) := by
  intro u hu v hv huv
  dsimp only
  gcongr
  exact antitoneOn_weight (div_pos hu.1 hx) (div_pos hv.1 hx) (by gcongr)

lemma integrableOn_inv_mul_weight_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * weight (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_weight_div (by positivity)) Icc_subset_Ici_self

lemma inv_mul_weight_div (hx : x ≠ 0) :
    x⁻¹ * weight (t / x) = (t * (1 + ((2 * π)⁻¹ * log (t / x)) ^ 2))⁻¹ := by
  grind [weight]

lemma inv_mul_weight_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * weight (t / x) ≤ 1 := by
  rw [inv_mul_weight_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

lemma antitone_ite_weight (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * weight (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · grind
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_weight_div_le_one hx.ne' (mod_cast by grind)
  · gcongr
    exact antitoneOn_weight (mem_Ioi.mpr (by positivity)) (mem_Ioi.mpr (by positivity)) (by gcongr)

lemma sum_range_ite_weight_le (hx : 1 ≤ x) :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * weight (i / x)) ≤
      1 + ∫ t in Ioi 0, weight t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using add_nonneg zero_le_one
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ weight_nonneg ht.le)
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * weight (t / x) := by
      simpa using @AntitoneOn.a071234_sum_le_integral 0 m (fun t ↦ x⁻¹ * weight (t / x))
        (by simpa using antitoneOn_inv_mul_weight_div hx₀)
        (by simpa using integrableOn_inv_mul_weight_div hx₀)
    _ = ∫ t in 0..m / x, weight t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div weight hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, weight t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using
          (integrableOn_mul_weight_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ weight_nonneg ht.le)
        (Filter.Eventually.of_forall fun _ h ↦ Set.Ioc_subset_Ioi_self h)

end Weight

section Statistics

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

/-- The smoothed sum `∑' n, term f σ n * φ ((2 * π)⁻¹ * log (n / x))` of `f` against a test
function `φ` at the scale `x`. -/
def smoothedSum : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ ((2 * π)⁻¹ * log (n / x))

/-- The contribution to `smoothedSum` of a pole of `LSeries f` at `s = 1` with residue `A`. -/
def poleTerm : ℂ :=
  A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ ((2 * π)⁻¹ * u)

/-- A key statistic in the Wiener-Ikehara analysis involving an exponent `σ`, a test
function `φ`, and a scale parameter `x`: the smoothed sum of `f` minus the contribution of the
pole of its `L`-series. -/
def remainder : ℂ := smoothedSum f σ φ x - poleTerm A σ φ x

lemma poleTerm_one : poleTerm A 1 φ x = A * ∫ u in Ici (-log x), φ ((2 * π)⁻¹ * u) := by
  simp [poleTerm]

end Statistics

variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (h : IsWienerIkehara f C A G)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include h hx hσ in
lemma smoothedSum_fourier_eq :
    smoothedSum f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-((2 * π)⁻¹ * log (n / x) * t)) • ψ t := by
      simp [smoothedSum, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using (A071234.LSeriesSummable_of_sum_range_le_and_nonneg
          h.sum_range_le h.nonneg (by simpa using hσ)).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp_all
      have hn' : (0 : ℝ) < n := by positivity
      have harg : -((2 * π)⁻¹ * log (n / x) * t) = t * log x / (2 * π) - t * log n / (2 * π) := by
        rw [log_div hn'.ne' hx.ne']
        ring
      rw [harg, AddChar.map_sub_eq_div, Circle.smul_def, Circle.coe_div,
        A071234.fourierChar_mul_log_div_two_pi hx, A071234.fourierChar_mul_log_div_two_pi hn']
      simp [cpow_add, field, *]

include hx hσ in
lemma poleTerm_fourier_eq :
    poleTerm A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have heq : (fun u : ℝ ↦ rexp (-u * (σ - 1))) =
        (fun u : ℝ ↦ rexp (-(σ - 1) * u)) := by
      funext u
      congr 1
      ring
    rw [heq]
    exact exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ)
  rw [poleTerm, mul_assoc]
  congr 1
  calc
    _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
        ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * ((2 * π)⁻¹ * u))) • ψ t := by
      simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
    _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
      congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
        (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
    _ = _ := by
      rw [← integral_const_mul]
      congr with t
      simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
      have hI : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * ((2 * π)⁻¹ * u))) =
          ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
        rw [integral_Ici_eq_integral_Ioi]
        congr with u
        push_cast [fourierChar_apply, ← Complex.exp_add]
        congr
        field
      have hx' : (x : ℂ) ≠ 0 := mod_cast hx.ne'
      rw [← mul_assoc, hI, A071234.integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ),
        ofReal_cpow hx.le, mul_div_assoc', ← cpow_add _ _ hx']
      push_cast
      rw [show 1 - (σ : ℂ) + (σ - 1 + t * I) = t * I by ring]
      ring

variable {ψ} in
include h hx hσ in
/-- The main result of this section: an initial Fourier identity expressing a sum of
`f` as an error term of Fourier integral type. -/
lemma remainder_fourier_eq (hψ : HasCompactSupport ψ) :
    remainder f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  let nonzero_x : NeZero (x : ℂ) := ⟨ofReal_ne_zero.mpr hx.ne'⟩
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (continuous_const_cpow (x : ℂ)).comp (continuous_ofReal.mul continuous_const)
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    h.continuousOn.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport
      (((continuous_const.div (by fun_prop) (fun t ↦ ne_zero_of_re_pos (by simpa using hσ))).mul
        ψ.continuous).mul hcpow |>.const_mul _) hψ.mul_left.mul_right.mul_left
  rw [remainder, smoothedSum_fourier_eq h ψ hx hσ, poleTerm_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  exact integral_congr_ae (.of_forall fun t ↦ by grind [h.eqOn (hσt t)])

end FourierIdentities

section LimitingFourierIdentity

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hx : 1 ≤ x)

include h hx in
lemma bound_sum_log_range (n : ℕ) :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + ((2 * π)⁻¹ * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, weight t) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := h.C_nonneg
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * weight (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, weight, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * weight (i / x)) :=
      A071234.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (h.nonneg _)] using h.sum_range_le k)
        (fun i ↦ by
          unfold weight
          simp only [Pi.zero_apply]
          positivity)
        ((antitone_ite_weight hx₀).antitoneOn _)
    _ ≤ C * (1 + ∫ t in Ioi 0, weight t) := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_weight_le hx

include h hx in
lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹ :=
  summable_of_sum_range_le (fun _ ↦ by positivity)
    fun n ↦ by simpa using bound_sum_log_range h hx n

include h hx in
lemma tendsto_smoothedSum :
    Tendsto (smoothedSum f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (smoothedSum f 1 (𝓕 Ψ) x)) := by
  simp only [smoothedSum]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range h hx).mul_left (fourierSeminorm Ψ)) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      let nonzero_n : NeZero (n : ℂ) := ⟨hnC⟩
      exact (continuous_const.div
        ((continuous_const_cpow (n : ℂ)).comp continuous_ofReal)
        (fun _ ↦ (Complex.cpow_ne_zero_iff).mpr (Or.inl hnC))).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
lemma tendsto_poleTerm :
    Tendsto (poleTerm A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (poleTerm A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ ((2 * π)⁻¹ * t)‖)
    (.of_forall fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
    (((𝓕 Ψ).integrable.comp_mul_left' (by positivity)).norm.const_mul x).restrict
    (.of_forall fun t ↦ (Continuous.tendsto (by fun_prop) 1).mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT one_lt_two] with σ ⟨hσ₁, hσ₂⟩
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t (ht : -log x ≤ t)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (exp_nonneg _)]
  gcongr
  calc
    rexp (-t * (σ - 1)) ≤ rexp (log x) := exp_le_exp.mpr (by nlinarith [log_nonneg hx])
    _ = x := exp_log hx₀

include h in
lemma tendsto_remainder_one_fourier_of_hasCompactSupport (hΨ : HasCompactSupport Ψ) :
    Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  refine (A071234.tendsto_integral_cpow_mul_I_smul_atTop fun t ↦ G (1 + t * I) * Ψ t).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  let nonzero_x : NeZero (x : ℂ) := ⟨ofReal_ne_zero.mpr (zero_lt_one.trans_le hx).ne'⟩
  have hcpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    (continuous_const_cpow (x : ℂ)).comp (continuous_ofReal.mul continuous_const)
  have hcont : ContinuousOn (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (Ici 1) := by
    refine continuousOn_integral_of_compact_support hΨ.isCompact ?_ fun σ t _ ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
    refine ((h.continuousOn.comp (by fun_prop) fun p hp ↦ ?_).mul
      (Ψ.continuous.comp continuous_snd).continuousOn).mul (hcpow.comp continuous_snd).continuousOn
    simpa using (mem_prod.mp hp).1
  rw [remainder, tendsto_nhds_unique_of_eventuallyEq
    ((tendsto_smoothedSum h Ψ hx).sub (tendsto_poleTerm Ψ hx))
    ((hcont 1 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventuallyEq_nhdsWithin_iff.mpr <| .of_forall fun σ hσ ↦
      remainder_fourier_eq h (by linarith) hσ hΨ)]
  simp only [ofReal_one, smul_eq_mul]
  congr with t
  ring

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

include h hx in
lemma summable_term_mul : Summable fun n ↦ ‖term (fun n : ℕ ↦ (f n : ℂ)) 1 n * 𝓕 Ψ ((2 * π)⁻¹ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range h hx).const_smul (fourierSeminorm Ψ))

include h hx in
/-- The map `φ ↦ remainder f A 1 (𝓕 φ) x` is linear in the test function. -/
lemma remainder_one_fourier_sub (φ φ' : 𝓢(ℝ, ℂ)) :
    remainder f A 1 (𝓕 (φ - φ')) x = remainder f A 1 (𝓕 φ) x - remainder f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul h ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ ((2 * π)⁻¹ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hf : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' := (SchwartzMap.fourierTransformCLM ℂ).map_sub _ _
  simp only [remainder, smoothedSum, poleTerm_one, hf, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include h in
/-- `φ ↦ remainder f A 1 (𝓕 φ) x` is bounded by a multiple of the seminorm `fourierSeminorm φ`,
uniformly in `x ≥ 1`. -/
lemma exists_norm_remainder_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖remainder f A 1 (𝓕 φ) x‖ ≤ fourierSeminorm φ * K := by
  refine ⟨C * (1 + ∫ t in Ioi 0, weight t) + |A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹,
    fun φ x hx ↦ ?_⟩
  have h₁ : ‖smoothedSum f 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ * (C * (1 + ∫ t in Ioi 0, weight t)) := by
    rw [smoothedSum, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul h φ hx)).trans ?_
    calc
      _ ≤ ∑' n, fourierSeminorm φ * (‖f n‖ / n * (1 + ((2 * π)⁻¹ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul h φ hx).tsum_mono
          ((summable_sum_log_range h hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range h hx)) (fourierSeminorm_nonneg φ)
  have h₂ : ‖poleTerm A 1 (𝓕 φ) x‖ ≤
      fourierSeminorm φ * (|A| * ∫ u, (1 + ((2 * π)⁻¹ * u) ^ 2)⁻¹) := by
    simp only [poleTerm_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  grind [remainder, norm_sub_le]

include h in
lemma tendsto_remainder_one_fourier : Tendsto (remainder f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_remainder_one_le h
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | fourierSeminorm (Ψ - φ) * K < ε / 2}
    (isOpen_lt ((continuous_fourierSeminorm.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [fourierSeminorm] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_remainder_one_fourier_of_hasCompactSupport h φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  grind [remainder_one_fourier_sub h hx Ψ φ, norm_sub_norm_le, hK (Ψ - φ) hx]

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `(2 * π)⁻¹ * log y`, is a Fourier transform. -/
lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g ((2 * π)⁻¹ * log y) = y * ψ y := by
  let k x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have hk : ContDiff ℝ ∞ k := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := by fun_prop
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have hk' : HasCompactSupport k := by
    have := (A071234.comp_exp_support hsupp fun h₀ ↦
      (lt_irrefl (0 : ℝ)) (Set.mem_Ioi.mp (hplus h₀))).comp_smul two_pi_pos.ne'
    simpa using! this.mul_left
  refine ⟨𝓕⁻ (hk'.toSchwartzMap hk), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, k]
  field_simp
  simp [exp_log hy]

include h hsmooth hsupp hplus in
/-- A smoothed *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function with `∑ i < n, f i ≤ C * n` whose L-series has a simple pole at `s = 1` with residue `A`
and otherwise extends continuously to the closed half-plane `re s ≥ 1`, then `f` behaves like `A`
asymptotically with respect to smooth weights with compact support in `(0, ∞)`. -/
lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  have hψ₀ : ψ =ᶠ[𝓝 0] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h₀ ↦
    (lt_irrefl (0 : ℝ)) (Set.mem_Ioi.mp (hplus h₀))
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have key : ∀ᶠ x in atTop,
      remainder f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, tendsto_inv_atTop_zero.eventually
      (A071234.eventually_integral_Ioi_eq hψ₀)] with x hx hint
    simp only [remainder, smoothedSum, poleTerm_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [hψ₀.self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_remainder_one_fourier h g).congr' key

end Smooth

include h in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth h
    (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
    (by rwa [tsupport, support_comp_eq]; simp))
  simp only [comp_apply, ofRealCLM_apply, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at this
  exact_mod_cast this

theorem _root_.Real.a071234_smooth_cutoff {a b c d : ℝ} (hab : a < b)
    (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo a d ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ x, ψ x ∈ Icc (c - b) (d - a) := by
  let ψ : ContDiffBump ((b + c) / 2) :=
    ⟨(c - b) / 2 + min (b - a) (d - c) / 3, (c - b) / 2 + 2 * min (b - a) (d - c) / 3,
      by grind, by grind⟩
  have hts : tsupport ψ ⊆ Ioo a d := by
    grind [ψ.tsupport_eq, Real.closedBall_eq_Icc]
  have hle : (Icc b c).indicator 1 ≤ ψ := fun x ↦ by
    by_cases hx : x ∈ Icc b c
    · rw [indicator_of_mem hx, Pi.one_apply, ψ.one_of_mem_closedBall ?h]
      case h => grind [Real.closedBall_eq_Icc]
    · simpa [indicator_of_notMem hx] using ψ.nonneg
  have hle' : ⇑ψ ≤ (Ioo a d).indicator 1 := fun x ↦ by
    by_cases hx : x ∈ Ioo a d
    · rw [indicator_of_mem hx, Pi.one_apply]
      exact ψ.le_one
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts h)]
  have hint : Integrable ψ := ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hind {s : Set ℝ} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) :
      Integrable (s.indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hts, hle, hle', ?_, ?_⟩
  · rw [← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (hind measurableSet_Icc (by simp)) hint hle
  · rw [← volume_real_Ioo_of_le (by linarith), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono hint (hind measurableSet_Ioo (by simp)) hle'


/-- A smooth cutoff supported in `Ioi 0`: a version of
`Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo` for `0 ≤ a`, with the integrals taken
over `Ioi 0`. -/
lemma exists_cutoff {a b c d : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      (Icc b c).indicator 1 ≤ ψ ∧ ψ ≤ (Ioo a d).indicator 1 ∧
      ∫ y in Ioi 0, ψ y ∈ Icc (c - b) (d - a) := by
  obtain ⟨ψ, hψ, hcs, hts, hle, hle', hint⟩ :=
    Real.a071234_smooth_cutoff hab hbc hcd
  have hts' : tsupport ψ ⊆ Ioi 0 := hts.trans fun y hy ↦ ha.trans_lt hy.1
  refine ⟨ψ, hψ, hcs, hts', hle, hle', ?_⟩
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    fun y hy ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ hy (hts' h')]

include h in
/-- The residue `A` in the Wiener-Ikehara theorem is non-negative. -/
theorem _root_.IsWienerIkehara.A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨hint, -⟩⟩ :=
    exists_cutoff zero_le_one one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ₀ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (hle y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real h hψ hcs hts) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (h.nonneg n) (hψ₀ _)) hx

include h in
lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < A * (1 - 3 * ε) := by
    have : ContinuousWithinAt (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0 := by fun_prop
    exact this (Ioi_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3))).exists
  obtain ⟨ψ, hψ, hcs, hts, -, hle, ⟨hint, -⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [h.A_nonneg])
    (a := c)), eventually_gt_atTop 0] with N hN _
  have hN₀ : (0 : ℝ) < N := by norm_cast
  refine hN.trans_le ?_
  simp only [comp_apply]
  grw [(hle.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    A071234.tsum_mul_indicator_Ico_natCast_div (hx := hN₀), zero_mul, one_mul, Nat.ceil_zero,
    Nat.ceil_natCast, Nat.Ico_zero_eq_range]
  exacts [h.nonneg _, hcs.a071234_summable_mul_natCast_div f hN₀.ne', (A071234.hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Set.Ico_subset_Icc_self)).a071234_summable_mul_natCast_div f hN₀.ne']

include h in
lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A + 2 * C * ε + ε < c := by
    have : ContinuousWithinAt (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0 := by fun_prop
    exact this (Iio_mem_nhds (by grind))
  obtain ⟨ε, hcε, hε, hε'⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, hψ, hcs, hts, hle, -, ⟨-, hint⟩⟩ :=
    exists_cutoff hε.le (by linarith : ε < 2 * ε) (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by nlinarith [h.A_nonneg]
  filter_upwards [(tendsto_sum_div_smooth_real h hψ hcs hts).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN _ hN'
  have hN₀ : (0 : ℝ) < N := by norm_cast
  have hsum : ∑ i ∈ .Ico ⌈2 * ε * N⌉₊ N, f i = ∑' n, f n * indicator (Ico (2 * ε) 1) 1 (n / N) := by
    rw [A071234.tsum_mul_indicator_Ico_natCast_div (hx := hN₀), one_mul, Nat.ceil_natCast]
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, hsum, ((indicator_le_indicator_of_subset Set.Ico_subset_Icc_self
    (by simp)).trans hle) _, (by exact hN : (∑' n, f n * ψ (n / N)) / N < _),
    h.sum_range_le, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN']
  · field_simp
    grind
  · exact h.C_nonneg
  · positivity
  exacts [h.nonneg _, (A071234.hasCompactSupport_indicator
    (isCompact_Icc.closure_of_subset Set.Ico_subset_Icc_self)).a071234_summable_mul_natCast_div f hN₀.ne',
    hcs.a071234_summable_mul_natCast_div f hN₀.ne']

include h in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div h, fun _ ↦ eventually_sum_range_div_lt h⟩

end WienerIkehara

end
end


open Complex Filter Set Finset
open scoped Topology

namespace A74794

private def val3 (b : Bool) (a : ℕ) : ℂ :=
  if a % 3 = 1 then 1 else if a % 3 = 2 then (if b then 1 else -1) else 0

private lemma val_mul (b : Bool) (a c : ℕ) : val3 b (a*c) = val3 b a * val3 b c := by
  unfold val3
  rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
  have hc : c % 3 < 3 := Nat.mod_lt _ (by decide)
  interval_cases a % 3 <;> interval_cases c % 3 <;> cases b <;> norm_num

private def w (b : Bool) (n : ℕ) := val3 b n.divisors.card

private lemma bounded (b : Bool) (n : ℕ) : ‖w b n‖ ≤ 1 := by
  simp only [w, val3]
  split_ifs <;> simp

private lemma wsumm (b : Bool) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (w b) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => bounded b n) hs

private lemma weightProd (b : Bool) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, val3 b (k+1) * ((p : ℂ)^(-s))^k)
      (LSeries (w b) s) := by
  let g := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  let f := fun n => w b n * g n
  have he (n : ℕ) : LSeries.term (w b) s n = f n := by
    rcases eq_or_ne n 0 with rfl | h
    · simp [f, g]
    · simp [LSeries.term_of_ne_zero h, f, g, riemannZetaSummandHom, cpow_neg, div_eq_mul_inv]
  have hprod := EulerProduct.eulerProduct_hasProd (f := f)
    (by simp [f, w, val3]) (fun {m n} h => by
      simp [f,w,h.card_divisors_mul,val_mul,map_mul]; ring)
    (by simpa only [← he] using (wsumm b hs).norm) (by simp [f])
  convert hprod using 1
  · ext p : 1
    apply tsum_congr
    intro k
    simp only [f, w, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow p.prop, map_pow]
    rfl
  · exact tsum_congr he

private lemma localFactor (b : Bool) (t : ℂ) (ht : ‖t‖ < 1) :
    (∑' k : ℕ, val3 b (k+1) * t^k) * (1-t^3) = 1 + (if b then 1 else -1) * t := by
  let u := fun k : ℕ => val3 b (k+1) * t^k
  have hu : Summable u := by
    apply Summable.of_norm
    apply (summable_geometric_of_lt_one (norm_nonneg t) ht).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    have hb : ‖val3 b (k+1)‖ ≤ 1 := by unfold val3; split_ifs <;> simp
    simpa [u, norm_mul, norm_pow] using mul_le_mul_of_nonneg_right hb (pow_nonneg (norm_nonneg t) k)
  have hshift (k : ℕ) : u (k+3) = t^3 * u k := by
    have he : (k+3+1)%3 = (k+1)%3 := by omega
    simp [u, val3, he, pow_add]; ring
  have h := hu.sum_add_tsum_nat_add 3
  simp_rw [hshift, tsum_mul_left] at h
  have hfirst : ∑ i ∈ range 3, u i = 1 + (if b then 1 else -1) * t := by
    cases b <;> norm_num [sum_range_succ, u,val3]
  rw [hfirst] at h
  change (∑' k, u k) * _ = _
  linear_combination -h

private lemma factors (s : ℂ) (hs : 1 < s.re) :
    LSeries (w true) s = riemannZeta (3*s) * riemannZeta s / riemannZeta (2*s) ∧
    LSeries (w false) s = riemannZeta (3*s) / riemannZeta s := by
  let t := fun p : Nat.Primes => (p : ℂ)^(-s)
  have ht (p : Nat.Primes) : ‖t p‖ < 1 := by
    rw [show ‖t p‖ = _ from norm_natCast_cpow_of_pos p.prop.pos (-s)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by simp; linarith)
  have nz (p : Nat.Primes) (k : ℕ) (hk : k ≠ 0) : 1-(t p)^k ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have := congrArg norm h
    simp only [norm_one, norm_pow] at this
    exact (pow_lt_one₀ (norm_nonneg _) (ht p) hk).ne' this
  have z (k : ℕ) (hk : 0 < k) :
      HasProd (fun p : Nat.Primes => (1-(t p)^k)⁻¹) (riemannZeta (k*s)) := by
    have h : 1 < ((k:ℂ)*s).re := by
      simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    simpa only [mul_neg, ← neg_mul_eq_neg_mul, t, ← cpow_nat_mul] using riemannZeta_eulerProduct_hasProd h
  have z1 := riemannZeta_eulerProduct_hasProd hs
  change HasProd (fun p : Nat.Primes => (1-t p)⁻¹) (riemannZeta s) at z1
  have z2 := z 2 (by decide)
  have z3 := z 3 (by decide)
  norm_num only [Nat.cast_ofNat] at z2 z3
  have hn2 : riemannZeta (2*s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
  constructor
  · apply (eq_div_iff hn2).mpr
    apply ((weightProd true hs).mul z2).unique
    convert z3.mul z1 using 1
    funext p
    change _ * (1-t p^2)⁻¹ = (1-t p^3)⁻¹ * (1-t p)⁻¹
    have H := localFactor true (t p) (ht p)
    simp only [↓reduceIte, one_mul] at H
    have n1 : 1-t p ≠ 0 := by simpa using nz p 1 (by decide)
    field_simp [n1, nz p 2 (by decide), nz p 3 (by decide)]
    linear_combination (1-t p) * H
  · apply (eq_div_iff (riemannZeta_ne_zero_of_one_lt_re hs)).mpr
    apply ((weightProd false hs).mul z1).unique
    convert z3 using 1
    funext p
    change _ * (1-t p)⁻¹ = (1-t p^3)⁻¹
    have H := localFactor false (t p) (ht p)
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at H
    have n1 : 1-t p ≠ 0 := by simpa using nz p 1 (by decide)
    field_simp [n1, nz p 3 (by decide)]
    linear_combination H

end A74794

namespace A74794

private def ind (n : ℕ) : ℝ := if n.divisors.card % 3 = 1 then 1 else 0

private lemma ind_series (s : ℂ) (hs : 1 < s.re) :
    LSeries (fun n => (ind n : ℂ)) s =
      (riemannZeta (3*s) * riemannZeta s / riemannZeta (2*s) + riemannZeta (3*s) / riemannZeta s)/2 := by
  have h : (fun n => (ind n : ℂ)) = (2:ℂ)⁻¹ • (w true + w false) := by
    funext n
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, w, val3, ind]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> norm_num
  rw [h, LSeries_smul, LSeries_add (wsumm true hs) (wsumm false hs), (factors s hs).1, (factors s hs).2]
  ring

private noncomputable def reg (s : ℂ) :=
  riemannZeta (3*s) * riemannZeta₁ s / riemannZeta (2*s) / 2

private noncomputable def residue := 3 * (riemannZeta 3).re / Real.pi^2

private lemma reg_one : reg 1 = (residue : ℂ) := by
  have h : ((riemannZeta 3).re : ℂ) = riemannZeta 3 := Complex.conj_eq_iff_re.mp (by
    simpa only [map_ofNat] using (riemannZeta_conj 3).symm)
  simp [reg, residue, riemannZeta_two, h]
  ring

private lemma scaleDiff {s : ℂ} (hs : 1 ≤ s.re) (k : ℕ) (hk : 2 ≤ k) :
    DifferentiableAt ℂ (fun z : ℂ => riemannZeta (k*z)) s := by
  refine (differentiableAt_riemannZeta ?_).comp s (by fun_prop : DifferentiableAt ℂ (fun z : ℂ => (k:ℂ)*z) s)
  intro he
  have := congrArg re he
  simp at this
  have : (2:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

private lemma nz2 {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta (2*s) ≠ 0 := by
  apply riemannZeta_ne_zero_of_one_lt_re
  simp
  linarith

private lemma reg_diff {s : ℂ} (hs : 1 ≤ s.re) : DifferentiableAt ℂ reg s := by
  unfold reg
  apply DifferentiableAt.div_const
  have h3 : DifferentiableAt ℂ (fun z => riemannZeta (3*z)) s := by simpa using scaleDiff hs 3 (by decide)
  have h2 : DifferentiableAt ℂ (fun z => riemannZeta (2*z)) s := by simpa using scaleDiff hs 2 (by decide)
  exact (h3.mul (differentiable_riemannZeta₁ s)).div h2 (nz2 hs)

private lemma regNZ {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp
  · intro he
    have := riemannZeta_eq_inv_sub_mul h
    rw [he, mul_zero] at this
    exact riemannZeta_ne_zero_of_one_le_re hs this

private noncomputable def G (s : ℂ) := dslope reg 1 s +
  riemannZeta (3*s) * (s-1) / riemannZeta₁ s / 2

private lemma Gcont : ContinuousOn G {s : ℂ | 1 ≤ s.re} := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.add
  · rcases eq_or_ne s 1 with rfl | h
    · exact continuousAt_dslope_same.mpr (reg_diff hs)
    · exact (continuousAt_dslope_of_ne h).mpr (reg_diff hs).continuousAt
  · apply ContinuousAt.div_const
    apply ContinuousAt.div _ differentiable_riemannZeta₁.continuous.continuousAt (regNZ hs)
    apply ContinuousAt.mul _ (continuousAt_id.sub continuousAt_const)
    exact_mod_cast (scaleDiff hs 3 (by decide)).continuousAt

private lemma Gagree {s : ℂ} (hs : 1 < s.re) :
    G s = LSeries (fun n => (ind n : ℂ)) s - (residue : ℂ)/(s-1) := by
  have hn : s ≠ 1 := by rintro rfl; norm_num at hs
  have hw := riemannZeta_eq_inv_sub_mul hn
  have hreg : riemannZeta₁ s = (s-1) * riemannZeta s := by
    rw [hw]
    field_simp [sub_ne_zero.mpr hn]
  rw [G, dslope_of_ne _ hn, slope_def_field, ← reg_one, reg, ind_series s hs, hreg]
  field_simp [sub_ne_zero.mpr hn, nz2 hs.le, riemannZeta_ne_zero_of_one_lt_re hs]
  ring_nf

end A74794

namespace A74794

private lemma ind_nonneg (n : ℕ) : 0 ≤ ind n := by unfold ind; split <;> norm_num
private lemma ind_le (n : ℕ) : ind n ≤ 1 := by unfold ind; split <;> norm_num

private lemma partial_limit :
    Tendsto (fun n : ℕ => (∑ i ∈ range n, ind i) / n) atTop (𝓝 residue) :=
  WienerIkehara.tendsto_sum_range_div (C := 1) ⟨ind_nonneg, fun n => by
    simpa using sum_le_sum fun i (_ : i ∈ range n) => ind_le i, Gcont, fun _ hs => Gagree hs⟩

private lemma count_eq (n : ℕ) :
    (OMA.S_oeis_a074794.a n : ℝ) = (∑ i ∈ range n, ind i) + ind n := by
  rw [← Finset.sum_range_succ, OMA.S_oeis_a074794.a]
  simp only [ind, sum_boole]
  congr 2
  ext k
  simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
  by_cases hk : k = 0
  · simp [hk]
  · omega

theorem density :
    Tendsto (fun n : ℕ => (OMA.S_oeis_a074794.a n : ℝ) / n) atTop (𝓝 residue) := by
  have hsmall : Tendsto (fun n : ℕ => ind n / n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => div_nonneg (ind_nonneg _) (Nat.cast_nonneg _))
      (fun n => div_le_div_of_nonneg_right (ind_le n) (Nat.cast_nonneg n))
      tendsto_one_div_atTop_nhds_zero_nat
  simpa only [count_eq,add_div,add_zero] using partial_limit.add hsmall

end A74794

theorem OMA.solution : type_of% @OMA.S_oeis_a074794.main := A74794.density
