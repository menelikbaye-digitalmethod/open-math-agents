import OMAReductions.R_Erdos727_erdos_727_R1
import Mathlib

/-!
Step Erdos727.erdos_727.R1.H3. Credit: @kaleidoKurt.

Johan Land found the width-three quadratic. @shunendo181-boop registered
this progression and identified its six factors and the adverse weight 5/6.
This proof counts the second and higher carry digits jointly. At large primes
it averages the adverse weight in residue classes modulo 35. An explicit
upper bound below 98/100 for the discarded fraction proves infinitude.

The generic Fourier and short-interval bounds adapt the checked width-two
proof from @ehsanmok, MrSeizy and the authors credited in that proof.
The prime number theorem backport and its upstream authors are credited below.
https://github.com/lefttosolve2/open-math-agents/pull/62284
https://github.com/lefttosolve2/open-math-agents/pull/60921
https://github.com/beetree/math_erdos_727
-/
section

/-
Released under the Apache License, Version 2.0.
Scoped backports with local compatibility changes from mathlib4:
  CompactSupport, WienerIkehara and SumIntegralComparisons:
  https://github.com/leanprover-community/mathlib4/commit/d4bda671c42c9097d07275af15f9c288cad61a28
  Chebyshev and WeakPNT:
  https://github.com/leanprover-community/mathlib4/commit/99fb99cb24fb9e339255260a2090c4770563fa43
Upstream credits are retained at the beginning of each corresponding section.
-/

noncomputable section

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/



/-
# Compactly supported functions are dense in Schwartz space

This file shows that the compactly supported Schwartz functions are dense in `𝓢(E, F)`, by
multiplying a Schwartz function by a rescaled smooth cutoff.

## Main statements

* `SchwartzMap.tendsto_smulLeftCLM_comp_smul`: if `φ` is smooth, compactly supported, and equal
  to `1` near the origin, then `(fun x ↦ φ (ε • x)) • f → f` in the Schwartz topology as `ε → 0`.
* `SchwartzMap.dense_hasCompactSupport`: compactly supported Schwartz functions are dense.

-/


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
  let A := ∑ i ∈ range (n+1), SchwartzMap.seminorm ℝ 0 i (hφc.toSchwartzMap hφ)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hA (i : ℕ) (hi : i ≤ n) (y : E) : ‖iteratedFDeriv ℝ i φ y‖ ≤ A :=
    (norm_iteratedFDeriv_le_seminorm ℝ (hφc.toSchwartzMap hφ) i y).trans
      (Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ 0 j (hφc.toSchwartzMap hφ))
        (fun _ _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega)))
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

noncomputable section

/-
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Authors of the upstream comparisons: Kevin H. Wilson, Alastair Irving.
Released under Apache 2.0 license as described in the file LICENSE.
The interval comparison is adapted from Mathlib.Analysis.SumIntegralComparisons
at d4bda671c42c9097d07275af15f9c288cad61a28.
-/

/- Supporting lemmas for using the official Wiener–Ikehara proof on Lean 4.33.1. -/


open Real MeasureTheory Set Filter intervalIntegral
open scoped Topology BigOperators

namespace APWICompat

theorem inv_sq_integrable {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x : ℝ ↦ (1 + (b * x)^2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

theorem log_integrable (f : ℝ → ℝ) :
    IntegrableOn (fun t : ℝ => t⁻¹ • f (Real.log t)) (Ioi 0) ↔ Integrable f := by
  rw [← integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioi
    (fun t ht => (Real.hasDerivAt_log (ne_of_gt ht)).hasDerivWithinAt) Real.strictMonoOn_log.monotoneOn]
  have heq : Real.log '' Ioi 0 = univ := by
    apply eq_univ_of_forall
    intro z
    exact ⟨Real.exp z,Real.exp_pos z,Real.log_exp z⟩
  simp [heq]

theorem regularized_comparison (x₀ : ℝ) (a : ℕ) (f : ℝ → ℝ)
    (hf : AntitoneOn f (Ioc x₀ (x₀ + a))) (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x := by
  have hii (k : ℕ) (hk : k+1 ≤ a) : IntervalIntegrable f volume (x₀+k) (x₀+↑(k+1)) := by
    refine (hfi.mono_set ?_).intervalIntegrable
    rw [uIcc_of_le (by simp)]
    apply Icc_subset_Icc <;> simp [-Nat.cast_add,hk]
  calc
    _ = ∑ i ∈ Finset.range a, ∫ _ in x₀+i..x₀+↑(i+1), f (x₀+↑(i+1)) := by simp
    _ ≤ ∑ i ∈ Finset.range a, ∫ x in x₀+i..x₀+↑(i+1), f x := by
      gcongr with i hi
      rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
      have := hii _ hi
      rify at hi this ⊢
      exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ => by apply hf <;> grind
    _ = _ := by
      convert! sum_integral_adjacent_intervals hii
      simp [-Nat.cast_add]

theorem weighted_comparison {f c g : ℕ → ℝ} (hfc : ∀ k,
    ∑ i ∈ Finset.range k, f i ≤ ∑ i ∈ Finset.range k, c i) (hg : 0 ≤ g) (hmono : Antitone g)
    (n : ℕ) : ∑ i ∈ Finset.range n, f i*g i ≤ ∑ i ∈ Finset.range n, c i*g i := by
  let d := fun i => c i - f i
  have hd (k : ℕ) : 0 ≤ ∑ i ∈ Finset.range k, d i := by
    simpa [d,Finset.sum_sub_distrib] using sub_nonneg.mpr (hfc k)
  have h (k : ℕ) : (∑ i ∈ Finset.range k, d i) * g k ≤ ∑ i ∈ Finset.range k, d i*g i := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        _ ≤ (∑ i ∈ Finset.range (k+1), d i) * g k :=
          mul_le_mul_of_nonneg_left (hmono (Nat.le_succ _)) (hd _)
        _ ≤ _ := by simpa [Finset.sum_range_succ,add_mul] using add_le_add_right ih (d k*g k)
  have hn := (mul_nonneg (hd n) (hg n)).trans (h n)
  simpa [d,sub_mul,Finset.sum_sub_distrib] using hn

end APWICompat

end

noncomputable section

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/



/-
# The Wiener-Ikehara Tauberian theorem

Let `f : ℕ → ℝ` be non-negative with `∑ n ≤ x, f n ≪ x`, whose `L`-series `F` extends
continuously to `Re s ≥ 1` after subtracting `A / (s - 1)`.  Then
`∑ n < N, f n = A * N + o(N)`.

The classical theorem does not need the bound `∑ n ≤ x, f n ≪ x`, only the convergence of `F(s)`
for `Re s > 1` (which the bound implies); it is assumed here because it simplifies the proof.

## Main results

* `WienerIkehara.tendsto_sum_div`, `WienerIkehara.tendsto_sum_range_div`: the Wiener-Ikehara
Tauberian theorem, summing over reals `n ≤ x` and over naturals `n < N` respectively.
* `WienerIkehara.tendsto_sum_div_smooth`, `WienerIkehara.tendsto_sum_div_smooth_real`: versions
for smooth cutoffs.

## Proof outline

Writing `ψ̂` for the Fourier transform, the proof studies `S f A σ ψ̂ x`, the difference
between `∑' n, term f σ n * ψ̂ (log (n / x) / (2 * π))` and its polar counterpart.  Rewriting both
halves as Fourier integrals (`sum_term_mul_fourier_eq`, `integral_exp_mul_fourier_eq`) cancels the
pole and expresses `S` through `G` (`sum_term_mul_sub_mul_integral_eq`); letting `σ → 1`
and applying the Riemann-Lebesgue lemma gives `S f A 1 ψ̂ x → 0`, first for compactly supported
test functions (`tendsto_S_one_fourier_of_hasCompactSupport`) and then for all Schwartz
functions (`tendsto_S_one_fourier`).
Surjectivity of the Fourier transform on Schwartz space upgrades this to a smoothed form of the
theorem (`tendsto_sum_div_smooth_real`), and non-negativity of `f` together with a smooth Urysohn
lemma (`exists_cutoff`) replaces the smooth cutoff by the indicator of
an interval, whence the theorem (`tendsto_sum_div`).

This file is adapted from the `PrimeNumberTheoremAnd` project.
-/


open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Manifold Topology ContDiff ComplexConjugate

namespace SchwartzMap

variable (ψ : 𝓢(ℝ, ℂ)) (u : ℝ)

/-- In the arguments of this file, it is convenient to isolate a bespoke seminorm for
Schwartz functions that controls the decay of their Fourier transform. -/
private def Q : ℝ := (𝓕 ψ).seminorm ℝ 0 0 + (𝓕 ψ).seminorm ℝ 2 0

private lemma Q_nonneg : 0 ≤ ψ.Q := add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)

private lemma continuous_Q : Continuous Q :=
  (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (0, 0)).comp (by fun_prop)).add
    (((schwartz_withSeminorms ℝ ℝ ℂ).continuous_seminorm (2, 0)).comp (by fun_prop))

private lemma norm_fourier_le_Q_mul : ‖𝓕 ψ u‖ ≤ ψ.Q * (1 + u ^ 2)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + u ^ 2), Q]
  have h := norm_pow_mul_le_seminorm ℝ (𝓕 ψ) 2 u
  rw [Real.norm_eq_abs, sq_abs] at h
  linarith [norm_le_seminorm ℝ (𝓕 ψ) u]

end SchwartzMap

namespace WienerIkehara

variable (f : ℕ → ℝ) (A : ℝ) (σ : ℝ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ)

private abbrev c₀ := π⁻¹ * 2⁻¹

private def S₁ : ℂ := ∑' n, term (fun n : ℕ => (f n : ℂ)) σ n * φ (c₀ * log (n / x))

private def S₂ : ℂ := A * ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), rexp (-u * (σ - 1)) * φ (c₀ * u)

/-- A key statistic in the Wiener--Ikehara analysis involving an exponent `σ`, a test
function `φ`, and a scale parameter `x`. -/
private def S : ℂ := S₁ f σ φ x - S₂ A σ φ x

private lemma S₂_one : S₂ A 1 φ x = A * ∫ u in Ici (-log x), φ (c₀ * u) := by
  simp [S₂]

/- The data and hypotheses for the Wiener-Ikehara theorem, supplied as individual hypotheses:
a nonnegative function `f` (`hpos`) obeying a Chebyshev-type bound with constant `C` (`bound`),
an asymptotic constant `A`, and a continuous extension `G` of `s ↦ LSeries f s - A / (s - 1)`
to `re s ≥ 1` (`hG`, `hG'`). -/
variable {f : ℕ → ℝ} {C A : ℝ} {G : ℂ → ℂ} (bound : ∀ n, ∑ i ∈ .range n, f i ≤ C * n)
  (hG : ContinuousOn G {s | 1 ≤ s.re})
  (hG' : EqOn G (fun s ↦ LSeries (fun n : ℕ => (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable (fun n : ℕ => (f n : ℂ)) (σ : ℂ) := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) ?_ hpos zero_le_one (by simpa)
  refine isBigO_of_le' (c := 2 * C) _ fun n ↦ ?_
  rw [norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ hpos k), rpow_one, Real.norm_natCast]
  calc
    _ ≤ ∑ k ∈ .range (2 * n), f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (by grind) fun k _ _ ↦ hpos k
    _ ≤ _ := (bound (2 * n)).trans_eq (by push_cast; ring)

include hx in
private lemma fourierChar_neg_mul_log_div {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    (𝐞 (-(c₀ * log (n / x) * t)) : ℂ) = x ^ (t * I) / n ^ (t * I) := by
  simp [fourierChar_apply, cpow_def_of_ne_zero, hx.ne', hn, ← Complex.exp_sub, log_div,
    ofReal_log, hx.le]
  congr
  field

include bound hpos hx hσ in
private lemma sum_term_mul_fourier_eq :
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ => (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ => (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ => (f n : ℂ)) σ n‖).mono' (by fun_prop)
          (.of_forall fun t ↦ by simp)
      · simpa [integral_const_mul] using
          (lSeriesSummable bound hpos hσ).norm.mul_right (∫ t, ‖ψ t‖)
    _ = _ := by
      congr with t
      rw [LSeries, mul_assoc, ← tsum_mul_right]
      congr with n
      by_cases hn : n = 0
      · simp [*]
      rw [Circle.smul_def, fourierChar_neg_mul_log_div hx hn]
      simp [cpow_add, field, *]

private lemma integral_cexp_neg_mul_Ioi_neg_log {z : ℂ} (hx : 0 < x) (hz : 0 < z.re) :
    (∫ u : ℝ in Ioi (-log x), cexp (-z * u)) = (x : ℂ)^z / z := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hz), cpow_def_of_ne_zero (by exact_mod_cast hx.ne')]
  rw [← ofReal_log hx.le]
  push_cast
  ring_nf

include hx hσ in
private lemma mul_integral_exp_mul_fourierChar_eq (t : ℝ) :
    ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      x ^ (t * I) / (σ + t * I - 1) := by
  have : ∫ u in Ici (-log x), (rexp (-u * (σ - 1)) : ℂ) * 𝐞 (-(t * (c₀ * u))) =
      ∫ u in Ioi (-log x), cexp (-(σ - 1 + t * I) * u) := by
    rw [integral_Ici_eq_integral_Ioi]
    congr with u
    push_cast [fourierChar_apply, ← Complex.exp_add]
    congr 1
    field
  rw [this, integral_cexp_neg_mul_Ioi_neg_log hx (by simpa using hσ), ofReal_cpow hx.le,
    mul_div_assoc', ← cpow_add _ _ (mod_cast hx.ne')]
  push_cast
  ring_nf

include hx hσ in
private lemma integral_exp_mul_fourier_eq :
    S₂ A σ (𝓕 ψ) x = A * ∫ t, (1 / (σ + t * I - 1)) * ψ t * x ^ (t * I) := by
  have hint : IntegrableOn (fun u ↦ rexp (-u * (σ - 1))) (Ici (-log x)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    convert! exp_neg_integrableOn_Ioi (-log x) (sub_pos.mpr hσ) using 1
    ext u; ring_nf
  rw [S₂, mul_assoc]; congr 1
  calc
  _ = ↑(x ^ (1 - σ)) * ∫ u in Ici (-log x),
      ∫ t, (rexp (-u * (σ - 1)) : ℂ) • 𝐞 (-(t * (c₀ * u))) • ψ t := by
    simp_rw [fourier_coe, fourier_real_eq, ← smul_eq_mul, ← integral_smul]
  _ = ↑(x ^ (1 - σ)) * ∫ t, ∫ u in Ici (-log x), _ :=
    congr(_ * $(integral_integral_swap ((Integrable.mul_prod hint ψ.integrable.norm).mono'
      (by fun_prop) (.of_forall fun ⟨u, t⟩ ↦ by simp [Complex.norm_exp]))))
  _ = _ := by
    rw [← integral_const_mul]
    congr with t
    simp_rw [Circle.smul_def, smul_smul, smul_eq_mul, integral_mul_const]
    rw [← mul_assoc, mul_integral_exp_mul_fourierChar_eq hx hσ]
    ring

include hx in
private lemma continuous_cpow_mul_I : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
  continuous_const.cpow (by fun_prop) (by simp [hx])

include bound hpos hG hG' hx in
/-- The main result of this section: an initial Fourier identity expressing a sum of
`f` as an error term of Fourier integral type. -/
private lemma sum_term_mul_sub_mul_integral_eq {ψ : 𝓢(ℝ, ℂ)} (hψ : HasCompactSupport ψ)
    {σ : ℝ} (hσ : 1 < σ) : S f A σ (𝓕 ψ) x = ∫ t : ℝ, G (σ + t * I) * ψ t * x ^ (t * I) := by
  have hσt (t : ℝ) : 1 < (σ + t * I).re := by simpa using hσ
  have (t : ℝ) : (σ : ℂ) + t * I - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hσ)
  have hcpow := continuous_cpow_mul_I hx
  have hGc : Continuous fun t : ℝ ↦ G (σ + t * I) :=
    hG.comp_continuous (by fun_prop) fun t ↦ (hσt t).le
  have hint₁ : Integrable fun t : ℝ ↦ G (σ + t * I) * ψ t * x ^ (t * I) :=
    ((hGc.mul ψ.continuous).mul hcpow).integrable_of_hasCompactSupport hψ.mul_left.mul_right
  have hint₂ : Integrable fun t : ℝ ↦ A * (1 / (σ + t * I - 1) * ψ t * x ^ (t * I)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) hψ.mul_left.mul_right.mul_left
  rw [S, sum_term_mul_fourier_eq bound hpos ψ hx hσ, integral_exp_mul_fourier_eq ψ hx hσ,
    sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add hint₁ hint₂]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [hG' (hσt t)]
  ring

end FourierIdentities

section Weight

variable {a c t x : ℝ} {n : ℕ}

/-- A weight function appearing in the analysis. -/
private def w (t : ℝ) : ℝ := (t * (1 + (c₀ * log t) ^ 2))⁻¹

private lemma w_nonneg (ht : 0 ≤ t) : 0 ≤ w t := by rw [w]; positivity

private lemma hasDerivAt_w (ht : t ≠ 0) : HasDerivAt w
    (- (c₀ ^ 2 * (log t + 1) ^ 2 + (1 - c₀) * (1 + c₀)) * w t ^ 2) t := by
  have : HasDerivAt (fun t ↦ t * (1 + (c₀ * log t) ^ 2))
      (1 + 2 * c₀ ^ 2 * log t + (c₀ * log t) ^ 2) t := by
    convert! (hasDerivAt_id' t).mul ?_ (d' := 2 * c₀ ^ 2 * t⁻¹ * log t) using 1
    · grind
    convert! (((hasDerivAt_log ht).const_mul _).pow (f' := c₀ * t⁻¹) 2).const_add _ using 1
    ring
  unfold w
  convert! this.inv (by positivity) using 1
  grind

private lemma antitoneOn_w : AntitoneOn w (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun _ _ ↦ (hasDerivAt_w (by grind)).continuousAt.continuousWithinAt)
    (fun _ _ ↦ (hasDerivAt_w (fun _ ↦ by simp_all)).hasDerivWithinAt)
    fun x _ ↦ ?_
  have : 0 < c₀ ^ 2 * (log x + 1) ^ 2 + (1 - c₀) * (1 + c₀) := by
    have : π⁻¹ ≤ 2⁻¹ := by simp [field, two_le_pi]
    positivity [(by nlinarith : 0 < 1 - π⁻¹ * 2⁻¹)]
  simp only [neg_mul, Left.neg_nonpos_iff]
  positivity

private lemma integrableOn_mul_w_div (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * w (t / c)) (Ici 0) := by
  have (t) (ht : 0 < t) : t⁻¹ • (a * c * (1 + (c₀ * (log t - log c)) ^ 2)⁻¹) = a * w (t / c)
      := by
    have : 0 < 1 + (c₀ * (log t - log c)) ^ 2 := by positivity
    simp [w, log_div ht.ne' hc.ne', field]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact ((APWICompat.log_integrable _).2
    (((APWICompat.inv_sq_integrable (by positivity)).comp_sub_right _).const_mul _)).congr_fun
    this measurableSet_Ioi

private lemma antitoneOn_inv_mul_w_div (hx : 0 < x) :
    AntitoneOn (fun t ↦ x⁻¹ * w (t / x)) (Ioc 0 n) := by
  intro u ⟨_, _⟩ v ⟨_, _⟩ huv
  apply mul_le_mul le_rfl ?_ (w_nonneg (by positivity)) (by positivity)
  exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by grw [huv])

private lemma integrableOn_inv_mul_w_div (hx : 0 < x) :
    IntegrableOn (fun t ↦ x⁻¹ * w (t / x)) (Icc 0 n) :=
  .mono_set (integrableOn_mul_w_div (by positivity)) Icc_subset_Ici_self

private lemma inv_mul_w_div (hx : x ≠ 0) (t : ℝ) :
    x⁻¹ * w (t / x) = (t * (1 + (c₀ * log (t / x)) ^ 2))⁻¹ := by
  rw [w, ← mul_inv, ← mul_assoc, mul_div_cancel₀ t hx]

private lemma inv_mul_w_div_le_one (hx : x ≠ 0) (ht : 1 ≤ t) : x⁻¹ * w (t / x) ≤ 1 := by
  rw [inv_mul_w_div hx]
  exact inv_le_one_of_one_le₀ <| one_le_mul_of_one_le_of_one_le ht <|
    le_add_of_nonneg_right (sq_nonneg _)

private lemma antitone_ite_w (hx : 0 < x) :
    Antitone fun i : ℕ ↦ if i = 0 then (1 : ℝ) else x⁻¹ * w (i / x) := by
  intro i j hij
  rcases eq_or_ne j 0 with rfl | hj
  · simp [Nat.le_zero.mp hij]
  simp only [hj, ↓reduceIte]
  split_ifs with hi
  · exact inv_mul_w_div_le_one hx.ne' (mod_cast Nat.one_le_iff_ne_zero.mpr hj)
  · gcongr
    exact antitoneOn_w (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) (by gcongr)

end Weight

section LimitingFourierIdentity

private lemma tendsto_integral_mul_cpow_mul_I {ψ : ℝ → ℂ} :
    Tendsto (fun x : ℝ ↦ ∫ t, ψ t * x ^ (t * I)) atTop (𝓝 0) := by
  have : ∀ᶠ x : ℝ in atTop, ∫ t, ψ t * x ^ (t * I) = ∫ t, ψ t * exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx'
    refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
    simp [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx', mul_assoc]
  simp_rw [tendsto_congr' this]
  convert_to Tendsto (fun x ↦ 𝓕 ψ (-c₀ * log x)) atTop (𝓝 0)
  · ext; congr with _
    simp only [← ofReal_mul, mul_comm (ψ _), fourierChar, Circle.exp,
      innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, AddChar.coe_mk, mul_neg]
    congr; field
  exact (zero_at_infty_fourier ψ).comp <| Tendsto.mono_right
    (tendsto_log_atTop.const_mul_atTop_of_neg (by simp [pi_pos])) atBot_le_cocompact

private abbrev C₀ := 1 + ∫ t in Ioi 0, w t

private lemma C₀_nonneg : 0 ≤ C₀ :=
  add_nonneg zero_le_one (setIntegral_nonneg measurableSet_Ioi (by grind [w_nonneg]))

variable {x : ℝ} (Ψ : 𝓢(ℝ, ℂ)) (hΨ : HasCompactSupport Ψ) (hx : 1 ≤ x) (n : ℕ)

include hx in
private lemma sum_range_ite_w_le :
    ∑ i ∈ .range n, (if i = 0 then 1 else x⁻¹ * w (i / x)) ≤ 1 + ∫ t in Ioi 0, w t := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rcases n with _ | m
  · simpa using C₀_nonneg
  simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte]
  rw [add_comm _ (1 : ℝ)]
  gcongr
  calc
    _ ≤ ∫ t in 0..m, x⁻¹ * w (t / x) := by
      simpa using APWICompat.regularized_comparison 0 m (fun t ↦ x⁻¹ * w (t / x))
        (by simpa using antitoneOn_inv_mul_w_div hx₀)
        (by simpa using integrableOn_inv_mul_w_div hx₀)
    _ = ∫ t in 0..m / x, w t := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div w hx₀.ne',
        zero_div, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hx₀.ne', one_mul]
    _ ≤ ∫ t in Ioi 0, w t := by
      rw [intervalIntegral.integral_of_le (by positivity)]
      exact setIntegral_mono_set
        (by simpa using (integrableOn_mul_w_div (a := 1) zero_lt_one).mono_set Ioi_subset_Ici_self)
        (eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) fun t ht ↦ w_nonneg ht.le)
        Ioc_subset_Ioi_self.eventuallyLE

include bound hpos hx in
private lemma bound_sum_log_range :
    ∑ i ∈ .range n, ‖f i‖ / i * (1 + (c₀ * log (i / x)) ^ 2)⁻¹ ≤ C * C₀ := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have := C_nonneg bound hpos
  calc
    _ ≤ ∑ i ∈ .range n, ‖f i‖ * (if i = 0 then 1 else x⁻¹ * w (i / x)) := by
      gcongr 1 with i
      by_cases i = 0 <;> simp [*, w, field]
    _ ≤ ∑ i ∈ .range n, C * (if i = 0 then 1 else x⁻¹ * w (i / x)) :=
      APWICompat.weighted_comparison
        (fun k ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        (antitone_ite_w hx₀) n
    _ ≤ C * C₀ := by
      rw [← Finset.mul_sum]
      gcongr
      exact sum_range_ite_w_le hx n

include bound hpos hx in
private lemma summable_sum_log_range :
    Summable fun n ↦ ‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹ := summable_of_sum_range_le
  (fun _ ↦ by positivity) (fun n ↦ by simpa using bound_sum_log_range bound hpos hx n)

private lemma norm_term_mul_le (x : ℝ) (f : ℕ → ℂ) (n : ℕ) :
    ‖(term f 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ ≤
    Ψ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul (1 / (2 * π) * log (n / x)))
    (norm_nonneg (f n / n)) using 1
  · simp [term_of_ne_zero']
  · simp; grind

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      apply Continuous.mul _ ((𝓕 Ψ).continuous.comp continuous_const)
      apply Continuous.div continuous_const
      · exact Complex.continuous_ofReal.const_cpow (Or.inl (by exact_mod_cast hn))
      · intro t
        exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ => (f n : ℂ)) n).trans_eq (by simp))
    simp only [norm_mul]
    gcongr
    exact norm_term_le_of_re_le_re _ (by simpa using hσ.le) n

include hx in
private theorem tendsto_S₂ : Tendsto (S₂ A · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₂ A 1 (𝓕 Ψ) x)) := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  apply Tendsto.mul
  · exact (Continuous.tendsto (by fun_prop (disch := simp [hx₀.ne'])) 1).mono_left
      nhdsWithin_le_nhds
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ x * ‖𝓕 Ψ (c₀ * t)‖)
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

include hG hΨ hx in
private theorem tendsto_integral_G_mul :
    Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, G (σ + t * I) * Ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * Ψ t * x ^ (t * I))) := by
  have hcpow := continuous_cpow_mul_I (zero_lt_one.trans_le hx)
  have hGc : Continuous fun p : ℝ × ℝ ↦ G (max p.1 1 + p.2 * I) :=
    hG.comp_continuous (by fun_prop) fun p ↦ by simp
  have hF : Continuous (uncurry fun σ t : ℝ ↦ G (max σ 1 + t * I) * Ψ t * x ^ (t * I)) :=
    (hGc.mul (Ψ.continuous.comp continuous_snd)).mul (hcpow.comp continuous_snd)
  have hI (σ : ℝ) : ∫ (t : ℝ) in tsupport Ψ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) =
      ∫ t : ℝ, G (max σ 1 + t * I) * Ψ t * x ^ (t * I) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      simp [image_eq_zero_of_notMem_tsupport ht]
  have := (continuous_parametric_integral_of_continuous (μ := volume) hF hΨ).tendsto 1
  simp only [hI] at this
  simp only [max_self, ofReal_one] at this
  refine (this.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  simp only [max_eq_left hσ.le]

include bound hG hG' hpos hΨ in
private lemma tendsto_S_one_fourier_of_hasCompactSupport :
    Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  apply (tendsto_integral_mul_cpow_mul_I (ψ := fun t ↦ G (1 + t * I) * (Ψ t))).congr'
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [S]
  apply (tendsto_nhds_unique_of_eventuallyEq ((tendsto_S₁ bound hpos Ψ hx).sub (tendsto_S₂ Ψ hx))
    (tendsto_integral_G_mul hG Ψ hΨ hx) _).symm
  exact (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun σ hσ ↦
    sum_term_mul_sub_mul_integral_eq bound hG hG' hpos (by linarith) hΨ hσ))

end LimitingFourierIdentity

section LimitingFourierIdentitySchwartz

variable (Ψ φ φ' : 𝓢(ℝ, ℂ)) {x : ℝ} (hx : 1 ≤ x)

private lemma norm_setIntegral_fourier_le (x : ℝ) :
    ‖∫ u in Ici (-log x), 𝓕 Ψ (c₀ * u)‖ ≤ Ψ.Q * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹ := by
  have hint : Integrable fun u : ℝ ↦ Ψ.Q * (1 + (c₀ * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' (by positivity)).const_mul _
  rw [← integral_const_mul]
  exact (norm_integral_le_of_norm_le hint.integrableOn
    (.of_forall fun u ↦ Ψ.norm_fourier_le_Q_mul _)).trans
    (setIntegral_le_integral hint (.of_forall fun _ ↦ mul_nonneg Ψ.Q_nonneg (by positivity)))

include bound hpos hx in
private lemma summable_term_mul : Summable fun n ↦ ‖(term (fun n : ℕ => (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ => (f n : ℂ)))
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hfsub : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' :=
    (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)).map_sub _ _
  simp only [S, S₁, S₂_one, hfsub, sub_apply, mul_sub, ofReal_one]
  rw [Summable.tsum_sub (hs φ) (hs φ'), integral_sub (hi φ) (hi φ')]
  ring

include bound hpos in
/-- `φ ↦ S f A 1 (𝓕 φ) x` is bounded by a multiple of the seminorm `φ.Q`, uniformly in `x ≥ 1`. -/
private lemma exists_norm_S_one_le :
    ∃ K, ∀ (φ : 𝓢(ℝ, ℂ)) {x : ℝ}, 1 ≤ x → ‖S f A 1 (𝓕 φ) x‖ ≤ φ.Q * K := by
  refine ⟨C * C₀ + |A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹, fun φ x hx ↦ ?_⟩
  have h₁ : ‖S₁ f 1 (𝓕 φ) x‖ ≤ φ.Q * (C * C₀) := by
    rw [S₁, ofReal_one]
    refine (norm_tsum_le_tsum_norm (summable_term_mul bound hpos φ hx)).trans ?_
    calc
      _ ≤ ∑' n, φ.Q * (‖f n‖ / n * (1 + (c₀ * log (n / x)) ^ 2)⁻¹) :=
        (summable_term_mul bound hpos φ hx).tsum_mono
          ((summable_sum_log_range bound hpos hx).mul_left _)
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ => (f n : ℂ)) n).trans_eq (by simp)
      _ ≤ _ := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_le_of_sum_range_le (fun _ ↦ by positivity)
          (bound_sum_log_range bound hpos hx)) φ.Q_nonneg
  have h₂ : ‖S₂ A 1 (𝓕 φ) x‖ ≤ φ.Q * (|A| * ∫ u, (1 + (c₀ * u) ^ 2)⁻¹) := by
    simp only [S₂_one, norm_mul, norm_real, norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_setIntegral_fourier_le φ x) (abs_nonneg A)).trans_eq
      (by ring)
  rw [S]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (mul_add ..).symm)

include bound hG hG' hpos in
private lemma tendsto_S_one_fourier : Tendsto (S f A 1 (𝓕 Ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := exists_norm_S_one_le (A := A) bound hpos
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨φ, hφQ : _ < ε / 2, hφcs⟩ := SchwartzMap.dense_hasCompactSupport.inter_open_nonempty
    {φ | (Ψ - φ).Q * K < ε / 2}
    (isOpen_lt ((SchwartzMap.continuous_Q.comp (by fun_prop)).mul continuous_const)
      continuous_const)
    ⟨Ψ, by simpa [Q] using half_pos hε⟩
  filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp
    (tendsto_S_one_fourier_of_hasCompactSupport bound hG hG' hpos φ hφcs) (ε / 2)
    (half_pos hε)] with x hx hφ
  rw [dist_zero_right] at hφ ⊢
  calc
    _ = ‖S f A 1 (𝓕 (Ψ - φ)) x + S f A 1 (𝓕 φ) x‖ := by
      rw [S_one_sub bound hpos Ψ φ hx, sub_add_cancel]
    _ < _ := by grw [norm_add_le, hφ, hK (Ψ - φ) hx, hφQ]; grind

end LimitingFourierIdentitySchwartz

section Smooth

variable {ψ : ℝ → ℂ} (hsmooth : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hplus : tsupport ψ ⊆ Ioi 0)

include hplus in
private lemma eventually_eq_zero_of_tsupport_subset : ∀ᶠ x in 𝓝 0, ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ lt_irrefl 0 <| mem_Ioi.mp (hplus h))

include hsupp hplus in
private theorem hasCompactSupport_comp_exp : HasCompactSupport (ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp ⊢
  exact ⟨tendsto_exp_atBot <| eventually_eq_zero_of_tsupport_subset hplus,
    tendsto_exp_atTop hsupp.2⟩

/-- If `ψ` vanishes near `0`, then eventually `∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y`. -/
private lemma eventually_setIntegral_Ioi_inv_eq (hψ : ∀ᶠ x in 𝓝 0, ψ x = 0) :
    ∀ᶠ x : ℝ in atTop, ∫ y in Ioi x⁻¹, ψ y = ∫ y in Ioi 0, ψ y := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp hψ
  filter_upwards [eventually_gt_atTop ε⁻¹] with x hx
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (inv_pos.mpr ((inv_pos.mpr hε).trans hx)).le) fun y ⟨hy, hy'⟩ ↦ h ?_).symm
  rw [Real.dist_eq, sub_zero, abs_of_pos hy]
  exact (not_lt.mp hy').trans_lt (inv_lt_of_inv_lt₀ hε hx)

include hsmooth hsupp hplus in
/-- `y ↦ y * ψ y`, written in the variable `c₀ * log y`, is a Fourier transform. -/
private lemma exists_fourier_eq : ∃ g : 𝓢(ℝ, ℂ), ∀ y > 0, 𝓕 g (c₀ * log y) = y * ψ y := by
  let h x := rexp (2 * π * x) * ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ fun x ↦ rexp (2 * π * x) := (contDiff_const.mul contDiff_id).exp
    exact (ofRealCLM.contDiff.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    simpa using! (hasCompactSupport_comp_exp hsupp hplus).comp_smul two_pi_pos.ne' |>.mul_left
  refine ⟨𝓕⁻ (h2.toSchwartzMap h1), fun y hy ↦ ?_⟩
  simp only [fourier_fourierInv_eq, HasCompactSupport.toSchwartzMap_toFun, h]
  field_simp
  rw [exp_log hy]

include bound hG hG' hpos hsmooth hsupp hplus in
/-- A smoothed *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function with `∑ i < n, f i ≤ C * n` whose L-series has a simple pole at `s = 1` with residue `A`
and otherwise extends continuously to the closed half-plane `re s ≥ 1`, then `f` behaves like `A`
asymptotically with respect to smooth weights with compact support in `(0, ∞)`. -/
lemma tendsto_sum_div_smooth : Tendsto (fun x ↦ (∑' n, f n * ψ (n / x)) / x)
    atTop (𝓝 (A * ∫ y in Ioi 0, ψ y)) := by
  obtain ⟨g, hg⟩ := exists_fourier_eq hsmooth hsupp hplus
  have h3 : ∀ᶠ x in atTop,
      S f A 1 (𝓕 g) x = ∑' n, f n * ψ (n / x) / x - A * ∫ y in Ioi 0, ψ y := by
    filter_upwards [eventually_gt_atTop 0, eventually_setIntegral_Ioi_inv_eq
      (eventually_eq_zero_of_tsupport_subset hplus)] with x hx hint
    simp only [S, S₁, S₂_one, ← hint, ofReal_one]
    congr 1
    · refine tsum_congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [(eventually_eq_zero_of_tsupport_subset hplus).self_of_nhds]
      rw [hg _ (by positivity)]
      simp [term, hn, field]
    · rw [integral_Ici_eq_integral_Ioi, show x⁻¹ = rexp (-log x) by rw [Real.exp_neg, exp_log hx],
        ← integral_comp_exp_Ioi]
      exact congr(_ * $(setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        rw [real_smul, ← hg _ (exp_pos u), Real.log_exp]))
  simpa [tendsto_sub_nhds_zero_iff, tsum_div_const] using
    (tendsto_S_one_fourier bound hG hG' hpos g).congr' h3

include bound hG hG' hpos in
/-- A version of smoothed Wiener-Ikehara for real-valued cutoffs. -/
lemma tendsto_sum_div_smooth_real {Ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ Ψ)
    (hsupp : HasCompactSupport Ψ) (hplus : tsupport Ψ ⊆ Ioi 0) :
    Tendsto (fun x ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (𝓝 (A * ∫ y in Ioi 0, Ψ y)) := by
  have := (continuous_re.tendsto _).comp (tendsto_sum_div_smooth bound hG hG' hpos
      (ofRealCLM.contDiff.comp hsmooth) (hsupp.comp_left rfl)
      (by rwa [tsupport, support_comp_eq]; simp))
  simp at this; norm_cast at this

end Smooth

/-- A smooth Urysohn lemma for cutoffs supported away from the
origin, additionally controlling the integral of the cutoff from above and below by the lengths of
`Ioo a d` and `Icc b c` respectively. -/
private lemma exists_cutoff {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioi 0 ∧
      indicator (Icc b c) 1 ≤ ψ ∧ ψ ≤ indicator (Ioo a d) 1 ∧
      c - b ≤ ∫ y in Ioi 0, ψ y ∧ ∫ y in Ioi 0, ψ y ≤ d - a := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) (𝓘(ℝ, ℝ))
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  rw [contMDiff_iff_contDiff] at h1
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2) (fun hx ↦ (notMem_support.mp (h3.symm ▸ hx)).le)
  have h8 : tsupport ψ ⊆ Ioi 0 := by grind [tsupport, closure_Ioo]
  have h9 : Integrable ψ := h1.continuous.integrable_of_hasCompactSupport h5
  have h10 : ∫ y in Ioi 0, ψ y = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      notMem_support.1 fun h ↦ hx (h8 (subset_tsupport _ h))
  have h11 {s} (hs : MeasurableSet s) (hs' : volume s ≠ ⊤) : Integrable (indicator s (1 : ℝ → ℝ))
    := (integrable_indicator_iff hs).2 (integrableOn_const hs' (by simp))
  refine ⟨ψ, h1, h5, h8, h6, h7, ?_, ?_⟩
  · rw [h10, ← volume_real_Icc_of_le hbc, ← integral_indicator_one measurableSet_Icc]
    exact integral_mono (h11 measurableSet_Icc (by simp)) h9 h6
  · rw [h10, ← volume_real_Ioo_of_le (by order), ← integral_indicator_one measurableSet_Ioo]
    exact integral_mono h9 (h11 measurableSet_Ioo (by simp)) h7

include hpos bound hG hG' in
private lemma A_nonneg : 0 ≤ A := by
  obtain ⟨ψ, h1, h2, h3, h4, -, h6, -⟩ :=
    exists_cutoff one_pos one_lt_two (by norm_num : (2 : ℝ) ≤ 3) (by norm_num : (3 : ℝ) < 4)
  have hψ (y : ℝ) : 0 ≤ ψ y := (indicator_nonneg (fun _ _ ↦ zero_le_one) y).trans (h4 y)
  refine nonneg_of_mul_nonneg_left (ge_of_tendsto
    (tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3) ?_) (by linarith)
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact div_nonneg (tsum_nonneg fun n ↦ mul_nonneg (hpos n) (hψ _)) hx

private lemma summable_mul {x : ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable fun n ↦ f n * g (n / x) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  simp only [HasFiniteSupport, support_mul]
  apply Finite.inter_of_right
  rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi ↦ by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

private lemma hasCompactSupport_indicator_Ico (u v : ℝ) :
    HasCompactSupport (indicator (Ico u v) (1 : ℝ → ℝ)) :=
  .of_support_subset_isCompact isCompact_Icc (support_indicator_subset.trans Ico_subset_Icc_self)

private lemma tsum_mul_indicator_Ico {N : ℕ} (hN : (0 : ℝ) < N) (u : ℝ) :
    ∑' n, f n * (indicator (Ico u 1) 1 (n / N)) = ∑ i ∈ .Ico ⌈u * N⌉₊ N, f i := by
  rw [tsum_eq_sum (s := .Ico ⌈u * N⌉₊ N)]
  · apply Finset.sum_congr rfl
    simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]
  · simp +contextual [Nat.ceil_le, le_div_iff₀, div_lt_iff₀, hN]

include bound hG hG' hpos in
private lemma eventually_lt_sum_range_div {c : ℝ} (hc : c < A) :
    ∀ᶠ N : ℕ in atTop, c < (∑ i ∈ .range N, f i) / N := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < _ := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A * (1 - 3 * ε)) (Ioi 0) 0) (Ioi_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/3))).exists
  obtain ⟨ψ, h1, h2, h3, -, h5, _, -⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 - ε < 1)
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Ioi_mem_nhds (by nlinarith [A_nonneg bound hG hG' hpos])
    (a := c)), eventually_gt_atTop 0] with N hN1 _
  have : (0 : ℝ) < N := by norm_cast
  refine hN1.trans_le ?_
  simp only [comp_apply]
  grw [(h5.trans (indicator_le_indicator_of_subset (by grind : Ioo ε 1 ⊆ Ico 0 1) (by simp))) _,
    tsum_mul_indicator_Ico this, zero_mul, Nat.ceil_zero, Nat.Ico_zero_eq_range]
  exacts [hpos _, summable_mul h2 this, summable_mul (hasCompactSupport_indicator_Ico 0 1) this]

include bound hG hG' hpos in
private lemma eventually_sum_range_div_lt {c : ℝ} (hc : A < c) :
    ∀ᶠ N : ℕ in atTop, (∑ i ∈ .range N, f i) / N < c := by
  have hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _ < c := (by fun_prop : ContinuousWithinAt
      (fun ε ↦ A + 2 * C * ε + ε) (Ioi 0) 0) (Iio_mem_nhds (by grind))
  obtain ⟨ε, _, hε, _⟩ := (hg.and (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))).exists
  obtain ⟨ψ, h1, h2, h3, h4, -, -, _⟩ := exists_cutoff hε (by linarith : ε < 2 * ε)
    (by linarith) (by linarith : 1 < 1 + ε)
  have hcψ : A * ∫ y in Ioi 0, ψ y < c - 2 * C * ε - ε := by
    nlinarith [A_nonneg bound hG hG' hpos]
  filter_upwards [(tendsto_sum_div_smooth_real bound hG hG' hpos h1 h2 h3).comp
    tendsto_natCast_atTop_atTop (Iio_mem_nhds hcψ), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds hε)] with N hN1 _ hN3
  have hN : (0 : ℝ) < N := by norm_cast
  grw [← Finset.sum_range_add_sum_Ico _ (by rw [Nat.ceil_le]; nlinarith : ⌈2 * ε * N⌉₊ ≤ N),
    add_div, ← tsum_mul_indicator_Ico hN, ((indicator_le_indicator_of_subset Ico_subset_Icc_self
    (by simp)).trans h4) _, (by exact hN1 : (∑' n, f n * ψ (n / N)) / N < _),
    bound, Nat.ceil_lt_add_one, mul_add, add_div, mul_one, hN3]
  · field_simp; grind
  · exact C_nonneg bound hpos
  · positivity
  exacts [hpos _, summable_mul (hasCompactSupport_indicator_Ico _ _) hN, summable_mul h2 hN]

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n < N`; see
`WienerIkehara.tendsto_sum_div` for the version summing over reals `n ≤ x`. -/
theorem tendsto_sum_range_div : Tendsto (fun N ↦ (∑ i ∈ .range N, f i) / N) atTop (𝓝 A) :=
  tendsto_order.mpr ⟨fun _ ↦ eventually_lt_sum_range_div bound hG hG' hpos,
    fun _ ↦ eventually_sum_range_div_lt bound hG hG' hpos⟩

include bound hG hG' hpos in
/-- The *Wiener-Ikehara Tauberian Theorem*, summing over naturals `n ≤ x` for real `x`; see
`WienerIkehara.tendsto_sum_range_div` for the version summing over naturals `n < N`. -/
theorem tendsto_sum_div : Tendsto (fun x ↦ (∑ n ∈ .Icc 0 ⌊x⌋₊, f n) / x) atTop (𝓝 A) := by
  have : Tendsto (fun x ↦ (∑ i ∈ .range (⌊x⌋₊ + 1), f i) / (⌊x⌋₊ + 1) * ((⌊x⌋₊ + 1) / x)) atTop
      (𝓝 A) := by
    rw [← mul_one A]
    apply Tendsto.mul
    · simpa [Function.comp_def] using (tendsto_sum_range_div bound hG hG' hpos).comp
        ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
    · convert (tendsto_nat_floor_div_atTop (R := ℝ)).add tendsto_inv_atTop_zero <;> grind
  apply this.congr'
  filter_upwards [eventually_gt_atTop 0] with x
  have : (⌊x⌋₊ : ℝ) + 1 ≠ 0 := by positivity
  rw [Nat.range_eq_Icc_zero_sub_one _ (by lia)]
  simp [field]

end WienerIkehara

end

noncomputable section

/-
Copyright (c) 2025 Alastair Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Irving, Terry Tao, Ruben Van de Velde
-/

/- Chebyshev comparisons backported from official Mathlib commit
99fb99cb24fb9e339255260a2090c4770563fa43 for Lean 4.33.1. -/

open ArithmeticFunction hiding log
open Nat hiding log
open Finset Filter Real Asymptotics
open scoped Nat.Prime Topology

namespace Chebyshev

theorem sum_range_vonMangoldt_le (N : ℕ) : ∑ i ∈ range N, Λ i ≤ (log 4 + 4) * N := by
  rcases eq_or_ne N 0 with rfl | h
  · simp
  grw [range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊), ← psi_eq_sum_Icc,
    psi_le_const_mul_self <| sub_nonneg_of_le <| one_le_cast_iff_ne_zero.mpr h,
    (by linarith : (N : ℝ) - 1 ≤ N)]

theorem isLittleO_psi_sub_theta_id : (ψ - θ) =o[atTop] id := by
  refine isBigO_psi_sub_theta_sqrt.trans_isLittleO ?_
  rw [isLittleO_iff_tendsto' (by filter_upwards with x hx; simp_all)]
  apply ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop).congr
  grind

theorem isLittleO_sum_vonMangoldt_with_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with P n, Λ n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' (.of_forall fun x ↦ ?_)).trans_isLittleO isLittleO_psi_sub_theta_id
  rw [Pi.sub_apply, norm_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    psi_sub_theta_eq_sum_not_prime]
  simp_rw [sum_filter, ← sum_sub_distrib, ite_and]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
  split_ifs <;> simp [*, vonMangoldt_apply_prime, abs_of_nonneg]

theorem isLittleO_primeCounting_mul_log_sub_theta :
    (fun x ↦ π ⌊x⌋₊ * log x - θ x) =o[atTop] id := by
  refine (integral_theta_div_log_sq_isLittleO.mul_isBigO (isBigO_refl log atTop)).congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2]
    grind [primeCounting_eq_theta_div_log_add_integral, Real.log_pos]
  · filter_upwards [eventually_gt_atTop 1] with x hx
    grind [log_pos hx]

theorem isLittleO_card_prime_with_mul_log_sum_prime_log_with (P : ℕ → Prop) [DecidablePred P] :
    (fun x : ℝ ↦ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ P p} : ℝ) * log x -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) =o[atTop] id := by
  refine (IsBigO.of_bound' ?_).trans_isLittleO isLittleO_primeCounting_mul_log_sub_theta
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hnonneg (n : ℕ) (hn : n ∈ Ioc 0 ⌊x⌋₊) : 0 ≤ log x - log n :=
    sub_nonneg.mpr (log_le_log (mod_cast (mem_Ioc.mp hn).1)
      ((Nat.le_floor_iff hx.le).mp (mem_Ioc.mp hn).2))
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib, Real.norm_of_nonneg <| sum_nonneg <| by grind]
  calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, _ :=
      sum_le_sum_of_subset_of_nonneg (by grind) (by grind)
    _ = π ⌊x⌋₊ * log x - θ x := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← primesLE_eq_filter_Ioc_zero,
        primesLE_card_eq_primeCounting, theta_eq_sum_primesLE]
    _ ≤ _ := le_norm_self _

end Chebyshev

end

noncomputable section

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/



open Nat hiding log
open ArithmeticFunction.vonMangoldt Filter LSeries Chebyshev Real Finset ZMod Asymptotics
open scoped Topology

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form, stated for a unit
`a` of `ZMod q`: the average of `residueClass a` over `[0, x]` tends to `(φ q)⁻¹`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_residueClass_div_atTop {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊, residueClass a n) / x) atTop (𝓝 (φ q)⁻¹) :=
  WienerIkehara.tendsto_sum_div (C := log 4 + 4) (G := LFunctionResidueClassAux a)
    (fun N ↦ (sum_le_sum fun i _ ↦ residueClass_le a i).trans (sum_range_vonMangoldt_le N))
    (continuousOn_LFunctionResidueClassAux a)
    (fun s hs ↦ by rw [eqOn_LFunctionResidueClassAux ha hs]; push_cast; ring)
    (residueClass_nonneg a)

/-- **The prime number theorem in arithmetic progressions**, von Mangoldt form.  For `a` coprime
to `q`, the von Mangoldt function summed over `n ≤ x` with `n ≡ a [MOD q]` grows like
`x / φ q`. -/
theorem ArithmeticFunction.vonMangoldt.tendsto_sum_modEq_div_atTop {q a : ℕ} [NeZero q]
    (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Icc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop (𝓝 (φ q)⁻¹) := by
  apply (tendsto_sum_residueClass_div_atTop ((isUnit_iff_coprime a q).mpr ha)).congr
  simp [residueClass, Set.indicator_apply, sum_filter, natCast_eq_natCast_iff]


namespace Chebyshev

/-- **The prime number theorem in arithmetic progressions**, `θ` form.  For `a` coprime to `q`,
`∑ p ≤ x, p ≡ a [MOD q], log p` (over primes `p`) is asymptotic to `x / φ q`. -/
theorem tendsto_sum_log_prime_modEq_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p ≡ a [MOD q], log p) / x) atTop
      (𝓝 (φ q)⁻¹) := by
  have hψ : Tendsto (fun x : ℝ ↦ (∑ n ∈ Ioc 0 ⌊x⌋₊ with n ≡ a [MOD q], Λ n) / x) atTop
      (𝓝 (φ q)⁻¹) :=
    (tendsto_sum_modEq_div_atTop ha).congr fun x ↦ by
      rw [sum_filter, sum_filter, ← add_sum_Ioc_eq_sum_Icc] <;> simp
  simpa using (hψ.sub (isLittleO_sum_vonMangoldt_with_sum_prime_log_with
    (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr <| by grind

end Chebyshev

namespace Nat

/-- For coprime a and q, the number
`π(x; q, a)` of primes `p ≤ x` with `p ≡ a [MOD q]` satisfies
`π(x; q, a) * log x / x → 1 / φ(q)`. -/
theorem tendsto_card_prime_modEq_mul_log_div_atTop {q a : ℕ} [NeZero q] (ha : a.Coprime q) :
    Tendsto (fun x : ℝ ↦ #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ p ≡ a [MOD q]} * Real.log x / x) atTop
      (𝓝 (φ q)⁻¹) := by
  simpa using ((tendsto_sum_log_prime_modEq_div_atTop ha).add
    (isLittleO_card_prime_with_mul_log_sum_prime_log_with
      (· ≡ a [MOD q])).tendsto_div_nhds_zero).congr fun x ↦ by grind

end Nat

end

noncomputable section

/-
Released under the Apache License, Version 2.0.
-/

/- Reciprocal mass on power bands from a prime-number-theorem counting asymptotic. -/

open Filter Topology Real MeasureTheory

namespace APPrimeMass

noncomputable def countSum (c : ℕ → ℝ) (x : ℝ) := ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k
noncomputable def kernel (t : ℝ) := (t * Real.log t)⁻¹

private theorem continuous_kernel {a b : ℝ} (ha : 1 < a) :
    ContinuousOn kernel (Set.Icc a b) := by
  intro x hx
  have h : 1 < x := ha.trans_le hx.1
  exact ((continuousAt_id.mul (Real.continuousAt_log (by linarith))).inv₀
    (mul_ne_zero (by change x ≠ 0; linarith) (Real.log_pos h).ne')).continuousWithinAt

private theorem integral_kernel {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, kernel t) = Real.log (Real.log b) - Real.log (Real.log a) := by
  rw [← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have h := ha.trans_le hx.1
    convert! (Real.hasDerivAt_log (by linarith : x ≠ 0)).log (Real.log_pos h).ne' using 1
    simp [kernel,div_eq_mul_inv,mul_comm]
  · exact (ContinuousOn.intervalIntegrable (by simpa only [Set.uIcc_of_le hab] using (continuous_kernel ha (b := b))))

private theorem count_integrable {a b : ℝ} (ha : 1 < a) (c : ℕ → ℝ) :
    IntegrableOn (fun t : ℝ => (t^2)⁻¹ * countSum c t) (Set.Ioc a b) := by
  refine (integrableOn_mul_sum_Icc c (by linarith : 0 ≤ a) ?_).mono_set Set.Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  intro x hx
  exact ((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (by change x ≠ 0; linarith [hx.1]))).continuousWithinAt

private theorem abel_band {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (k:ℝ)⁻¹ * c k) =
      countSum c b / b - countSum c a / a +
      ∫ t in Set.Ioc a b, (t^2)⁻¹ * countSum c t := by
  have hh : ContinuousOn (fun t : ℝ => -(t^2)⁻¹) (Set.Icc a b) := by
    intro x hx
    exact (((continuousAt_id.pow 2).inv₀ (pow_ne_zero _ (by change x ≠ 0; linarith [hx.1]))).neg).continuousWithinAt
  have hd : ∀ t ∈ Set.Icc a b, deriv (fun t:ℝ => t⁻¹) t = -(t^2)⁻¹ := by
    intro x hx
    simp [deriv_inv']
  have H := sum_mul_eq_sub_sub_integral_mul (f:=fun t : ℝ => t⁻¹) c
    (by linarith : 0 ≤ a) hab (fun x hx =>
        differentiableAt_inv (by linarith [hx.1])) (hh.congr hd).integrableOn_Icc
  rw [H]
  have hint : (∫ t in Set.Ioc a b, deriv (fun t:ℝ => t⁻¹) t * countSum c t) =
      -(∫ t in Set.Ioc a b, (t^2)⁻¹ * countSum c t) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hd t (Set.Ioc_subset_Icc_self ht),neg_mul]
  change b⁻¹ * countSum c b - a⁻¹ * countSum c a - (∫ t in Set.Ioc a b, deriv (fun t:ℝ => t⁻¹) t * countSum c t) = _
  rw [hint]
  ring

private theorem band_kernel {X α β : ℝ} (hX : 1 < X) (hα : 0 < α) (hab : α ≤ β) :
    (∫ t in Set.Ioc (X ^ α) (X ^ β), kernel t) = Real.log (β / α) := by
  have hβ := hα.trans_le hab
  rw [integral_kernel (Real.one_lt_rpow hX hα) (Real.rpow_le_rpow_of_exponent_le hX.le hab),
    Real.log_rpow (zero_lt_one.trans hX), Real.log_rpow (zero_lt_one.trans hX),
    ← Real.log_div (mul_ne_zero hβ.ne' (Real.log_pos hX).ne') (mul_ne_zero hα.ne' (Real.log_pos hX).ne')]
  congr 1
  field_simp [(Real.log_pos hX).ne']

private theorem band_integral_bound (c : ℕ → ℝ) {a b C ε : ℝ} (ha : 1 < a)
    (hε : ∀ t ≥ a, |countSum c t * Real.log t / t - C| ≤ ε) :
    |(∫ t in Set.Ioc a b, (t^2)⁻¹ * countSum c t) -
      C * ∫ t in Set.Ioc a b, kernel t| ≤ ε * ∫ t in Set.Ioc a b, kernel t := by
  have hi : IntegrableOn kernel (Set.Ioc a b) := (continuous_kernel ha (b := b)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hc := count_integrable ha (b := b) c
  have he (t : ℝ) (ht : t ∈ Set.Ioc a b) :
      (t^2)⁻¹ * countSum c t = (countSum c t * Real.log t / t) * kernel t := by
    have h := ha.trans ht.1
    unfold kernel
    field_simp [(zero_lt_one.trans h).ne', (Real.log_pos h).ne']
  have hp (t : ℝ) (ht : t ∈ Set.Ioc a b) : 0 ≤ kernel t :=
    (inv_nonneg.mpr <| mul_nonneg (zero_lt_one.trans (ha.trans ht.1)).le (Real.log_pos (ha.trans ht.1)).le)
  have hlo := setIntegral_mono_on (hi.const_mul (C - ε)) hc measurableSet_Ioc
    (fun t ht => by
      rw [he t ht]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hε t ht.1.le)).1]) (hp t ht))
  have hup := setIntegral_mono_on hc (hi.const_mul (C + ε)) measurableSet_Ioc
    (fun t ht => by
      rw [he t ht]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp (hε t ht.1.le)).2]) (hp t ht))
  rw [integral_const_mul] at hlo hup
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem tendsto_band_of_count (c : ℕ → ℝ) {C α β : ℝ} (hα : 0 < α) (hab : α ≤ β)
    (hcount : Tendsto (fun x : ℝ => countSum c x * Real.log x / x) atTop (𝓝 C)) :
    Tendsto (fun X : ℝ => ∑ k ∈ Finset.Ioc ⌊X^α⌋₊ ⌊X^β⌋₊, (k:ℝ)⁻¹ * c k)
      atTop (𝓝 (C * Real.log (β / α))) := by
  have hβ := hα.trans_le hab
  have hA := tendsto_rpow_atTop hα
  have hB := tendsto_rpow_atTop hβ
  have H : Tendsto (fun x : ℝ => countSum c x / x) atTop (𝓝 0) := by
    apply (hcount.div_atTop Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    field_simp [(zero_lt_one.trans hx).ne', (Real.log_pos hx).ne']
  have J : Tendsto (fun X : ℝ => ∫ t in Set.Ioc (X^α) (X^β), (t^2)⁻¹ * countSum c t)
      atTop (𝓝 (C * Real.log (β / α))) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    let L := Real.log (β / α)
    let ε := δ / (|L| + 1)
    have he : 0 < ε := div_pos hδ (by positivity)
    have hδ' : ε * (|L| + 1) = δ := by dsimp [ε]; field_simp
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hcount ε he)
    filter_upwards [eventually_gt_atTop (1:ℝ), hA.eventually (eventually_ge_atTop K)] with X hX hA'
    rw [Real.dist_eq]
    have h := band_integral_bound c (b := X ^ β) (C := C) (ε := ε)
      (Real.one_lt_rpow hX hα) (fun t ht => (hK t (hA'.trans ht)).le)
    rw [band_kernel hX hα hab] at h
    exact h.trans_lt (by change ε * L < δ; nlinarith [le_abs_self L, mul_nonneg he.le (sub_nonneg.mpr (le_abs_self L))])
  have T := ((H.comp hB).sub (H.comp hA)).add J
  rw [sub_self, zero_add] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hX
  exact (abel_band (Real.one_lt_rpow hX hα) (Real.rpow_le_rpow_of_exponent_le hX.le hab) c).symm

end APPrimeMass

end

noncomputable section

/-
Released under the Apache License, Version 2.0.
-/

/- Reciprocal mass of primes in a fixed reduced residue class on a moving power band. -/

open Filter Topology

namespace APPrimeMass

theorem tendsto_prime_reciprocal_band_real {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) :
    Tendsto (fun X : ℝ =>
      ∑ p ∈ (Nat.primesLE ⌊X ^ β⌋₊ \ Nat.primesLE ⌊X ^ α⌋₊).filter
        (fun p : ℕ => (p : ZMod q) = a), (1 : ℝ) / p)
      atTop (𝓝 (Real.log (β / α) / q.totient)) := by
  classical
  let P (n : ℕ) := n.Prime ∧ n ≡ a.val [MOD q]
  let c (n : ℕ) : ℝ := if P n then 1 else 0
  have ha' : a.val.Coprime q := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using ha)
  have hc (x : ℝ) : countSum c x = ((Finset.Ioc 0 ⌊x⌋₊).filter P).card := by
    unfold countSum
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp [c, P, Nat.not_prime_zero]
  have T := tendsto_band_of_count c hα hab
    ((Nat.tendsto_card_prime_modEq_mul_log_div_atTop ha').congr (fun x => by rw [hc]))
  rw [show (q.totient : ℝ)⁻¹ * Real.log (β / α) = Real.log (β / α) / q.totient by ring] at T
  apply T.congr
  intro X
  have eqs : (Finset.Ioc ⌊X^α⌋₊ ⌊X^β⌋₊).filter P =
      (Nat.primesLE ⌊X^β⌋₊ \ Nat.primesLE ⌊X^α⌋₊).filter (fun p : ℕ => (p : ZMod q) = a) := by
    ext n
    have eqr : (n : ZMod q) = a ↔ n ≡ a.val [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE, P, eqr]
    grind
  rw [← eqs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  change (i:ℝ)⁻¹ * (if P i then 1 else 0) = (if P i then (1:ℝ)/i else 0)
  split <;> simp [one_div]

theorem tendsto_prime_reciprocal_band {q : ℕ} [NeZero q] {a : ZMod q}
    (ha : IsUnit a) {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) :
    Tendsto (fun N : ℕ =>
      ∑ p ∈ (Nat.primesLE ⌊(N:ℝ)^β⌋₊ \ Nat.primesLE ⌊(N:ℝ)^α⌋₊).filter
        (fun p : ℕ => (p : ZMod q) = a), (1 : ℝ) / p)
      atTop (𝓝 (Real.log (β / α) / q.totient)) :=
  (tendsto_prime_reciprocal_band_real ha hα hab).comp tendsto_natCast_atTop_atTop

end APPrimeMass

end

end

section

/-
Credit to @ehsanmok, MrSeizy, Rexyysilent, Marcus Buffett, senamakel and LordMike
for the generic estimates used from the checked Erdős 727 width-two proof,
https://github.com/lefttosolve2/open-math-agents/pull/62284 .
The width-three polynomial is Johan Land's. The registered progression is due to
@shunendo181-boop. The six-branch arguments below are adapted by @kaleidoKurt.
-/
namespace OMA.TripleCarry

open Finset Complex
open scoped BigOperators

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

@[local simp] lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  rw [phase, Complex.ofReal_add, add_mul, Complex.exp_add, phase, phase]

lemma phase_nat_mul (x : ℝ) (k : ℕ) : phase ((k : ℝ) * x) = phase x ^ k := by
  unfold phase
  rw [Complex.ofReal_mul, mul_assoc, Complex.ofReal_natCast, Complex.exp_nat_mul]

lemma phase_sub (x y : ℝ) : phase (x - y) = phase x * star (phase y) := by
  unfold phase
  rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  have h : Complex.exp ((y : ℂ) * Complex.I) *
      star (Complex.exp ((y : ℂ) * Complex.I)) = 1 := by
    change Complex.exp ((y : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((y : ℂ) * Complex.I)) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have h_inv : star (Complex.exp ((y : ℂ) * Complex.I)) =
      (Complex.exp ((y : ℂ) * Complex.I))⁻¹ :=
    eq_inv_of_mul_eq_one_right h
  rw [div_eq_mul_inv, h_inv]

lemma abs_le_norm_phase_sub_one {x : ℝ} (hx : |x| ≤ 1) :
    |x| ≤ 2 * ‖phase x - 1‖ := by
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsin : 2 / Real.pi * |x| ≤ Real.sin |x| :=
    Real.mul_le_sin (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have hsn : |Real.sin x| = Real.sin |x| := by
    have hnonneg : 0 ≤ Real.sin |x| := (mul_nonneg (by positivity) (abs_nonneg _)).trans hsin
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hnonneg ⊢
      exact abs_of_nonneg hnonneg
    · rw [abs_of_nonpos h, Real.sin_neg] at hnonneg ⊢
      exact abs_of_nonpos (by linarith)
  have him := Complex.abs_im_le_norm (phase x - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero, phase, Complex.exp_ofReal_mul_I_im, hsn] at him
  change Real.sin |x| ≤ ‖phase x - 1‖ at him
  have hπ : Real.pi ≤ 4 := Real.pi_lt_four.le
  have hh : (1 / 2 : ℝ) ≤ 2 / Real.pi := (le_div_iff₀ hp).mpr (by linarith)
  have := (mul_le_mul_of_nonneg_right hh (abs_nonneg x)).trans (hsin.trans him)
  linarith

lemma norm_sum_linear {x : ℝ} (y : ℝ) (n : ℕ) (hx : 0 < |x|) (hx' : |x| ≤ 1) :
    ‖∑ j ∈ range n, phase (x * j + y)‖ ≤ 4 / |x| := by
  have hg : ‖∑ j ∈ range n, phase x ^ j‖ * ‖phase x - 1‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact (norm_sub_le _ _).trans (by norm_num [norm_pow])
  have h := mul_le_mul_of_nonneg_left (abs_le_norm_phase_sub_one hx')
    (norm_nonneg (∑ j ∈ range n, phase x ^ j))
  have hb : ‖∑ j ∈ range n, phase x ^ j‖ ≤ 4 / |x| :=
    (le_div_iff₀ hx).mpr (by nlinarith only [h, hg])
  simp_rw [phase_add, mul_comm x, phase_nat_mul]
  rw [← sum_mul, norm_mul, norm_phase, mul_one]
  exact hb

lemma norm_range_le (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (n : ℕ) :
    ‖∑ j ∈ range n, z j‖ ≤ n :=
  (norm_sum_le _ _).trans_eq (by simp [hz])

lemma shift_sum (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) (n r : ℕ) :
    ‖(∑ j ∈ range n, z j) - ∑ j ∈ range n, z (j + r)‖ ≤ 2 * r := by
  have h := sum_range_add z n r
  rw [Nat.add_comm n r, sum_range_add z r n] at h
  have he : (∑ j ∈ range n, z j) - ∑ j ∈ range n, z (j + r) =
      (∑ j ∈ range r, z j) - ∑ j ∈ range r, z (n + j) := by
    simp_rw [Nat.add_comm _ r]
    linear_combination -h
  rw [he]
  exact (norm_sub_le _ _).trans (by
    linarith [norm_range_le z hz r, norm_range_le (fun j => z (n + j)) (fun j => hz _) r])

lemma square_sum_bound (w : ℕ → ℂ) (n : ℕ) :
    ‖∑ j ∈ range n, w j‖ ^ 2 ≤ n * ∑ j ∈ range n, ‖w j‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa [mul_comm] using sum_mul_sq_le_sq_mul_sq (range n) (fun j => ‖w j‖) (fun _ => (1 : ℝ))

lemma spaced_average (z : ℕ → ℂ) (hz : ∀ j, ‖z j‖ = 1) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (q : ℕ) {E : ℝ} (hE : 0 ≤ E)
    (hc : ∀ r ∈ range m, ∀ s ∈ range m, r ≠ s →
      ‖∑ j ∈ range n, z (j + r * q) * star (z (j + s * q))‖ ≤ n * E) :
    ‖∑ j ∈ range n, z j‖ / n ≤ 2 * m * q / n + Real.sqrt (1 / m + E) := by
  classical
  let S : ℂ := ∑ j ∈ range n, z j
  let w : ℕ → ℂ := fun j => ∑ r ∈ range m, z (j + r * q)
  let W : ℂ := ∑ j ∈ range n, w j
  have hnm : 0 < (n : ℝ) * m := by positivity
  have hshift : ‖(m : ℂ) * S - W‖ ≤ 2 * m * m * q := by
    have he : (m : ℂ) * S - W =
        ∑ r ∈ range m, (S - ∑ j ∈ range n, z (j + r * q)) := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_range, nsmul_eq_mul]
      congr 1
      exact sum_comm
    rw [he]
    refine (norm_sum_le _ _).trans ?_
    have hb : ∀ r ∈ range m, ‖S - ∑ j ∈ range n, z (j + r * q)‖ ≤ 2 * m * q := by
      intro r hr
      refine (shift_sum z hz n (r * q)).trans ?_
      push_cast
      have h : (r : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hr).le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2))
        (Nat.cast_nonneg q : (0 : ℝ) ≤ q)
    exact (sum_le_sum hb).trans (by simp only [sum_const, card_range, nsmul_eq_mul]; ring_nf; rfl)
  have hsplit :
      (∑ j ∈ range n, ((‖w j‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r ∈ range m, ∑ s ∈ range m, ∑ j ∈ range n,
          z (j + r * q) * star (z (j + s * q)) := by
    simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, w]
    simp only [map_sum, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r hr
    exact sum_comm
  have hb : ∀ r ∈ range m, ∀ s ∈ range m,
      ‖∑ j ∈ range n, z (j + r * q) * star (z (j + s * q))‖ ≤
        (if r = s then (n : ℝ) else 0) + n * E := by
    intro r hr s hs
    by_cases he : r = s
    · subst s
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, mul_nonneg (Nat.cast_nonneg n) hE]
    · simpa [he] using hc r hr s hs he
  have hsum : (∑ j ∈ range n, ‖w j‖ ^ 2) ≤ m * (n + m * (n * E)) := by
    have he : (∑ j ∈ range n, ‖w j‖ ^ 2) =
        ‖∑ j ∈ range n, ((‖w j‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      positivity
    rw [he, hsplit]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ r ∈ range m, ∑ s ∈ range m,
          ((if r = s then (n : ℝ) else 0) + n * E) :=
        sum_le_sum fun r hr => (norm_sum_le _ _).trans (sum_le_sum (hb r hr))
      _ = _ := by
        simp only [sum_add_distrib, sum_ite_eq, sum_const, card_range, nsmul_eq_mul]
        rw [sum_congr rfl (fun r hr => if_pos hr), sum_const, card_range, nsmul_eq_mul]
        ring
  have hw : ‖W‖ ≤ ((n : ℝ) * m) * Real.sqrt (1 / m + E) := by
    have hs : 0 ≤ 1 / (m : ℝ) + E := by positivity
    refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
    calc
      ‖W‖ ^ 2 ≤ n * ∑ j ∈ range n, ‖w j‖ ^ 2 := square_sum_bound w n
      _ ≤ n * (m * (n + m * (n * E))) := by gcongr
      _ = ((n : ℝ) * m * Real.sqrt (1 / m + E)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hs]
        field_simp
  have ht : (m : ℝ) * ‖S‖ ≤ 2 * m * m * q + ((n : ℝ) * m) * Real.sqrt (1 / m + E) :=
    calc
      _ = ‖(m : ℂ) * S‖ := by simp
      _ = ‖((m : ℂ) * S - W) + W‖ := by rw [sub_add_cancel]
      _ ≤ ‖(m : ℂ) * S - W‖ + ‖W‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hshift hw
  change ‖S‖ / n ≤ _
  calc
    ‖S‖ / n = ((m : ℝ) * ‖S‖) / ((n : ℝ) * m) := by field_simp
    _ ≤ (2 * m * m * q + ((n : ℝ) * m) * Real.sqrt (1 / m + E)) / ((n : ℝ) * m) :=
      div_le_div_of_nonneg_right ht hnm.le
    _ = _ := by field_simp

lemma norm_average_quadratic {A : ℝ} (B C : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hA : A ≠ 0)
    (hsmall : 2 * m * Real.sqrt |A| ≤ 1) :
    ‖∑ j ∈ range n, phase (A * (j : ℝ) ^ 2 + B * j + C)‖ / n ≤
      2 * m / (n * Real.sqrt |A|) +
        Real.sqrt (1 / m + 4 / (n * Real.sqrt |A|)) := by
  let a := Real.sqrt |A|
  have ha : 0 < a := Real.sqrt_pos_of_pos (abs_pos.mpr hA)
  have ha2 : a ^ 2 = |A| := Real.sq_sqrt (abs_nonneg A)
  change 2 * (m : ℝ) * a ≤ 1 at hsmall
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hale : a ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 * m by linarith only [hm']) ha.le
    linarith only [this, hsmall]
  let q := ⌊1 / a⌋₊
  have hqu : (q : ℝ) * a ≤ 1 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hql : 1 / 2 ≤ (q : ℝ) * a := by
    have h := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (1 / a))
    linarith only [h, hale]
  let z : ℕ → ℂ := fun j => phase (A * (j : ℝ) ^ 2 + B * j + C)
  have h := spaced_average z (fun _ => norm_phase _) hn hm q
    (show 0 ≤ 4 / ((n : ℝ) * a) by positivity)
    (E := 4 / ((n : ℝ) * a)) (by
      intro r hr s hs hne
      have hrd : (r : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hr).le
      have hsd : (s : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hs).le
      have hdu : |(r : ℝ) - s| ≤ m := by
        have hr0 : (0 : ℝ) ≤ r := by positivity
        have hs0 : (0 : ℝ) ≤ s := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdl : 1 ≤ |(r : ℝ) - s| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have hh : (r : ℝ) + 1 ≤ s := by exact_mod_cast h
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hh : (s : ℝ) + 1 ≤ r := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]
          linarith
      let D : ℝ := 2 * A * ((r : ℝ) - s) * q
      have hD : |D| = 2 * (a * (↑q * a)) * |(r : ℝ) - s| := by
        simp only [D, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
          abs_of_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q), ← ha2]
        ring
      have hDlo : a ≤ |D| := by
        rw [hD]
        calc a = 2 * (a * (1 / 2)) * 1 := by ring
          _ ≤ _ := by gcongr
      have hDhi : |D| ≤ 1 := by
        rw [hD]
        refine le_trans ?_ hsmall
        calc
          _ ≤ 2 * (a * 1) * m := by gcongr
          _ = _ := by ring
      let K : ℝ := A * (((r : ℝ) * q) ^ 2 - ((s : ℝ) * q) ^ 2) + B * ((r : ℝ) - s) * q
      have he : ∀ j : ℕ, z (j + r * q) * star (z (j + s * q)) = phase (D * j + K) := by
        intro j
        simp only [z, ← phase_sub, Nat.cast_add, Nat.cast_mul]
        congr 1
        dsimp [D, K]
        ring
      simp only [he]
      calc
        _ ≤ 4 / |D| := norm_sum_linear K n (ha.trans_le hDlo) hDhi
        _ ≤ 4 / a := by gcongr
        _ = (n : ℝ) * (4 / ((n : ℝ) * a)) := by field_simp)
  change ‖∑ j ∈ range n, z j‖ / n ≤ _
  apply h.trans
  refine add_le_add_left ?_ _
  have hn' : (0 : ℝ) < n := by positivity
  apply (le_div_iff₀ (mul_pos hn' ha)).mpr
  have he : 2 * (m : ℝ) * q / n * (n * a) = 2 * m * ((q : ℝ) * a) := by field_simp
  rw [he]
  exact mul_le_of_le_one_right (by positivity) hqu


open Filter Topology in
lemma quadratic_cancellation {ι : Type*} {l : Filter ι}
    (A B C : ι → ℝ) (n : ι → ℕ)
    (hA : Tendsto A l (𝓝 0))
    (hg : Tendsto (fun i => (n i : ℝ) * Real.sqrt |A i|) l atTop) :
    Tendsto (fun i =>
      (∑ j ∈ range (n i), phase (A i * (j : ℝ) ^ 2 + B i * j + C i)) / (n i : ℂ))
      l (𝓝 0) := by
  have ha : Tendsto (fun i => Real.sqrt |A i|) l (𝓝 0) := by simpa using hA.abs.sqrt
  have hnz : ∀ᶠ i in l, A i ≠ 0 ∧ 0 < n i := by
    filter_upwards [(tendsto_atTop.1 hg) 1] with i hi
    constructor
    · intro h
      norm_num [h] at hi
    · by_contra! h
      norm_num [Nat.eq_zero_of_le_zero h] at hi
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε ^ 2)
  have hm0 : 0 < m := by
    have h : (0 : ℝ) < m := (by positivity : (0 : ℝ) < 1 / ε ^ 2).trans hm
    exact_mod_cast h
  have hs : Real.sqrt (1 / (m : ℝ)) < ε := by
    apply (Real.sqrt_lt' hε).2
    have h : 0 < ε ^ 2 := by positivity
    have h' := (div_lt_iff₀ h).mp hm
    exact (div_lt_iff₀ (by positivity)).mpr (by simpa [mul_comm] using h')
  have hsmall : ∀ᶠ i in l, 2 * (m : ℝ) * Real.sqrt |A i| ≤ 1 := by
    have h : Tendsto (fun i => 2 * (m : ℝ) * Real.sqrt |A i|) l (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * (m : ℝ))).mul ha
    exact (h.eventually_lt_const zero_lt_one).mono fun i hi => hi.le
  have ht : Tendsto (fun i =>
      2 * (m : ℝ) / ((n i : ℝ) * Real.sqrt |A i|) +
        Real.sqrt (1 / (m : ℝ) + 4 / ((n i : ℝ) * Real.sqrt |A i|))) l
      (𝓝 (Real.sqrt (1 / (m : ℝ)))) := by
    simpa using (hg.const_div_atTop (2 * (m : ℝ))).add
      ((tendsto_const_nhds (x := 1 / (m : ℝ))).add (hg.const_div_atTop 4)).sqrt
  filter_upwards [hnz, hsmall, ht.eventually_lt_const hs] with i hi his hit
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast]
  exact (norm_average_quadratic (B i) (C i) hi.2 hm0 hi.1 his).trans_lt hit

end OMA.TripleCarry

namespace OMA.TripleCarry

open Filter Topology Finset MeasureTheory
open scoped ENNReal BigOperators
open UnitAddTorus

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

noncomputable def torusHaar (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume, inferInstance⟩

lemma haar_fourier {d : Type*} [Fintype d] (k : d → ℤ) :
    (∫ x, mFourier k x ∂(torusHaar d : Measure (UnitAddTorus d))) =
      (if k = 0 then 1 else 0) := by
  classical
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := d))) 0 k
  simpa only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply,
    map_one, mul_one, eq_comm, torusHaar, ProbabilityMeasure.coe_mk] using h

lemma integral_sub_bound {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] (μ : ProbabilityMeasure Ω) (f g : C(Ω, ℂ))
    (hf : Integrable f (μ : Measure Ω)) (hg : Integrable g (μ : Measure Ω)) :
    dist (∫ x, f x ∂(μ : Measure Ω)) (∫ x, g x ∂(μ : Measure Ω)) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub hf hg, dist_eq_norm]
  have h : ∀ᵐ x ∂(μ : Measure Ω), ‖f x - g x‖ ≤ ‖f - g‖ :=
    Filter.Eventually.of_forall fun x => (f - g).norm_coe_le_norm x
  simpa using norm_integral_le_of_norm_le_const h

lemma weyl {d ι : Type*} [Fintype d] {l : Filter ι}
    (μ : ι → ProbabilityMeasure (UnitAddTorus d))
    (h : ∀ k : d → ℤ, k ≠ 0 →
      Tendsto (fun i => ∫ x, mFourier k x ∂(μ i : Measure (UnitAddTorus d))) l (𝓝 0)) :
    Tendsto μ l (𝓝 (torusHaar d)) := by
  classical
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  have hint : ∀ (f : C(UnitAddTorus d, ℂ)) (ν : ProbabilityMeasure (UnitAddTorus d)),
      Integrable f (ν : Measure (UnitAddTorus d)) := by
    intro f ν
    exact f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : ∀ (f : C(UnitAddTorus d, ℂ)),
      f ∈ Submodule.span ℂ (Set.range (mFourier (d := d))) →
      Tendsto (fun i => ∫ x, f x ∂(μ i : Measure (UnitAddTorus d))) l
        (𝓝 (∫ x, f x ∂(torusHaar d : Measure (UnitAddTorus d)))) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨k, rfl⟩ := hf
      by_cases hk : k = 0
      · simp [hk, mFourier_zero, integral_const, tendsto_const_nhds]
      · simpa only [haar_fourier, if_neg hk] using h k hk
    | zero => simp [tendsto_const_nhds]
    | add f g hf hg ihf ihg =>
      simpa only [ContinuousMap.add_apply, integral_add, hint] using ihf.add ihg
    | smul c f hf ih =>
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul] using
        (tendsto_const_nhds (x := c)).mul ih
  intro f
  let f' : C(UnitAddTorus d, ℂ) := f.toContinuousMap
  have hf : f' ∈ (Submodule.span ℂ (Set.range (mFourier (d := d)))).topologicalClosure := by
    simp [span_mFourier_closure_eq_top]
  change f' ∈ closure (Submodule.span ℂ (Set.range (mFourier (d := d))) :
    Set C(UnitAddTorus d, ℂ)) at hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by positivity)
  have hh := Metric.tendsto_nhds.mp (hc g hg) (ε / 3) (by positivity)
  filter_upwards [hh] with i hi
  have h₁ := integral_sub_bound (μ i) f' g (hint _ _) (hint _ _)
  have h₂ := integral_sub_bound (torusHaar d) g f' (hint _ _) (hint _ _)
  rw [dist_comm g f'] at h₂
  let A₁ := ∫ x, f' x ∂(μ i : Measure (UnitAddTorus d))
  let A₂ := ∫ x, g x ∂(μ i : Measure (UnitAddTorus d))
  let A₃ := ∫ x, g x ∂(torusHaar d : Measure (UnitAddTorus d))
  let A₄ := ∫ x, f' x ∂(torusHaar d : Measure (UnitAddTorus d))
  have htri : dist A₁ A₄ ≤ dist A₁ A₂ + (dist A₂ A₃ + dist A₃ A₄) :=
    (dist_triangle A₁ A₂ A₄).trans (add_le_add_right (dist_triangle A₂ A₃ A₄) _)
  dsimp [A₁, A₂, A₃, A₄] at htri
  change dist (∫ x, f' x ∂(μ i : Measure (UnitAddTorus d)))
    (∫ x, f' x ∂(torusHaar d : Measure (UnitAddTorus d))) < ε
  linarith only [htri, h₁, h₂, hi, hd]

noncomputable def averageMeasure {Ω : Type*} [MeasurableSpace Ω] (N : ℕ) (hN : 0 < N)
    (x : ℕ → Ω) : ProbabilityMeasure Ω :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ i ∈ range N, Measure.dirac (x i), by
    constructor
    simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel, hN.ne']⟩

lemma averageMeasure_integral {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (N : ℕ) (hN : 0 < N) (x : ℕ → Ω) (f : Ω → ℂ) :
    (∫ t, f t ∂(averageMeasure N hN x : Measure Ω)) =
      (∑ i ∈ range N, f (x i)) / (N : ℂ) := by
  simp only [averageMeasure, ProbabilityMeasure.coe_mk, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp)), Complex.real_smul]
  simp [integral_dirac, div_eq_inv_mul, Complex.ofReal_inv]

lemma averageMeasure_apply {Ω : Type*} [MeasurableSpace Ω]
    (N : ℕ) (hN : 0 < N) (x : ℕ → Ω) {S : Set Ω} [DecidablePred fun i => x i ∈ S]
    (hS : MeasurableSet S) :
    (averageMeasure N hN x : Measure Ω) S =
      (((range N).filter (fun i => x i ∈ S)).card : ℝ≥0∞) / N := by
  classical
  rw [averageMeasure, ProbabilityMeasure.coe_mk, Measure.smul_apply, Measure.finsetSum_apply _ _ _]
  rw [div_eq_mul_inv, mul_comm _ ((N : ℝ≥0∞)⁻¹)]
  change (N : ℝ≥0∞)⁻¹ * _ = _
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i hi
  rw [Measure.dirac_apply' _ hS, Set.indicator_apply]
  split_ifs <;> norm_num

end OMA.TripleCarry

namespace OMA.TripleCarry

open Filter Topology Finset MeasureTheory Complex
open UnitAddTorus

lemma phase_sum {d : Type*} (s : Finset d) (f : d → ℝ) :
    phase (∑ i ∈ s, f i) = ∏ i ∈ s, phase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phase]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, phase_add, ih]

lemma fourier_phase {d : Type*} [Fintype d] (k : d → ℤ) (x : d → ℝ) :
    mFourier k (fun i => (x i : UnitAddCircle)) =
      phase (∑ i, 2 * Real.pi * k i * x i) := by
  rw [phase_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [fourier_coe_apply]
  unfold phase
  push_cast
  ring_nf

end OMA.TripleCarry

namespace OMA.TripleCarry
open Filter Topology Finset MeasureTheory Set
open scoped ENNReal
open UnitAddTorus

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def halfArc : Set UnitAddCircle :=
  (fun x : ℝ => (x : UnitAddCircle)) '' Set.Icc 0 (1 / 2)

lemma closed_halfArc : IsClosed halfArc :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed

lemma volume_halfArc : (volume : Measure UnitAddCircle) halfArc = 1 / 2 := by
  let a : ℝ := -(1 / 4)
  let q : ℝ → UnitAddCircle := fun x => x
  have mh := (AddCircle.measurePreserving_mk (1 : ℝ) a).map_eq
  have hv := AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))
  simp only [ENNReal.ofReal_one, one_smul] at hv
  rw [hv] at mh
  change Measure.map q (volume.restrict (Ioc a (a + 1))) = _ at mh
  change AddCircle.haarAddCircle halfArc = _
  have hq : Measurable q := (AddCircle.continuous_mk' 1).measurable
  rw [← mh, Measure.map_apply hq closed_halfArc.measurableSet,
    Measure.restrict_apply (hq closed_halfArc.measurableSet)]
  have he : (q ⁻¹' halfArc) ∩ Set.Ioc a (a + 1) = Set.Icc 0 (1 / 2) := by
    have hs : Icc 0 (1 / 2 : ℝ) ⊆ Ioc a (a + 1) := by
      intro x hx
      change 0 ≤ x ∧ x ≤ 1 / 2 at hx
      exact ⟨by dsimp [a]; linarith [hx.1], by dsimp [a]; linarith [hx.2]⟩
    ext x
    constructor
    · rintro ⟨⟨y, hy, hxy⟩, hx⟩
      have he := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hs hy) hx).mp hxy
      rwa [← he]
    · intro hx
      exact ⟨⟨x, hx, rfl⟩, hs hx⟩
  rw [he, Real.volume_Icc]
  norm_num
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

def halfBox (d : Type*) : Set (UnitAddTorus d) := {x | ∀ i, x i ∈ halfArc}

lemma closed_halfBox (d : Type*) : IsClosed (halfBox d) := by
  have he : halfBox d = ⋂ i : d, (fun x : UnitAddTorus d => x i) ⁻¹' halfArc := by
    ext x
    simp [halfBox]
  rw [he]
  exact isClosed_iInter fun i => closed_halfArc.preimage (continuous_apply i)

lemma volume_halfBox {d : Type*} [Fintype d] :
    (torusHaar d : Measure (UnitAddTorus d)) (halfBox d) = (1 / 2 : ℝ≥0∞) ^ Fintype.card d := by
  have he : halfBox d = Set.pi univ (fun _ => halfArc) := by
    ext x; simp [halfBox]
  rw [he]
  change (Measure.pi (fun _ : d => volume)) (Set.pi univ (fun _ => halfArc)) = _
  rw [Measure.pi_pi]
  simp [volume_halfArc]

lemma frac_mem_halfArc {n q : ℕ} (hq : 0 < q) (h : 2 * (n % q) < q) :
    (((n : ℝ) / q : ℝ) : UnitAddCircle) ∈ halfArc := by
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨((n % q : ℕ) : ℝ) / q, ⟨by positivity, ?_⟩, ?_⟩
  · apply (div_le_iff₀ hp).mpr
    have h' : 2 * ((n % q : ℕ) : ℝ) < q := by exact_mod_cast h
    linarith
  · have he : (n : ℝ) / q = ((n / q : ℕ) : ℝ) + ((n % q : ℕ) : ℝ) / q := by
      field_simp
      exact_mod_cast (Nat.div_add_mod n q).symm
    have h0 : (((n / q : ℕ) : ℝ) : UnitAddCircle) = 0 := by
      rw [← mul_one (((n / q : ℕ) : ℝ)), ← nsmul_eq_mul, AddCircle.coe_nsmul,
        AddCircle.coe_period, nsmul_zero]
    rw [he, AddCircle.coe_add, h0, zero_add]

lemma halfBox_upper_density {d ι : Type*} [Fintype d] {l : Filter ι}
    (N : ι → ℕ) (hN : ∀ i, 0 < N i) (x : ι → ℕ → UnitAddTorus d)
    (h : Tendsto (fun i => averageMeasure (N i) (hN i) (x i)) l (𝓝 (torusHaar d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ((by classical exact
      ((range (N i)).filter (fun j => x i j ∈ halfBox d)).card : ℕ) : ℝ) / N i <
      (1 / 2 : ℝ) ^ Fintype.card d + ε := by
  classical
  let μ := fun i => averageMeasure (N i) (hN i) (x i)
  have hv := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h
    (closed_halfBox d)
  rw [volume_halfBox] at hv
  have hbdd : l.IsBoundedUnder (· ≤ ·) (fun i => (μ i : Measure (UnitAddTorus d)) (halfBox d)) := by
    refine ⟨1, eventually_map.mpr (Filter.Eventually.of_forall fun i => ?_)⟩
    exact prob_le_one (μ := (μ i : Measure (UnitAddTorus d)))
  have hpow : (1 / 2 : ℝ≥0∞) ^ Fintype.card d ≠ ∞ := by finiteness
  have hlt : (1 / 2 : ℝ≥0∞) ^ Fintype.card d <
      (1 / 2 : ℝ≥0∞) ^ Fintype.card d + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hpow (by simpa using hε)
  filter_upwards [eventually_lt_of_limsup_lt (hv.trans_lt hlt) hbdd] with i hi
  have hcast := (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mpr hi
  rw [averageMeasure_apply _ _ _ (closed_halfBox d).measurableSet, ENNReal.toReal_div,
    ENNReal.toReal_add hpow ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le,
    ENNReal.toReal_pow, ENNReal.toReal_div] at hcast
  simpa using hcast

end OMA.TripleCarry

end

section

/-
Credit to @ehsanmok, MrSeizy, Rexyysilent, Marcus Buffett, senamakel and LordMike
for the generic estimates used from the checked Erdős 727 width-two proof,
https://github.com/lefttosolve2/open-math-agents/pull/62284 .
The width-three polynomial is Johan Land's. The registered progression is due to
@shunendo181-boop. The six-branch arguments below are adapted by @kaleidoKurt.
-/
namespace OMA.TripleCarry
open Finset Nat

def family (t : ℕ) : ℕ := 210 * t ^ 2 + 391 * t + 179

def carries (n p : ℕ) : Finset ℕ :=
  (Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))

lemma mem_carries {n p i : ℕ} (hp : p.Prime)
    (hi : 1 ≤ i) (hh : p ^ i ≤ 2 * (n % p ^ i)) : i ∈ carries n p := by
  have hpow : p ^ i ≤ 2 * n := hh.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _))
  have hil := Nat.le_log_of_pow_le hp.one_lt hpow
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hi, by omega⟩, hh⟩

/-- Carry interval criterion adapted from LordMike’s checked k = 1 proof. -/
lemma middle_carry (n P q : ℕ) (h₁ : 2 * (P * q) + P ≤ 2 * n)
    (h₂ : n < P * (q + 1)) : P ≤ 2 * (n % P) := by
  have hq : n / P = q := Nat.div_eq_of_lt_le
    (by have hm : q * P = P * q := Nat.mul_comm _ _; omega)
    (by simpa [Nat.mul_comm] using h₂)
  have h := Nat.div_add_mod n P
  rw [hq] at h
  omega


def shiftProduct (n : ℕ) : ℕ := (n + 1) * (n + 2) * (n + 3)

def offset : Fin 6 → ℕ := ![392, 390, 420, 362, 432, 350]

def branch (b : Fin 6) (t : ℕ) : ℕ := 420 * t + offset b

lemma offset_range (b : Fin 6) : 350 ≤ offset b ∧ offset b ≤ 432 := by
  fin_cases b <;> decide

lemma offset_ne (b : Fin 6) : offset b ≠ 391 := by
  fin_cases b <;> decide

lemma offset_injective : Function.Injective offset := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

lemma branch_pos (b : Fin 6) (t : ℕ) : 0 < branch b t := by
  have h := (offset_range b).1
  unfold branch
  omega


lemma product_branches (t : ℕ) :
    (∏ b : Fin 6, branch b t) = 840^3 * shiftProduct (family t) := by
  simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  change (420*t+392) * ((420*t+390) * ((420*t+420) * ((420*t+362) *
    ((420*t+432) * (420*t+350))))) = _
  unfold shiftProduct family
  ring

lemma prime_not_dvd_420 {p : ℕ} (hlarge : 840 < p) : ¬ p ∣ 420 :=
  fun h => (by omega : ¬p ≤ 420) (Nat.le_of_dvd (by decide) h)

lemma prime_not_dvd_scale {p : ℕ} (hp : p.Prime) (hlarge : 840 < p) : ¬ p ∣ 840^3 := by
  intro h
  have hd := hp.dvd_of_dvd_pow h
  exact hlarge.not_ge (Nat.le_of_dvd (by decide) hd)
lemma unique_branch {p t : ℕ} (h7 : 840 < p) {b c : Fin 6}
    (hb : p ∣ branch b t) (hc : p ∣ branch c t) : b = c := by
  rcases le_total (offset b) (offset c) with h | h
  · apply offset_injective
    have he : branch c t - branch b t = offset c - offset b := by
      unfold branch
      omega
    have hd : p ∣ offset c - offset b := he ▸ Nat.dvd_sub hc hb
    have hdiff := Nat.eq_zero_of_dvd_of_lt hd (by
      have h₁ := (offset_range b).1
      have h₂ := (offset_range c).2
      omega)
    omega
  · apply offset_injective
    have he : branch b t - branch c t = offset b - offset c := by
      unfold branch
      omega
    have hd : p ∣ offset b - offset c := he ▸ Nat.dvd_sub hb hc
    have hdiff := Nat.eq_zero_of_dvd_of_lt hd (by
      have h₁ := (offset_range c).1
      have h₂ := (offset_range b).2
      omega)
    omega

lemma exists_branch {p t : ℕ} (hp : p.Prime) (hd : p ∣ shiftProduct (family t)) :
    ∃ b : Fin 6, p ∣ branch b t := by
  have h : p ∣ ∏ b : Fin 6, branch b t := by
    rw [product_branches]
    exact hd.trans (Nat.dvd_mul_left _ _)
  rcases (hp.prime.dvd_finsetProd_iff _).mp h with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

lemma val_eq_branch {p t : ℕ} (hp : p.Prime) (h7 : 840 < p) {b : Fin 6}
    (hb : p ∣ branch b t) :
    (shiftProduct (family t)).factorization p = (branch b t).factorization p := by
  have h := congrArg (fun x : ℕ => x.factorization p) (product_branches t)
  have h0 : shiftProduct (family t) ≠ 0 := by unfold shiftProduct; positivity
  rw [Nat.factorization_mul (by decide : 840^3 ≠ 0) h0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (prime_not_dvd_scale hp h7), zero_add] at h
  rw [← h, Nat.factorization_prod (fun c _ => (branch_pos c t).ne'), Finsupp.finsetSum_apply]
  rw [sum_eq_single b]
  · intro c hc hcb
    exact Nat.factorization_eq_zero_of_not_dvd fun hd => hcb (unique_branch h7 hd hb)
  · simp

lemma val_one_of_no_sq {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h : p ∣ n) (h2 : ¬p ^ 2 ∣ n) : n.factorization p = 1 := by
  have h₁ : 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn).mp (by simpa using h)
  have h₂ : ¬2 ≤ n.factorization p := fun hc =>
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr hc)
  omega

lemma first_carry {p n : ℕ} (hp : p.Prime) (h7 : 840 < p)
    (hd : p ∣ shiftProduct n) : 1 ∈ carries n p := by
  have aux (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 3) (h : p ∣ n + i) : p ≤ 2 * (n % p) := by
    obtain ⟨k, hk⟩ := h
    have hk1 : 1 ≤ k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero (by omega : k ≤ 0)] at hk
      omega
    have hk' : p * k = p * (k - 1) + p := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.mul_succ]
    have hk'' : k - 1 + 1 = k := by omega
    apply middle_carry (q := k - 1)
    · omega
    · rw [hk'']
      omega
  refine mem_carries hp (by decide) ?_
  rw [pow_one]
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact aux 1 (by decide) h
    · exact aux 2 (by decide) h
  · exact aux 3 (by decide) h

lemma two_of_carry {p n i : ℕ} (h1 : 1 ∈ carries n p) (hi : 2 ≤ i)
    (h : i ∈ carries n p) : 2 ≤ (carries n p).card := by
  have hsub : ({1, i} : Finset ℕ) ⊆ carries n p := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact h1
    · exact h
  have hne : 1 ≠ i := by omega
  simpa [hne] using card_le_card hsub

lemma family_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) :
    family a ≡ family b [MOD q] := by
  unfold family
  exact (((h.pow 2).mul_left 210).add (h.mul_left 391)).add_right 179

lemma shiftProduct_modEq {q a b : ℕ} (h : a ≡ b [MOD q]) :
    shiftProduct a ≡ shiftProduct b [MOD q] := by
  unfold shiftProduct
  exact ((h.add_right 1).mul (h.add_right 2)).mul (h.add_right 3)

def parameter (P u : ℕ) : ℕ := 93 + P.factorial * u

lemma parameter_modEq {P u q : ℕ} (hq : q ∣ P.factorial) :
    parameter P u ≡ 93 [MOD q] := by
  rw [parameter, Nat.add_modEq_left_iff]
  exact hq.trans (Nat.dvd_mul_right _ _)

lemma branch_congr {P u v p k : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p)
    (b : Fin 6) (hu : p ^ k ∣ branch b (parameter P u)) (hv : p ^ k ∣ branch b (parameter P v)) :
    u ≡ v [MOD p ^ k] := by
  have h6 : ¬p ∣ 420 * P.factorial := by
    rw [hp.dvd_mul, hp.dvd_factorial]
    exact not_or.mpr ⟨prime_not_dvd_420 h7, hP.not_ge⟩
  have hc := hp.coprime_pow_of_not_dvd (m := k) h6
  have he (w : ℕ) : branch b (parameter P w) = 420 * P.factorial * w + (39060 + offset b) := by
    unfold branch parameter
    ring
  have h := (Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
  rw [he, he] at h
  exact Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_right_cancel' _ h)

lemma card_mod_filter_le (N q r : ℕ) :
    ((range N).filter (fun u => u % q = r)).card ≤ N / q + 1 := by
  classical
  rw [← card_range (N / q + 1)]
  apply card_le_card_of_injOn (fun u => u / q)
  · intro u hu
    have hl := mem_range.mp (mem_filter.mp hu).1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl.le))
  · intro u hu v hv he
    have hr₁ := (mem_filter.mp hu).2
    have hr₂ := (mem_filter.mp hv).2
    have h₁ := Nat.div_add_mod u q
    have h₂ := Nat.div_add_mod v q
    change u / q = v / q at he
    rw [he, hr₁] at h₁
    rw [hr₂] at h₂
    exact h₁.symm.trans h₂

lemma branch_counts {P N p k : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p) (b : Fin 6) :
    ((range N).filter (fun u => p ^ k ∣ branch b (parameter P u))).card ≤ N / (p ^ k) + 1 := by
  classical
  let s := (range N).filter (fun u => p ^ k ∣ branch b (parameter P u))
  change s.card ≤ _
  by_cases hs : s.Nonempty
  · obtain ⟨v, hv⟩ := hs
    refine (card_le_card (t := (range N).filter (fun u => u % (p ^ k) = v % (p ^ k))) ?_).trans
      (card_mod_filter_le _ _ _)
    intro u hu
    obtain ⟨hN, hd⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨hN, branch_congr hp h7 hP b hd (mem_filter.mp hv).2⟩
  · simp [not_nonempty_iff_eq_empty.mp hs]


lemma derivative_unit {p t s : ℕ} (hlarge : 840 < p) {b : Fin 6}
    (ht : p ∣ branch b t) (hs : p ∣ branch b s) : ¬ p ∣ 210 * (t + s) + 391 := by
  intro hd
  have ha := Nat.dvd_add ht hs
  have hb := Nat.dvd_mul_left_of_dvd hd 2
  have hsum : branch b t + branch b s = 420 * (t+s) + 2 * offset b := by unfold branch; ring
  rw [hsum] at ha
  have he : 2 * (210 * (t+s) + 391) = 420 * (t+s) + 782 := by ring
  rw [he] at hb
  have hr := offset_range b
  have hn := offset_ne b
  rcases le_total (2*offset b) 782 with h | h
  · have ht := Nat.dvd_sub hb ha
    have he : 420*(t+s)+782 - (420*(t+s)+2*offset b) = 782-2*offset b := by omega
    rw [he] at ht
    have := Nat.eq_zero_of_dvd_of_lt ht (by omega)
    omega
  · have ht := Nat.dvd_sub ha hb
    have he : 420*(t+s)+2*offset b - (420*(t+s)+782) = 2*offset b-782 := by omega
    rw [he] at ht
    have := Nat.eq_zero_of_dvd_of_lt ht (by omega)
    omega

lemma family_congr_on_branch {P p k u v : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p)
    {b : Fin 6}
    (hu : p ∣ branch b (parameter P u)) (hv : p ∣ branch b (parameter P v))
    (hF : family (parameter P u) ≡ family (parameter P v) [MOD p ^ k]) :
    u ≡ v [MOD p ^ k] := by
  let c := P.factorial * (210 * (parameter P u + parameter P v) + 391)
  have hpc : ¬p ∣ c := by
    unfold c
    rw [hp.dvd_mul, hp.dvd_factorial]
    exact not_or.mpr ⟨hP.not_ge, derivative_unit h7 hu hv⟩
  have he : family (parameter P u) + c * v = family (parameter P v) + c * u := by
    unfold c family parameter
    ring
  have h := hF.add_right (c * v)
  rw [he] at h
  exact Nat.ModEq.cancel_left_of_coprime (hp.coprime_pow_of_not_dvd hpc).symm
    (Nat.ModEq.add_left_cancel' _ h)

noncomputable def cleanResidues (p r k : ℕ) : Finset ℕ := by
  classical
  exact (range (p ^ k)).filter (fun n => n % p = r ∧
    ∀ j ∈ Icc 2 k, 2 * (n % p ^ j) < p ^ j)

lemma mem_cleanResidues {p r k n : ℕ} :
    n ∈ cleanResidues p r k ↔ n < p ^ k ∧ n % p = r ∧
      ∀ j ∈ Icc 2 k, 2 * (n % p ^ j) < p ^ j := by
  classical
  simp [cleanResidues]

lemma card_cleanResidues (p r k : ℕ) (hp : 0 < p) :
    (cleanResidues p r (k + 1)).card ≤ ((p + 1) / 2) ^ k := by
  induction k with
  | zero =>
    simp only [zero_add, pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha', ha'', _⟩ := mem_cleanResidues.mp ha
    obtain ⟨hb', hb'', _⟩ := mem_cleanResidues.mp hb
    have hal : a < p := by simpa using ha'
    have hbl : b < p := by simpa using hb'
    rw [Nat.mod_eq_of_lt hal] at ha''
    rw [Nat.mod_eq_of_lt hbl] at hb''
    exact ha''.trans hb''.symm
  | succ k ih =>
    let q := p ^ (k + 1)
    let D := (p + 1) / 2
    rw [pow_succ]
    have h := card_le_card_of_injOn
      (s := cleanResidues p r (k + 2)) (t := (cleanResidues p r (k + 1)) ×ˢ range D)
      (fun n => (n % q, n / q)) (by
        intro n hn
        obtain ⟨hlt, hnr', hbits⟩ := mem_cleanResidues.mp hn
        have htop := hbits (k + 2) (mem_Icc.mpr ⟨by omega, by rfl⟩)
        rw [Nat.mod_eq_of_lt hlt, pow_succ] at htop
        obtain ⟨h₁, h₂⟩ := Nat.div_add_mod n q, Nat.mod_lt n (pow_pos hp _)
        have hdig : 2 * (n / q) < p := by
          by_contra! hh
          have hm := Nat.mul_le_mul_left q hh
          have he : q * (2 * (n / q)) = 2 * (q * (n / q)) := by ring
          rw [he] at hm
          change 2 * n < q * p at htop
          omega
        refine mem_product.mpr ⟨mem_cleanResidues.mpr ⟨h₂, ?_, ?_⟩,
          mem_range.mpr (by dsimp [D]; omega)⟩
        · rw [Nat.mod_mod_of_dvd _ (by simp [q])]
          exact hnr'
        · intro j hj
          have hj' := mem_Icc.mp hj
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj'.2)]
          exact hbits j (mem_Icc.mpr ⟨hj'.1, by omega⟩))
      (by
        intro x _ y _ he
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        simp at h₁ h₂
        have hx := Nat.div_add_mod x q
        have hy := Nat.div_add_mod y q
        rw [h₁, h₂] at hx
        exact hx.symm.trans hy)
    rw [card_product, card_range] at h
    exact h.trans (Nat.mul_le_mul_right _ ih)

def onlyFirst (n p : ℕ) : Prop := ∀ i ∈ carries n p, i ≤ 1

instance (n p : ℕ) : Decidable (onlyFirst n p) := by
  unfold onlyFirst
  infer_instance

def branchBad (P N p : ℕ) (b : Fin 6) : Finset ℕ :=
  (range N).filter (fun u => p ∣ branch b (parameter P u) ∧ onlyFirst (family (parameter P u)) p)

lemma small_branch_counts {P N p k : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p) (b : Fin 6) :
    (branchBad P N p b).card ≤ ((p + 1) / 2) ^ k * (N / p ^ (k + 1) + 1) := by
  classical
  let q := p ^ (k + 1)
  by_cases hs : (branchBad P N p b).Nonempty
  · obtain ⟨v, hv⟩ := hs
    let r := family (parameter P v) % p
    have h := card_le_card_of_injOn
      (s := branchBad P N p b) (t := (cleanResidues p r (k + 1)) ×ˢ range (N / q + 1))
      (fun u => (family (parameter P u) % q, u / q)) (by
        intro u hu
        obtain ⟨hN, hd, hc⟩ := mem_filter.mp hu
        have hF : family (parameter P u) ≡ family (parameter P v) [MOD p] := by
          apply family_modEq
          have hcong := branch_congr (k := 1) hp h7 hP b (by simpa using hd)
            (by simpa using (mem_filter.mp hv).2.1)
          rw [pow_one] at hcong
          exact (hcong.mul_left _).add_left _
        refine mem_product.mpr ⟨mem_cleanResidues.mpr ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_, ?_⟩,
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hN).le))⟩
        · rw [Nat.mod_mod_of_dvd _ (by simp [q])]
          exact hF
        · intro j hj
          have hj' := mem_Icc.mp hj
          rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj'.2)]
          by_contra! hh
          exact (by omega : ¬j ≤ 1) (hc j (mem_carries hp (by omega) hh)))
      (by
        intro u hu v hv he
        have hmod : family (parameter P u) ≡ family (parameter P v) [MOD q] := congrArg Prod.fst he
        have hquot : u / q = v / q := congrArg Prod.snd he
        have hr := family_congr_on_branch hp h7 hP (mem_filter.mp hu).2.1
          (mem_filter.mp hv).2.1 hmod
        have hu' := Nat.div_add_mod u q
        have hv' := Nat.div_add_mod v q
        change u % q = v % q at hr
        rw [hr, hquot] at hu'
        exact hu'.symm.trans hv')
    rw [card_product, card_range] at h
    exact h.trans (Nat.mul_le_mul_right _ (card_cleanResidues p r k hp.pos))
  · simp [not_nonempty_iff_eq_empty.mp hs]

end OMA.TripleCarry

end

section

/-
The quadratic coefficient estimates below adapt the width-two proof credited
in TripleFourier. Adding the first coordinate retains the second carry digit.
-/
namespace OMA.TripleCarry
open Filter Topology Finset MeasureTheory Complex UnitAddTorus

lemma twisted_successive_cancellation {ι : Type*} {l : Filter ι} {d : ℕ}
    (p : ι → ℝ) (N : ι → ℕ) (a : ℝ) (ha : 0 < a) (B C D E : ι → ℝ)
    (hp : Tendsto p l atTop)
    (hN : Tendsto (fun i => (N i : ℝ) ^ 2 / p i ^ d) l atTop)
    (k : Fin d → ℤ) (hk : k ≠ 0) :
    Tendsto (fun i => (∑ j ∈ range (N i),
      phase (D i*j+E i) * mFourier k (fun r => (((a * (j : ℝ)^2 + B i*j + C i) /
        p i^(r.val+1) : ℝ) : UnitAddCircle))) / (N i : ℂ)) l (𝓝 0) := by
  classical
  let b : Fin d → ℝ := fun r => 2 * Real.pi * k r
  let A : ι → ℝ := fun i => ∑ r, a * b r / p i ^ (r.val + 1)
  let L : ι → ℝ := fun i => ∑ r, B i * b r / p i ^ (r.val + 1)
  let Q : ι → ℝ := fun i => ∑ r, C i * b r / p i ^ (r.val + 1)
  have hA : Tendsto A l (𝓝 0) := by
    have ht (r : Fin d) : Tendsto (fun i => a * b r / p i ^ (r.val + 1)) l (𝓝 0) :=
      ((tendsto_pow_atTop (by omega : (r.val + 1) ≠ 0)).comp hp).const_div_atTop _
    simpa [A] using tendsto_finsetSum Finset.univ (fun r _ => ht r)
  obtain ⟨r, hr⟩ := Function.ne_iff.mp hk
  let s := Finset.univ.filter (fun r => k r ≠ 0)
  have hn : s.Nonempty := ⟨r, mem_filter.mpr ⟨mem_univ _, hr⟩⟩
  let r₀ := s.min' hn
  have hr₀ : k r₀ ≠ 0 := (mem_filter.mp (min'_mem s hn)).2
  have hzero (j : Fin d) (hj : j < r₀) : b j = 0 := by
    suffices h : k j = 0 by simp [b, h]
    by_contra! h
    exact (not_lt_of_ge (min'_le s j (mem_filter.mpr ⟨mem_univ _, h⟩))) hj
  have hp1 : ∀ᶠ i in l, 1 ≤ p i := (tendsto_atTop.1 hp) 1
  have hscale : Tendsto (fun i => A i * p i ^ (r₀.val + 1)) l (𝓝 (a * b r₀)) := by
    have hs (j : Fin d) : Tendsto
        (fun i => (a * b j / p i ^ (j.val + 1)) * p i ^ (r₀.val + 1)) l
        (𝓝 (if j = r₀ then a * b r₀ else 0)) := by
      rcases lt_trichotomy j r₀ with hj | rfl | hj
      · simpa [hzero j hj, hj.ne] using tendsto_const_nhds (x := (0 : ℝ))
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hp1] with i hi
        simp only [if_true]
        field_simp
      · simp only [if_neg hj.ne']
        have hne : j.val - r₀.val ≠ 0 := by exact Nat.sub_ne_zero_of_lt hj
        refine (((tendsto_pow_atTop hne).comp hp).const_div_atTop (a * b j)).congr' ?_
        filter_upwards [hp1] with i hi
        have he : j.val + 1 = r₀.val + 1 + (j.val - r₀.val) := by
          have : r₀.val < j.val := hj
          omega
        simp only [he, pow_add, Function.comp_apply]
        field_simp
    simpa [A, sum_mul, sum_ite_eq'] using tendsto_finsetSum Finset.univ (fun j _ => hs j)
  let e : ℝ := |a * b r₀| / 2
  have he : 0 < e := by
    have hb : b r₀ ≠ 0 := by
      dsimp [b]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr₀)
    exact div_pos (abs_pos.mpr (mul_ne_zero ha.ne' hb)) (by norm_num)
  have hl : ∀ᶠ i in l, e ≤ |A i| * p i ^ (r₀.val + 1) := by
    have hf : e < |a * b r₀| := by dsimp [e] at *; linarith
    filter_upwards [hp1, hscale.abs.eventually_const_lt hf] with i hi hh
    simpa only [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hi) _)] using hh.le
  have hsq : Tendsto (fun i => ((N i : ℝ) * Real.sqrt |A i|) ^ 2) l atTop := by
    refine tendsto_atTop_mono' l ?_ (hN.const_mul_atTop he)
    filter_upwards [hp1, hl] with i hi hh
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
    have hyp : p i ^ (r₀.val + 1) ≤ p i ^ d := pow_le_pow_right₀ hi r₀.isLt
    have hp0 : 0 < p i ^ d := pow_pos (zero_lt_one.trans_le hi) _
    have hh' : e / p i ^ d ≤ |A i| := by
      refine (div_le_iff₀ hp0).mpr (hh.trans ?_)
      exact mul_le_mul_of_nonneg_left hyp (abs_nonneg _)
    calc
      e * ((N i : ℝ) ^ 2 / p i ^ d) = (N i : ℝ) ^ 2 * (e / p i ^ d) := by ring
      _ ≤ _ := by gcongr
  have hg : Tendsto (fun i => (N i : ℝ) * Real.sqrt |A i|) l atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [(tendsto_atTop.1 hsq) (u ^ 2)] with i hi
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hi
  refine (quadratic_cancellation A (fun i => L i + D i) (fun i => Q i + E i) N hA hg).congr' ?_
  refine Filter.Eventually.of_forall fun i => ?_
  apply congrArg (fun z : ℂ => z / (N i : ℂ))
  apply sum_congr rfl
  intro j hj
  rw [fourier_phase, ← phase_add]
  congr 1
  have he : A i * (j : ℝ)^2 + L i * j + Q i =
      ∑ r, 2 * Real.pi * k r * ((a * (j : ℝ)^2 + B i*j+C i)/p i ^ (r.val+1)) := by
    simp only [A, L, Q, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro r hr
    dsimp [b]
    ring
  linarith only [he]

lemma linear_cancellation {ι : Type*} {l : Filter ι} (p : ι → ℝ) (N : ι → ℕ)
    (c : ℝ) (hc : c ≠ 0) (E : ι → ℝ) (hp : Tendsto p l atTop)
    (hN : Tendsto (fun i => (N i : ℝ)/p i) l atTop) :
    Tendsto (fun i => (∑ j ∈ range (N i), phase (c / p i * j + E i)) / (N i : ℂ)) l (𝓝 0) := by
  have hsmall := ((hp.const_div_atTop c).abs.eventually_lt_const (show |(0:ℝ)| < 1 by norm_num))
  have hbound := hN.const_div_atTop (4 / |c|)
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hsmall, hp.eventually_gt_atTop 0, hN.eventually_gt_atTop 0,
    hbound.eventually_lt_const hε] with i hi hip hiN hie
  have hn : 0 < (N i : ℝ) := (div_pos_iff_of_pos_right hip).mp hiN
  have hx : 0 < |c / p i| := abs_pos.mpr (div_ne_zero hc hip.ne')
  have hb := norm_sum_linear (E i) (N i) hx hi.le
  rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_div, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hb hn.le).trans_lt ?_
  rw [abs_div, abs_of_pos hip]
  convert hie using 1
  field_simp

lemma mixed_power_cancellation {ι : Type*} {l : Filter ι} {d : ℕ}
    (p : ι → ℝ) (N : ι → ℕ) (a : ℝ) (ha : 0 < a) (B C E : ι → ℝ)
    (c : ℝ) (hc : c ≠ 0) (hp : Tendsto p l atTop)
    (hN : Tendsto (fun i => (N i : ℝ)^2 / p i^d) l atTop)
    (hL : Tendsto (fun i => (N i : ℝ) / p i) l atTop)
    (k : Fin (d+1) → ℤ) (hk : k ≠ 0) :
    Tendsto (fun i => (∑ j ∈ range (N i), mFourier k
      (fun r => ((Fin.cons (α := fun _ => ℝ) (c / p i * j + E i) (fun s : Fin d =>
        (a * (j : ℝ)^2 + B i*j+C i) / p i^(s.val+1)) r : ℝ) : UnitAddCircle))) /
      (N i : ℂ)) l (𝓝 0) := by
  classical
  let tail : Fin d → ℤ := fun s => k s.succ
  let h : ℝ := 2 * Real.pi * k 0
  have split (i : ι) (j : ℕ) (x : Fin d → ℝ) :
      mFourier k (fun r => ((Fin.cons (α := fun _ => ℝ) (c / p i * j + E i) x r : ℝ) : UnitAddCircle)) =
        phase (h * (c / p i * j + E i)) * mFourier tail (fun s => (x s : UnitAddCircle)) := by
    rw [fourier_phase, fourier_phase, Fin.sum_univ_succ, phase_add]
    simp only [Fin.cons_zero, Fin.cons_succ, tail, h]
  by_cases ht : tail = 0
  · have hne : k 0 ≠ 0 := by
      intro he
      apply hk
      exact funext (Fin.cases he fun s => congrFun ht s)
    have hhc : h*c ≠ 0 := by
      dsimp [h]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hne)) hc
    refine (linear_cancellation p N (h*c) hhc (fun i => h * E i) hp hL).congr' ?_
    refine Filter.Eventually.of_forall fun i => ?_
    apply congrArg (fun z : ℂ => z / (N i : ℂ))
    apply sum_congr rfl
    intro j hj
    rw [split, ht, mFourier_zero]
    simp only [ContinuousMap.one_apply, mul_one]
    congr 1
    ring
  · refine (twisted_successive_cancellation p N a ha B C (fun i => h*c / p i)
      (fun i => h*E i) hp hN tail ht).congr' ?_
    refine Filter.Eventually.of_forall fun i => ?_
    apply congrArg (fun z : ℂ => z / (N i : ℂ))
    apply sum_congr rfl
    intro j hj
    rw [split]
    congr 2
    ring

end OMA.TripleCarry

end

section

/- The second carry for the six signed factors in Land's width-three family. -/
namespace OMA.TripleCarry
open Finset

def automaticDigit (b : Fin 6) (v : ℕ) : Prop :=
  420 < v ∨ (v = 420 ∧ offset b < 391) ∨ (v = 0 ∧ 391 < offset b)

instance (b : Fin 6) (v : ℕ) : Decidable (automaticDigit b v) := by
  unfold automaticDigit
  infer_instance

theorem digit_interval {n Q y : ℕ} {v e : ℤ}
    (hQ : 0 < Q) (h : 840*(n:ℤ) = 840*((Q:ℤ)*y) + Q*v + e)
    (herr : -(Q:ℤ) < e ∧ e < Q)
    (hv : (421 ≤ v ∧ v ≤ 839) ∨ (v = 420 ∧ 0 ≤ e) ∨ (v = 0 ∧ e < 0)) :
    Q ≤ 2 * (n % Q) := by
  have hpos : 0 < (Q:ℤ) := by exact_mod_cast hQ
  have apply_mid (k : ℕ) (hlo : 2*((Q:ℤ)*k)+Q ≤ 2*n)
      (hhi : (n:ℤ) < (Q:ℤ)*(k+1)) : Q ≤ 2*(n % Q) :=
    middle_carry n Q k (by exact_mod_cast hlo) (by exact_mod_cast hhi)
  rcases hv with hv | ⟨rfl, he⟩ | ⟨rfl, he⟩
  · have hl := mul_le_mul_of_nonneg_left hv.1 hpos.le
    have hh := mul_le_mul_of_nonneg_left hv.2 hpos.le
    apply apply_mid y <;> linarith
  · apply apply_mid y <;> linarith
  · have hy : 0 < y := by
      by_contra! hz
      have : y = 0 := by omega
      subst y
      simp at h
      omega
    have hy' : ((y-1 : ℕ):ℤ) + 1 = y := by omega
    have ht := congrArg (fun z : ℤ => (Q:ℤ)*z) hy'
    apply apply_mid (y-1) <;> linarith

theorem large_second_digit {p t a : ℕ} (b : Fin 6)
    (hp : 3000 < p) (hpa : branch b t = p*a)
    (hsize : 40000*(t+1) ≤ p^2) (hv : automaticDigit b (a^2 % 840)) :
    p^2 ≤ 2*(family t % p^2) := by
  let c : ℤ := (offset b:ℤ) - 391
  let error : ℤ := -2*c*(branch b t : ℤ) + c^2 - 2521
  have hframe : 840*(family t:ℤ) = (p:ℤ)^2 * (a:ℤ)^2 + error := by
    rw [← mul_pow]
    have he : (branch b t : ℤ) = (p:ℤ)*a := by exact_mod_cast hpa
    rw [← he]
    dsimp [family, error, c, branch]
    ring
  have hab : 0 < a := by
    have hb := branch_pos b t
    by_contra! ha
    simp [show a = 0 by omega] at hpa
    omega
  have hbp : p ≤ branch b t := hpa ▸ Nat.le_mul_of_pos_right _ hab
  have hsize' : (40000:ℤ)*((t:ℤ)+1) ≤ (p:ℤ)^2 := by exact_mod_cast hsize
  have hnear : -((p^2:ℕ):ℤ) < error ∧ error < ((p^2:ℕ):ℤ) := by
    dsimp [error, c, branch]
    fin_cases b <;> norm_num [offset] <;> omega
  have hsign : (offset b < 391 → 0 ≤ error) ∧ (391 < offset b → error < 0) := by
    dsimp [error, c, branch] at *
    fin_cases b <;> norm_num [offset] at * <;> omega
  have hdiv := Nat.div_add_mod (a^2) 840
  have hz : (840:ℤ)*((a^2/840:ℕ):ℤ) + ((a^2 % 840:ℕ):ℤ) = (a:ℤ)^2 := by
    exact_mod_cast hdiv
  apply digit_interval (y := a^2/840) (v := ((a^2 % 840 : ℕ):ℤ)) (e := error)
    (pow_pos (by omega) 2) _ hnear
  · rcases hv with hv | ⟨hv,hb⟩ | ⟨hv,hb⟩
    · have hm := Nat.mod_lt (a^2) (by decide : 0 < 840)
      exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by exact_mod_cast hv, hsign.1 hb⟩)
    · exact Or.inr (Or.inr ⟨by exact_mod_cast hv, hsign.2 hb⟩)
  · simp only [Nat.cast_pow]
    rw [hframe]
    calc
      _ = (p:ℤ)^2 * (840*((a^2/840:ℕ):ℤ) + ((a^2 % 840:ℕ):ℤ)) + error :=
        congrArg (fun z : ℤ => (p:ℤ)^2*z + error) hz.symm
      _ = _ := by ring

end OMA.TripleCarry

end

section

/- Exact weights of exceptional signed factors at the second carry. -/
namespace OMA.TripleCarry
open Finset

def secondResidue (r : ℕ) (b : Fin 6) :=
  (((420 + offset b) * r^11)^2) % 840

def adverse (r : ℕ) : Finset (Fin 6) :=
  univ.filter (fun b => ¬automaticDigit b (secondResidue r b))

def weight (s : ℕ) : ℕ :=
  if s ∈ ({1, 6, 29, 34} : Finset ℕ) then 3 else
    if s ∈ ({2, 8, 12, 13, 22, 23, 27, 33} : Finset ℕ) then 1 else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem reduced_table : ∀ r : Fin 840, Nat.Coprime r 840 →
    (r.val^12 % 840 = 1 ∧ (adverse r.val).card = weight (r.val % 35)) := by
  decide +kernel

theorem total_weight : (∑ s ∈ (range 35).filter (fun s => s.Coprime 35), weight s) = 20 := by
  decide +kernel

theorem weight_by_class {p : ℕ} (hp : p.Prime) (hlarge : 840 < p) :
    (adverse (p % 840)).card = weight (p % 35) := by
  have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hlarge.not_ge (Nat.le_of_dvd (by decide) h))
  have hc : Nat.Coprime (p % 840) 840 := by
    change (p % 840).gcd 840 = 1
    rw [← Nat.gcd_rec 840 p]
    exact hcop.symm
  have h := (reduced_table ⟨p%840, Nat.mod_lt p (by decide)⟩ hc).2
  simpa [Nat.mod_mod_of_dvd _ (by decide : 35 ∣ 840)] using h

theorem quotient_second_residue {p t a : ℕ} (b : Fin 6) (hp : p.Prime)
    (hlarge : 840 < p) (ht : t ≡ 1 [MOD 2]) (hpa : branch b t = p*a) :
    a^2 % 840 = secondResidue (p%840) b := by
  have hcop := hp.coprime_iff_not_dvd.mpr (fun h => hlarge.not_ge (Nat.le_of_dvd (by decide) h))
  have hc : Nat.Coprime (p%840) 840 := by
    change (p % 840).gcd 840 = 1
    rw [← Nat.gcd_rec 840 p]
    exact hcop.symm
  let r := p % 840
  have hr : r ≡ p [MOD 840] := Nat.mod_modEq _ _
  have hpow : r^12 ≡ 1 [MOD 840] :=
    (reduced_table ⟨r,Nat.mod_lt _ (by decide)⟩ hc).1
  have hscale : 420*t ≡ 420 [MOD 840] := by
    simpa using ht.mul_left' 420
  have hq : p*a ≡ 420+offset b [MOD 840] := by
    rw [← hpa]
    exact hscale.add_right _
  have he : a ≡ (420+offset b)*r^11 [MOD 840] := calc
    a = 1*a := (one_mul _).symm
    _ ≡ r^12*a [MOD 840] := hpow.symm.mul_right _
    _ = (r*a)*r^11 := by ring
    _ ≡ (p*a)*r^11 [MOD 840] := (hr.mul_right a).mul_right _
    _ ≡ (420+offset b)*r^11 [MOD 840] := hq.mul_right _
  exact he.pow 2

theorem adverse_of_only_first {p t : ℕ} (b : Fin 6) (hp : p.Prime) (hlarge : 3000 < p)
    (ht : t ≡ 1 [MOD 2]) (hdiv : p ∣ branch b t) (hsize : 40000*(t+1) ≤ p^2)
    (hbad : onlyFirst (family t) p) : b ∈ adverse (p%840) := by
  obtain ⟨a,ha⟩ := hdiv
  apply mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro hv
  rw [← quotient_second_residue b hp (by omega) ht ha] at hv
  have h := mem_carries hp (i := 2) (by decide) (large_second_digit b hlarge ha hsize hv)
  exact (by decide : ¬2 ≤ 1) (hbad 2 h)

end OMA.TripleCarry

end

section

/- Joint uniform distribution of the second and higher digits along a signed factor. -/

namespace OMA.TripleCarry
open Filter Topology Finset MeasureTheory UnitAddTorus

lemma circle_family_second (M p t j : ℕ) (b : Fin 6) (hp : 0 < p)
    (hd : p ∣ branch b t) :
    (((family (t+M*p*j):ℝ) / (p:ℝ)^2 : ℝ) : UnitAddCircle) =
      ((((391-(offset b:ℝ))*M / p * j + (family t:ℝ)/(p:ℝ)^2) : ℝ) : UnitAddCircle) := by
  obtain ⟨z,hz⟩ := hd
  have hz' : 420*(t:ℝ) + offset b = (p:ℝ)*z := by exact_mod_cast hz
  have he : 420*(t:ℝ)+391 = (p:ℝ)*z+(391-(offset b:ℝ)) := by linarith only [hz']
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have expand : (family (t+M*p*j):ℝ) = (family t:ℝ) +
      (420*(t:ℝ)+391)*M*p*j + 210*(M:ℝ)^2*(p:ℝ)^2*(j:ℝ)^2 := by
    unfold family
    push_cast
    ring
  have decomp : (family (t+M*p*j):ℝ) / (p:ℝ)^2 =
      ((210*M^2*j^2 + z*M*j : ℕ):ℝ) +
        ((391-(offset b:ℝ))*M / p * j + (family t:ℝ)/(p:ℝ)^2) := by
    rw [expand, he]
    push_cast
    field_simp
    ring
  have zero_int (w : ℕ) : (((w:ℝ):UnitAddCircle)) = 0 := by
    rw [← mul_one (w:ℝ), ← nsmul_eq_mul, AddCircle.coe_nsmul, AddCircle.coe_period, nsmul_zero]
  rw [decomp, AddCircle.coe_add, zero_int, zero_add]

def mixedWindowBad (M d p N t : ℕ) : Finset ℕ := (range N).filter fun j =>
  ∀ r : Fin (d+1), 2*(family (t+M*p*j) % p^(r.val+2)) < p^(r.val+2)

lemma mixed_window_bound (M d : ℕ) (b : Fin 6) (hM : 0 < M) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ p N t : ℕ, 0 < p → 0 < N → K ≤ p → K*p^d ≤ N^2 → p ∣ branch b t →
      ((mixedWindowBad M d p N t).card:ℝ) / N < (1/2:ℝ)^(d+1)+ε := by
  classical
  by_contra! h
  choose p N t hp hN hpK hNK hdiv hbad using h
  let x : ℕ → ℕ → UnitAddTorus (Fin (d+1)) := fun i j r =>
    (((family (t i+M*p i*j):ℝ)/(p i:ℝ)^(r.val+2) : ℝ) : UnitAddCircle)
  have hpTop : Tendsto (fun i => (p i:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast hpK i
  have hNTop : Tendsto (fun i => (N i:ℝ)^2/(p i:ℝ)^d) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) tendsto_natCast_atTop_atTop
    refine (le_div_iff₀ (by positivity [hp i])).mpr ?_
    exact_mod_cast hNK i
  have hLsq : Tendsto (fun i => ((N i:ℝ)/(p i:ℝ))^2) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hNTop
    rw [div_pow]
    have h1 : 1 ≤ (p i:ℝ) := by exact_mod_cast hp i
    gcongr
  have hL : Tendsto (fun i => (N i:ℝ)/(p i:ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [(tendsto_atTop.1 hLsq) (z^2)] with i hi
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hi
  let B : ℕ → ℝ := fun i => (420*(t i:ℝ)+391)*M/p i
  let C : ℕ → ℝ := fun i => (family (t i):ℝ)/(p i:ℝ)^2
  let c : ℝ := (391-(offset b:ℝ))*M
  have hc : c ≠ 0 := by
    apply mul_ne_zero _ (by positivity)
    apply sub_ne_zero.mpr
    exact_mod_cast (offset_ne b).symm
  have hweak : Tendsto (fun i => averageMeasure (N i) (hN i) (x i)) atTop
      (𝓝 (torusHaar (Fin (d+1)))) := by
    apply weyl
    intro k hk
    refine (mixed_power_cancellation (fun i => (p i:ℝ)) N (210*(M:ℝ)^2) (by positivity)
      B C C c hc hpTop hNTop hL k hk).congr' ?_
    refine Eventually.of_forall fun i => ?_
    change _ = ∫ y, mFourier k y ∂(averageMeasure (N i) (hN i) (x i) : Measure _)
    rw [averageMeasure_integral]
    apply congrArg (fun z : ℂ => z / (N i:ℂ))
    apply sum_congr rfl
    intro j hj
    congr 1
    ext r
    refine Fin.cases ?_ (fun s => ?_) r
    · simpa only [Fin.cons_zero, Fin.val_zero, zero_add, x, c, C] using
        (circle_family_second M (p i) (t i) j b (hp i) (hdiv i)).symm
    · change ((((210*(M:ℝ)^2*(j:ℝ)^2 + B i*j+C i)/(p i:ℝ)^(s.val+1) : ℝ) : UnitAddCircle)) =
        (((family (t i+M*p i*j):ℝ)/(p i:ℝ)^((s.val+1)+2) : ℝ) : UnitAddCircle)
      congr 1
      rw [pow_add (p i:ℝ) (s.val+1) 2]
      dsimp only [B, C]
      unfold family
      push_cast
      have hp0 : (p i:ℝ) ≠ 0 := by positivity [hp i]
      field_simp
      ring
  have hev := halfBox_upper_density N hN x hweak hε
  obtain ⟨i, hi⟩ := Eventually.exists hev
  have hsub : mixedWindowBad M d (p i) (N i) (t i) ⊆
      (range (N i)).filter (fun j => x i j ∈ halfBox (Fin (d+1))) := by
    intro j hj
    obtain ⟨hj,hkeep⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, fun r => ?_⟩
    simpa [x,Nat.cast_pow] using frac_mem_halfArc (pow_pos (hp i) _) (hkeep r)
  have hcard := div_le_div_of_nonneg_right (show ((mixedWindowBad M d (p i) (N i) (t i)).card:ℝ)
      ≤ ((range (N i)).filter (fun j => x i j ∈ halfBox (Fin (d+1)))).card
      by exact_mod_cast card_le_card hsub) (show (0:ℝ) ≤ N i by positivity)
  exact (not_lt_of_ge (hbad i)) (hcard.trans_lt (by simpa using hi))

end OMA.TripleCarry

end

section

/- Elementary Mertens estimates adapted from the merged Erdős 1100 normal-order H4 proof
by Marcus Buffett, based on his Erdős 377 proof and first estimates by senamakel. -/
section
open scoped Classical

namespace OMA.TripleCarry.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

end OMA.TripleCarry.Mertens
end

namespace OMA.TripleCarry
open Filter Topology Finset Real

noncomputable def primeBand (N : ℕ) (α β : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(N : ℝ) ^ β⌋₊ \ Nat.primesLE ⌊(N : ℝ) ^ α⌋₊

lemma mem_primeBand {N p : ℕ} {α β : ℝ} (hN : 0 < N) :
    p ∈ primeBand N α β ↔ p.Prime ∧ (N : ℝ) ^ α < p ∧ (p : ℝ) ≤ (N : ℝ) ^ β := by
  have hb : 0 ≤ (N : ℝ) ^ β := Real.rpow_nonneg (by positivity) _
  have ha : 0 ≤ (N : ℝ) ^ α := Real.rpow_nonneg (by positivity) _
  simp only [primeBand, Finset.mem_sdiff, Nat.mem_primesLE]
  rw [Nat.le_floor_iff hb, Nat.le_floor_iff ha]
  constructor
  · rintro ⟨⟨hb, hp⟩, hn⟩
    exact ⟨hp, lt_of_not_ge (fun h => hn ⟨h, hp⟩), hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb, hp⟩, fun hn => ha.not_ge hn.1⟩

lemma band_tendsto (α β : ℝ) (ha : 0 < α) (hab : α ≤ β) :
    Tendsto (fun N : ℕ => ∑ p ∈ primeBand N α β, (1 : ℝ) / p) atTop (𝓝 (Real.log (β/α))) := by
  have h := APPrimeMass.tendsto_prime_reciprocal_band (q := 1) (a := 1) isUnit_one ha hab
  have he (p : ℕ) : (p : ZMod 1) = 1 := Subsingleton.elim _ _
  simpa [primeBand, he] using h

end OMA.TripleCarry

namespace OMA.TripleCarry
open Filter Topology Finset Real Nat

lemma windowLength_bounds (N q : ℕ) (hq : 0 < q) :
    (N : ℝ) / q < ((N / q + 1 : ℕ) : ℝ) ∧
      ((N / q + 1 : ℕ) : ℝ) ≤ (N : ℝ) / q + 1 := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  constructor
  · apply (div_lt_iff₀ hq').2
    exact_mod_cast (show N < (N / q + 1) * q by
      rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q) q]
      have h₁ := Nat.div_add_mod N q
      have h₂ := Nat.mod_lt N hq
      omega)
  · rw [Nat.cast_add, Nat.cast_one]
    apply add_le_add_left
    apply (le_div_iff₀ hq').2
    exact_mod_cast (show N / q * q ≤ N by
      rw [Nat.mul_comm]
      exact Nat.mul_div_le _ _)

lemma normalized_branch_count {P N p k : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p)
    (hN : 0 < N) (b : Fin 6) :
    ((((range N).filter (fun u => p ^ k ∣ branch b (parameter P u))).card : ℕ) : ℝ) / N ≤
      1 / (p : ℝ) ^ k + 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := (windowLength_bounds N (p ^ k) (pow_pos hp.pos _)).2
  rw [Nat.cast_pow] at h
  apply (div_le_iff₀ hN').mpr
  calc
    _ ≤ (((N / p ^ k + 1 : ℕ) : ℝ)) := by exact_mod_cast branch_counts hp h7 hP b
    _ ≤ (N : ℝ) / (p : ℝ) ^ k + 1 := h
    _ = _ := by field_simp

lemma normalized_small_branch {P N p : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p)
    (hN : 0 < N) (hk : 1 ≤ p.log N) (b : Fin 6) :
    ((branchBad P N p b).card : ℝ) / N ≤ 2 / p * (2 / 3 : ℝ) ^ (p.log N - 1) := by
  let k := p.log N - 1
  have hk' : k + 1 = p.log N := by dsimp [k]; omega
  let q := p ^ (k + 1)
  have hq : 0 < q := pow_pos hp.pos _
  have hqN : q ≤ N := by dsimp [q]; rw [hk']; exact Nat.pow_log_le_self p hN.ne'
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hle : (1 : ℝ) ≤ (N : ℝ) / q := (le_div_iff₀ hq').mpr (by simpa using (show (q : ℝ) ≤ N by exact_mod_cast hqN))
  have hdiv : (((N / q + 1 : ℕ) : ℝ)) ≤ 2 * ((N : ℝ) / q) := by
    linarith [(windowLength_bounds N q hq).2]
  let D := ((p + 1) / 2 : ℕ)
  have hD : (D : ℝ) / p ≤ 2 / 3 := by
    apply (div_le_iff₀ hp').mpr
    have h' : (2 : ℝ) * (D : ℝ) ≤ (p : ℝ) + 1 := by
      exact_mod_cast (show 2 * D ≤ p + 1 from Nat.mul_div_le _ _)
    have h7' : (7 : ℝ) ≤ p := by exact_mod_cast (show 7 ≤ p by omega)
    linarith
  have hc : ((branchBad P N p b).card : ℝ) ≤ (D : ℝ) ^ k * ((N / q + 1 : ℕ) : ℝ) := by
    exact_mod_cast small_branch_counts (k := k) hp h7 hP b
  apply (div_le_iff₀ hN').mpr
  calc
    _ ≤ (D : ℝ) ^ k * (2 * ((N : ℝ) / q)) :=
      hc.trans (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = (2 / (p : ℝ) * ((D : ℝ) / p) ^ k) * N := by
      simp only [q, pow_succ, Nat.cast_mul, Nat.cast_pow, div_pow]
      field_simp
    _ ≤ _ := by
      change _ ≤ (2 / (p : ℝ) * (2 / 3 : ℝ) ^ k) * N
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hD _) (by positivity)) hN'.le

end OMA.TripleCarry

namespace OMA.TripleCarry
open Filter Topology Finset

lemma logarithmic_band_bound (s : Finset ℕ) (N k : ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ (k + 1) ≤ N ∧ N < p ^ (k + 2)) :
    ∑ p ∈ s, (1 : ℝ) / p ≤ 4 := by
  classical
  by_cases h : s.Nonempty
  · let q := s.min' h
    have hqs : q ∈ s := min'_mem _ _
    obtain ⟨hq, _, hqN⟩ := hs q hqs
    have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hq2 : ∀ p ∈ s, p ≤ q ^ 2 := by
      intro p hp
      have hN := (hs p hp).2.1
      have hqN' : N < (q ^ 2) ^ (k + 1) := by
        rw [← pow_mul]
        exact hqN.trans_le (Nat.pow_le_pow_right hq.pos (by omega))
      by_contra! hbad
      exact (hN.trans_lt hqN').not_ge (Nat.pow_le_pow_left hbad.le _)
    have hsub : s ⊆ Nat.primesLE (q ^ 2) := fun p hp =>
      Nat.mem_primesLE.mpr ⟨hq2 p hp, (hs p hp).1⟩
    apply le_of_mul_le_mul_right _ hlog
    show (∑ p ∈ s, (1 : ℝ) / p) * Real.log (q : ℝ) ≤ 4 * Real.log (q : ℝ)
    rw [sum_mul]
    calc
      _ ≤ ∑ p ∈ s, Real.log (p : ℝ) / p := by
        apply sum_le_sum
        intro p hp
        have hqp : (q : ℝ) ≤ p := by exact_mod_cast min'_le s p hp
        have h := Real.log_le_log (show (0 : ℝ) < q by exact_mod_cast hq.pos) hqp
        rw [div_mul_eq_mul_div, one_mul]
        exact div_le_div_of_nonneg_right h (by positivity)
      _ ≤ ∑ p ∈ Nat.primesLE (q ^ 2), Real.log (p : ℝ) / p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)) (by positivity))
      _ ≤ Real.log ((q ^ 2 : ℕ) : ℝ) + Real.log 4 := OMA.TripleCarry.Mertens.sum_log_div_le_nat _
      _ ≤ _ := by
        rw [Nat.cast_pow, Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
          (show (2 : ℝ) ≤ q by exact_mod_cast hq.two_le)
        norm_num at ⊢
        linarith
  · simp [not_nonempty_iff_eq_empty.mp h]

lemma small_prime_weight_bound (s : Finset ℕ) (N : ℕ) (hN : 0 < N)
    (hs : ∀ p ∈ s, p.Prime ∧ 40 ≤ p.log N) :
    ∑ p ∈ s, (8 : ℝ) / p * (2 / 3 : ℝ) ^ (p.log N - 1) ≤ 1 / 200 := by
  classical
  let level : ℕ → ℕ := fun p => p.log N - 1
  let r : ℝ := 2 / 3
  have hmap : ∀ p ∈ s, level p ∈ Ico 39 (N + 1) := by
    intro p hp
    have hk := (hs p hp).2
    have hb := Nat.log_le_self p N
    exact mem_Ico.mpr ⟨by dsimp [level]; omega, by dsimp [level]; omega⟩
  have hfiber := sum_fiberwise_of_maps_to hmap
    (fun p => (8 : ℝ) / p * r ^ level p)
  change ∑ p ∈ s, (8 : ℝ) / p * r ^ level p ≤ _
  rw [← hfiber]
  calc
    _ ≤ ∑ k ∈ Ico 39 (N + 1), 32 * r ^ k := by
      apply sum_le_sum
      intro k hk
      let t := s.filter fun p => level p = k
      have ht : ∀ p ∈ t, p.Prime ∧ p ^ (k + 1) ≤ N ∧ N < p ^ (k + 2) := by
        intro p hp
        obtain ⟨hps, hpk⟩ := mem_filter.mp hp
        obtain ⟨hpp, hpl⟩ := hs p hps
        have h₁ : p.log N = k + 1 := by dsimp [level] at hpk; omega
        have h₂ : (p.log N).succ = k + 2 := by omega
        exact ⟨hpp, h₁ ▸ Nat.pow_log_le_self p hN.ne',
          h₂ ▸ Nat.lt_pow_succ_log_self hpp.one_lt N⟩
      have hmain := logarithmic_band_bound t N k ht
      change ∑ p ∈ t, (8 : ℝ) / p * r ^ level p ≤ _
      calc
        _ = ∑ p ∈ t, (8 : ℝ) * (1 / p) * r ^ k := by
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
          ring
        _ = 8 * ((∑ p ∈ t, (1 : ℝ) / p) * r ^ k) := by
          rw [sum_mul, mul_sum]
          apply sum_congr rfl
          intro p hp
          ring
        _ ≤ 32 * r ^ k := by
          calc
            _ ≤ 8 * (4 * r ^ k) := by gcongr
            _ = _ := by ring
    _ = 32 * ∑ k ∈ Ico 39 (N + 1), r ^ k := by rw [mul_sum]
    _ ≤ 32 * (r ^ 39 / (1 - r)) := by
      gcongr
      exact geom_sum_Ico_le_of_lt_one (by norm_num [r]) (by norm_num [r])
    _ ≤ _ := by norm_num [r]

lemma inverse_square_sum (s : Finset ℕ) (P X : ℕ) (hP : 0 < P)
    (hs : ∀ p ∈ s, P < p ∧ p ≤ X) :
    ∑ p ∈ s, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / P := by
  by_cases hX : P ≤ X
  · have htel (Y : ℕ) (hY : P ≤ Y) : ∑ p ∈ Ioc P Y,
        ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / p) = 1 / (P : ℝ) - 1 / Y := by
      induction Y, hY using Nat.le_induction with
      | base => simp
      | succ Y hY ih =>
        have hI : Ioc P (Y + 1) = insert (Y + 1) (Ioc P Y) := by
          ext p
          simp only [mem_Ioc, mem_insert]
          omega
        rw [hI, sum_insert (by simp [mem_Ioc]), ih]
        simp
    calc
      _ ≤ ∑ p ∈ Ioc P X, (1 : ℝ) / (p : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Ioc.mpr (hs p hp))
          (fun p hp _ => by positivity)
      _ ≤ ∑ p ∈ Ioc P X, ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - 1 / p) := by
        apply sum_le_sum
        intro p hp
        have hp₂ : 2 ≤ p := by have h := (mem_Ioc.mp hp).1; omega
        rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hpos : (0 : ℝ) < (p : ℝ) - 1 := by
          have hh : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
          linarith
        have hp0 : (0 : ℝ) < p := by positivity
        calc
          (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((p - 1) * p) := by
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          _ = _ := by field_simp; ring
      _ = _ := htel X hX
      _ ≤ _ := sub_le_self _ (by positivity)
  · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => hX ((hs p hp).1.le.trans (hs p hp).2))
    rw [he, sum_empty]
    positivity

lemma prime_count_error (C : ℕ) (hC : 0 < C) :
    Tendsto (fun N : ℕ => ((Nat.primesLE (C * N)).card : ℝ) / N) atTop (𝓝 0) := by
  have hC' : (0 : ℝ) < C := by exact_mod_cast hC
  have hCN : Tendsto (fun N : ℕ => (C : ℝ) * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hC'
  have hlog : Tendsto (fun N : ℕ => Real.log ((C : ℝ) * (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hCN
  have hθ := hCN.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _
    (hlog.const_div_atTop ((Real.log 4 + 1) * C))
  filter_upwards [hθ, eventually_gt_atTop (0 : ℕ)] with N hθ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  change (Nat.primeCounting ⌊(C : ℝ) * (N : ℝ)⌋₊ : ℝ) ≤
    (Real.log 4 + 1) * ((C : ℝ) * (N : ℝ)) / Real.log ((C : ℝ) * (N : ℝ)) at hθ
  rw [← Nat.cast_mul, Nat.floor_natCast] at hθ
  rw [Nat.primesLE_card_eq_primeCounting]
  apply (div_le_iff₀ hN').mpr
  push_cast at hθ
  calc
    _ ≤ (Real.log 4 + 1) * ((C : ℝ) * (N : ℝ)) / Real.log ((C : ℝ) * N) := hθ
    _ = ((Real.log 4 + 1) * (C : ℝ) / Real.log ((C : ℝ) * N)) * N := by ring

end OMA.TripleCarry

end

section

/- Uniform mixed-digit counts on each of the six factors. -/
namespace OMA.TripleCarry
open Finset Filter Topology Real

lemma mixed_count_in_window {P N p d : ℕ} (hp : p.Prime) (h7 : 840 < p) (hP : P < p)
    (b : Fin 6) (hs : (branchBad P N p b).Nonempty) :
    ∃ a : ℕ, p ∣ branch b a ∧ (branchBad P N p b).card ≤
      (mixedWindowBad P.factorial d p (N / p + 1) a).card := by
  classical
  obtain ⟨v, hv⟩ := hs
  have hm : parameter P (v%p) ≡ parameter P v [MOD p] :=
    ((Nat.mod_modEq v p).mul_left P.factorial).add_left 93
  have hb : p ∣ branch b (parameter P (v%p)) :=
    Nat.modEq_zero_iff_dvd.mp (((hm.mul_left 420).add_right (offset b)).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hv).2.1))
  refine ⟨parameter P (v % p), hb, ?_⟩
  apply card_le_card_of_injOn (fun u => u / p)
  · intro u hu
    obtain ⟨hN, hd, hc⟩ := mem_filter.mp hu
    have hr := branch_congr (k := 1) hp h7 hP b (by simpa using hd)
      (by simpa using (mem_filter.mp hv).2.1)
    rw [pow_one] at hr
    change u % p = v % p at hr
    have hparam : parameter P (v % p) + P.factorial * p * (u / p) = parameter P u := by
      unfold parameter
      rw [← hr]
      conv_rhs => rw [← Nat.div_add_mod u p]
      generalize u / p = U
      generalize u % p = R
      ring
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hN).le)), ?_⟩
    intro r
    change 2 * (family (parameter P (v % p) + P.factorial * p * (u / p)) %
      p ^ (r.val + 2)) < p ^ (r.val + 2)
    rw [hparam]
    by_contra! he
    exact (by omega : ¬ r.val + 2 ≤ 1) (hc _ (mem_carries hp (by omega) he))
  · intro u hu v hv he
    change u / p = v / p at he
    have hr := branch_congr (k := 1) hp h7 hP b
      (by simpa using (mem_filter.mp hu).2.1) (by simpa using (mem_filter.mp hv).2.1)
    rw [pow_one] at hr
    change u % p = v % p at hr
    have h₁ := Nat.div_add_mod u p
    have h₂ := Nat.div_add_mod v p
    rw [he, hr] at h₁
    exact h₁.symm.trans h₂
lemma mixed_branch_eventually (P d : ℕ) (b : Fin 6) (hd2 : 2 ≤ d) (α β ε : ℝ)
    (hα : 0 < α) (hβ : β < 2 / (d + 2)) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ primeBand N α β, 840 < p → P < p →
      ((branchBad P N p b).card : ℝ) / N ≤
        ((1 / 2 : ℝ) ^ (d+1) + ε) * (1 / p + 1 / N) := by
  obtain ⟨K, hK⟩ := mixed_window_bound P.factorial d b (Nat.factorial_pos _) hd2 ε hε
  have hd : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hg : 0 < 2 - ((d : ℝ) + 2) * β := by
    have h := (lt_div_iff₀ hd).mp hβ
    linarith
  have hTop (z : ℝ) (hz : 0 < z) : Tendsto (fun N : ℕ => (N : ℝ) ^ z) atTop atTop :=
    (tendsto_rpow_atTop hz).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), (tendsto_atTop.1 (hTop α hα)) K,
    (tendsto_atTop.1 (hTop _ hg)) K] with N hN hbelow hgrow
  intro p hp h7 hP
  obtain ⟨hpp, hplo, hphi⟩ := (mem_primeBand hN).mp hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hKp : K ≤ p := by exact_mod_cast hbelow.trans hplo.le
  let L := N / p + 1
  have hL : 0 < L := Nat.succ_pos _
  obtain ⟨hLlo, hLhi⟩ := windowLength_bounds N p hpp.pos
  have hR : (p : ℝ) ^ (d + 2 : ℕ) ≤ (N : ℝ) ^ (β * ((d : ℝ) + 2)) := by
    rw [show (d : ℝ) + 2 = ((d + 2 : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ)) β (d + 2)]
    exact pow_le_pow_left₀ hp'.le hphi _
  have hc : (K : ℝ) * (p : ℝ) ^ (d + 2 : ℕ) ≤ (N : ℝ) ^ 2 := by
    calc
      _ ≤ (N : ℝ) ^ (2 - ((d : ℝ) + 2) * β) * (N : ℝ) ^ (β * ((d : ℝ) + 2)) :=
        mul_le_mul hgrow hR (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hN', show 2 - ((d : ℝ) + 2) * β + β * ((d : ℝ) + 2) = 2 by ring]
        norm_num
  have hKL : K * p ^ d ≤ L ^ 2 := by
    have h₁ : (N : ℝ) ≤ (L : ℝ) * (p : ℝ) := (div_lt_iff₀ hp').mp hLlo |>.le
    have h₂ := hc.trans (pow_le_pow_left₀ hN'.le h₁ 2)
    rw [pow_add, mul_pow, ← mul_assoc] at h₂
    have h₃ := le_of_mul_le_mul_right h₂ (show 0 < (p : ℝ) ^ 2 by positivity)
    exact_mod_cast h₃
  by_cases hs : (branchBad P N p b).Nonempty
  swap
  · simp only [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero, zero_div]
    positivity
  obtain ⟨a, hroot, ha⟩ := mixed_count_in_window (P := P) (N := N) (d := d) hpp h7 hP b hs
  have hv := hK p L a hpp.pos hL hKp hKL hroot
  have hcard : ((branchBad P N p b).card : ℝ) ≤
      ((1 / 2 : ℝ) ^ (d+1) + ε) * (L : ℝ) := by
    exact (show ((branchBad P N p b).card : ℝ) ≤ (mixedWindowBad P.factorial d p L a).card
      by exact_mod_cast ha).trans ((div_lt_iff₀ (by positivity : (0 : ℝ) < L)).mp hv).le
  apply (div_le_iff₀ hN').mpr
  calc
    _ ≤ _ := hcard
    _ ≤ ((1 / 2 : ℝ) ^ (d+1) + ε) * ((N : ℝ) / p + 1) :=
      mul_le_mul_of_nonneg_left hLhi (by positivity)
    _ = _ := by field_simp

end OMA.TripleCarry

end

section

/- Bounds for repeated factors, the small-prime tail and the middle exponent bands. -/
namespace OMA.TripleCarry
open Filter Topology Finset

def branchBound (P : ℕ) := 420 * P.factorial + 39492

lemma branch_le_bound {P N u : ℕ} (hu : u < N) (b : Fin 6) :
    branch b (parameter P u) ≤ branchBound P * N := by
  have hb := (offset_range b).2
  have hu' := Nat.mul_le_mul_left (420 * P.factorial) hu.le
  have hN : 1 ≤ N := by omega
  have h38 := Nat.mul_le_mul_left 39492 hN
  simp only [branch, parameter, branchBound, Nat.mul_add, Nat.add_mul, ← Nat.mul_assoc] at *
  omega

def eligible (P N : ℕ) : Finset ℕ :=
  (Nat.primesLE (branchBound P * N)).filter (fun p => P < p)

lemma eligible_info {P N p : ℕ} (hp : p ∈ eligible P N) :
    p.Prime ∧ P < p ∧ p ≤ branchBound P * N := by
  obtain ⟨hp, hf⟩ := mem_filter.mp hp
  obtain ⟨hN, hprime⟩ := Nat.mem_primesLE.mp hp
  exact ⟨hprime, hf, hN⟩

def overBranches (S : Finset ℕ) (B : Finset (Fin 6)) (f : ℕ → Fin 6 → Finset ℕ) : Finset ℕ :=
  S.biUnion (fun p => B.biUnion (f p))

lemma overBranches_bound {S : Finset ℕ} {B : Finset (Fin 6)} {f : ℕ → Fin 6 → Finset ℕ}
    {N : ℕ} (hN : 0 < N) (w : ℕ → ℝ)
    (h : ∀ p ∈ S, ∀ b ∈ B, ((f p b).card : ℝ) / N ≤ w p) :
    ((overBranches S B f).card : ℝ) / N ≤ (B.card : ℝ) * ∑ p ∈ S, w p := by
  have hcard : (overBranches S B f).card ≤ ∑ p ∈ S, ∑ b ∈ B, (f p b).card :=
    card_biUnion_le.trans (sum_le_sum fun p _ => card_biUnion_le)
  calc
    _ ≤ (∑ p ∈ S, ∑ b ∈ B, ((f p b).card : ℝ)) / N := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = ∑ p ∈ S, ∑ b ∈ B, (((f p b).card : ℝ) / N) := by
      simp only [sum_div]
    _ ≤ ∑ p ∈ S, ∑ b ∈ B, w p :=
      sum_le_sum fun p hp => sum_le_sum (h p hp)
    _ = _ := by simp [mul_sum]

def divisible (P N p k : ℕ) (b : Fin 6) : Finset ℕ :=
  (range N).filter (fun u => p ^ k ∣ branch b (parameter P u))

lemma bad_subset_divisible (P N p : ℕ) (b : Fin 6) :
    branchBad P N p b ⊆ divisible P N p 1 b := by
  intro u hu
  obtain ⟨hN, hd, _⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨hN, by simpa using hd⟩

noncomputable def primeDensityError (P N : ℕ) : ℝ :=
  (Nat.primesLE (branchBound P * N)).card / (N : ℝ)

noncomputable def bandMass (N : ℕ) (α β : ℝ) : ℝ :=
  ∑ p ∈ primeBand N α β, (1 : ℝ) / p

noncomputable def cell (P N : ℕ) (α β : ℝ) : Finset ℕ :=
  eligible P N ∩ primeBand N α β

lemma cell_bound {P N : ℕ} {α β a : ℝ} {B : Finset (Fin 6)}
    {f : ℕ → Fin 6 → Finset ℕ} (hN : 0 < N) (ha : 0 ≤ a)
    (h : ∀ p ∈ cell P N α β, ∀ b ∈ B, ((f p b).card : ℝ) / N ≤ a * (1 / p + 1 / N)) :
    ((overBranches (cell P N α β) B f).card : ℝ) / N ≤
      (B.card : ℝ) * (a * (bandMass N α β + primeDensityError P N)) := by
  refine (overBranches_bound hN _ h).trans ?_
  simp only [← mul_sum, sum_add_distrib]
  gcongr
  · exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_inter.mp hp).2)
      (fun p hp _ => by positivity)
  · simp only [sum_const, nsmul_eq_mul, primeDensityError]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by
      exact_mod_cast card_le_card (fun p hp => (mem_filter.mp (mem_inter.mp hp).1).1)) (by positivity)

abbrev allBranches : Finset (Fin 6) := univ

def squareBad (P N : ℕ) : Finset ℕ :=
  overBranches (eligible P N) allBranches (fun p => divisible P N p 2)

def smallBad (P N : ℕ) : Finset ℕ :=
  overBranches ((eligible P N).filter (fun p => 40 ≤ p.log N)) allBranches (branchBad P N)

lemma square_bad_bound {P N : ℕ} (hP : 3000 ≤ P) (hN : 0 < N) :
    ((squareBad P N).card : ℝ) / N ≤ 6 / P + 6 * primeDensityError P N := by
  unfold squareBad
  refine (overBranches_bound hN (fun p => 1 / (p : ℝ) ^ 2 + 1 / N) ?_).trans ?_
  · intro p hp b hb
    obtain ⟨hpp, hpP, _⟩ := eligible_info hp
    exact normalized_branch_count hpp (by omega) hpP hN b
  · simp only [Fintype.card_fin, card_univ, Nat.cast_ofNat, sum_add_distrib]
    rw [mul_add]
    apply add_le_add
    · rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [one_div] using inverse_square_sum (eligible P N) P (branchBound P * N)
        (by omega) (fun p hp => (eligible_info hp).2)
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simp only [sum_const, nsmul_eq_mul, primeDensityError, mul_one_div]
      exact div_le_div_of_nonneg_right (by
        exact_mod_cast card_filter_le _ _) (by positivity)

lemma small_bad_bound {P N : ℕ} (hP : 3000 ≤ P) (hN : 0 < N) :
    ((smallBad P N).card : ℝ) / N ≤ 3 / 400 := by
  unfold smallBad
  refine (overBranches_bound hN (fun p => 2 / (p : ℝ) * (2 / 3 : ℝ) ^ (p.log N - 1)) ?_).trans ?_
  · intro p hp b hb
    obtain ⟨hp, hf⟩ := mem_filter.mp hp
    obtain ⟨hpp, hpP, _⟩ := eligible_info hp
    exact normalized_small_branch hpp (by omega) hpP hN (by omega) b
  · simp only [card_univ, Fintype.card_fin, Nat.cast_ofNat, mul_sum]
    let s := (eligible P N).filter (fun p => 40 ≤ p.log N)
    have bound := small_prime_weight_bound s N hN (fun p hp =>
      ⟨(eligible_info (mem_filter.mp hp).1).1, (mem_filter.mp hp).2⟩)
    calc
      _ = (3/2:ℝ) * ∑ p ∈ s, 8/p *(2/3:ℝ)^(p.log N-1) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p hp
        ring
      _ ≤ 3/400 := by linarith
noncomputable def mediumExp (η : ℝ) (j : ℕ) : ℝ := 2 / j - η

def mediumIndices : Finset ℕ := Icc 4 80

noncomputable def bandBad (P N : ℕ) (α β : ℝ) (B : Finset (Fin 6)) : Finset ℕ :=
  overBranches (cell P N α β) B (branchBad P N)

noncomputable def mediumBad (P N : ℕ) (η : ℝ) : Finset ℕ :=
  mediumIndices.biUnion (fun j => bandBad P N (mediumExp η (j + 1)) (mediumExp η j) allBranches)

noncomputable def transitionBad (P N : ℕ) (η : ℝ) : Finset ℕ :=
  bandBad P N (1 / 2 - η) (1 / 2 + η) allBranches

lemma medium_exp_bounds {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 1000)
    {j : ℕ} (hj : j ∈ mediumIndices) :
    0 < mediumExp η (j + 1) ∧ mediumExp η (j + 1) ≤ mediumExp η j ∧
      mediumExp η j < 2 / ((j - 2 : ℕ) + 2 : ℝ) := by
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  have hj0 : (0 : ℝ) < j := by positivity
  have hj81 : (j : ℝ) + 1 ≤ 81 := by exact_mod_cast (show j + 1 ≤ 81 by omega)
  have hlow : (2 : ℝ) / 81 ≤ 2 / ((j : ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hj81
  unfold mediumExp
  push_cast
  have hdec : (2 : ℝ) / ((j : ℝ) + 1) ≤ 2 / (j : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hj0 (by linarith)
  have hc : ((j - 2 : ℕ) : ℝ) + 2 = j := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    ring
  rw [hc]
  exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def mediumDensity (P N : ℕ) (η : ℝ) : ℝ :=
  ∑ j ∈ mediumIndices, 6 * (((1 / 2 : ℝ) ^ (j - 2 + 1) + η) *
    (bandMass N (mediumExp η (j + 1)) (mediumExp η j) + primeDensityError P N))

lemma band_bad_crude {P N : ℕ} (hP : 3000 ≤ P) (hN : 0 < N)
    (α β : ℝ) (B : Finset (Fin 6)) :
    ((bandBad P N α β B).card : ℝ) / N ≤
      (B.card : ℝ) * (bandMass N α β + primeDensityError P N) := by
  have hb := cell_bound (α := α) (β := β) (B := B) (a := 1) hN zero_le_one
    (f := branchBad P N) (by
      intro p hp b hb
      have hpp := eligible_info (P := P) (N := N) (mem_inter.mp hp).1
      have hh := normalized_branch_count (N := N) (k := 1) hpp.1 (by omega) hpp.2.1 hN b
      have hsub := card_le_card (bad_subset_divisible P N p b)
      simpa using (div_le_div_of_nonneg_right (by exact_mod_cast hsub) (show (0 : ℝ) ≤ N by positivity)).trans hh)
  simpa [bandBad] using hb

lemma medium_bad_eventually (P : ℕ) (hP : 3000 ≤ P) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 1000) :
    ∀ᶠ N : ℕ in atTop, ((mediumBad P N η).card : ℝ) / N ≤ mediumDensity P N η := by
  have hev : ∀ᶠ N : ℕ in atTop, ∀ j ∈ mediumIndices,
      ∀ p ∈ primeBand N (mediumExp η (j + 1)) (mediumExp η j), ∀ b : Fin 6, 840 < p → P < p →
        ((branchBad P N p b).card : ℝ) / N ≤
          ((1 / 2 : ℝ) ^ (j - 2 + 1) + η) * (1 / p + 1 / N) := by
    rw [eventually_all_finset]
    intro j hj
    have hh := medium_exp_bounds hη hη' hj
    have hr (b : Fin 6) := mixed_branch_eventually P (j-2) b
      (by have := (mem_Icc.mp hj).1; omega) _ _ η hh.1 hh.2.2 hη
    filter_upwards [eventually_all.mpr hr] with N hN p hp b hlarge hP'
    exact hN b p hp hlarge hP' 
  filter_upwards [hev, eventually_gt_atTop (0 : ℕ)] with N hN hn
  unfold mediumBad mediumDensity
  have hc : ((mediumIndices.biUnion fun j => bandBad P N (mediumExp η (j + 1))
      (mediumExp η j) allBranches).card : ℝ) ≤
      ∑ j ∈ mediumIndices, ((bandBad P N (mediumExp η (j + 1)) (mediumExp η j) allBranches).card : ℝ) := by
    exact_mod_cast card_biUnion_le
  refine (div_le_div_of_nonneg_right hc (show (0 : ℝ) ≤ N by positivity)).trans ?_
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  have hb := cell_bound (α := mediumExp η (j + 1)) (β := mediumExp η j)
    (B := allBranches) (f := branchBad P N) (a := (1 / 2 : ℝ) ^ (j - 2 + 1) + η)
    hn (by positivity) (by
      intro p hp b hb
      obtain ⟨he, hb'⟩ := mem_inter.mp hp
      have hpP := (eligible_info he).2.1
      exact hN j hj p hb' b (by omega) hpP)
  simpa [bandBad] using hb

lemma membership_overBranches {S : Finset ℕ} {B : Finset (Fin 6)}
    {f : ℕ → Fin 6 → Finset ℕ} {p : ℕ} {b : Fin 6} {u : ℕ}
    (hp : p ∈ S) (hb : b ∈ B) (hu : u ∈ f p b) :
    u ∈ overBranches S B f :=
  mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨b, hb, hu⟩⟩

lemma membership_bandBad {P N p u : ℕ} {α β : ℝ} {B : Finset (Fin 6)} {b : Fin 6}
    (hN : 0 < N) (he : p ∈ eligible P N) (hb : b ∈ B) (hu : u ∈ branchBad P N p b)
    (hl : (N : ℝ) ^ α < p) (hh : (p : ℝ) ≤ (N : ℝ) ^ β) :
    u ∈ bandBad P N α β B :=
  membership_overBranches (mem_inter.mpr ⟨he,
    (mem_primeBand hN).mpr ⟨(eligible_info he).1, hl, hh⟩⟩) hb hu

lemma medium_cover {N p : ℕ} {η : ℝ}
    (hl : (N : ℝ) ^ mediumExp η 81 < p)
    (hh : (p : ℝ) ≤ (N : ℝ) ^ mediumExp η 4) :
    ∃ j ∈ mediumIndices,
      (N : ℝ) ^ mediumExp η (j + 1) < p ∧ (p : ℝ) ≤ (N : ℝ) ^ mediumExp η j := by
  classical
  let s := mediumIndices.filter (fun j => (p : ℝ) ≤ (N : ℝ) ^ mediumExp η j)
  have hs : s.Nonempty := ⟨4, mem_filter.mpr ⟨by decide, hh⟩⟩
  let j := s.max' hs
  have hj : j ∈ s := max'_mem _ _
  obtain ⟨hjm, hjp⟩ := mem_filter.mp hj
  refine ⟨j, hjm, ?_, hjp⟩
  have hb := mem_Icc.mp hjm
  by_cases h : j = 80
  · simpa [h] using hl
  · by_contra! h'
    have hm : j + 1 ∈ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h'⟩
    have hmax : j + 1 ≤ j := le_max' _ _ hm
    omega

lemma normalized_union_le (N : ℕ) (s t : Finset ℕ) :
    ((s ∪ t).card : ℝ) / N ≤ (s.card : ℝ) / N + (t.card : ℝ) / N := by
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_union_le s t


end OMA.TripleCarry

end

section

/- Weight the exceptional factors by the large prime's residue modulo 35. -/
namespace OMA.TripleCarry
open Filter Topology Finset

noncomputable def weightedMass (N : ℕ) (α β : ℝ) : ℝ :=
  ∑ p ∈ primeBand N α β, (weight (p%35):ℝ)/p

noncomputable def upperBad (P N : ℕ) (η : ℝ) : Finset ℕ :=
  (cell P N (1/2+η) (1+η)).biUnion (fun p => (adverse (p%840)).biUnion (branchBad P N p))

theorem upper_bad_bound {P N : ℕ} (η : ℝ) (hP : 3000 ≤ P) (hN : 0 < N) :
    ((upperBad P N η).card:ℝ)/N ≤
      weightedMass N (1/2+η) (1+η) + 6 * primeDensityError P N := by
  classical
  let S := cell P N (1/2+η) (1+η)
  have hcard : (upperBad P N η).card ≤ ∑ p ∈ S, ∑ b ∈ adverse (p%840),
      (branchBad P N p b).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have hf (p : ℕ) (hp : p ∈ S) (b : Fin 6) :
      ((branchBad P N p b).card:ℝ)/N ≤ 1/(p:ℝ)+1/N := by
    obtain ⟨hpp,hPp,_⟩ := eligible_info (mem_inter.mp hp).1
    have hsub := card_le_card (bad_subset_divisible P N p b)
    have hsub' : ((branchBad P N p b).card:ℝ) ≤ (divisible P N p 1 b).card := by exact_mod_cast hsub
    exact (div_le_div_of_nonneg_right hsub' (show (0:ℝ) ≤ N by positivity)).trans
      (by simpa [divisible] using normalized_branch_count (N := N) (k := 1) hpp (by omega) hPp hN b)
  calc
    _ ≤ (∑ p ∈ S, ∑ b ∈ adverse (p%840), ((branchBad P N p b).card:ℝ))/N := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast hcard
    _ = ∑ p ∈ S, ∑ b ∈ adverse (p%840), ((branchBad P N p b).card:ℝ)/N := by simp [sum_div]
    _ ≤ ∑ p ∈ S, ((weight (p%35):ℝ)/p + 6/N) := by
      apply sum_le_sum
      intro p hp
      have hsp := eligible_info (mem_inter.mp hp).1
      have hweight := weight_by_class hsp.1 (by omega)
      have hle : ((adverse (p%840)).card:ℝ) ≤ 6 := by
        exact_mod_cast (show (adverse (p%840)).card ≤ 6 from card_le_univ _)
      calc
        _ ≤ ∑ _b ∈ adverse (p%840), (1/(p:ℝ)+1/N) := sum_le_sum (fun b _ => hf p hp b)
        _ = ((adverse (p%840)).card:ℝ)/p + ((adverse (p%840)).card:ℝ)/N := by
          simp [div_eq_mul_inv, nsmul_eq_mul]
        _ ≤ _ := add_le_add (by rw [hweight]) (div_le_div_of_nonneg_right hle (by positivity))
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add
      · exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_inter.mp hp).2)
          (fun p hp _ => by positivity)
      · have hss : S.card ≤ (Nat.primesLE (branchBound P*N)).card :=
          card_le_card (fun p hp => (mem_filter.mp (mem_inter.mp hp).1).1)
        simp only [sum_const,nsmul_eq_mul,primeDensityError]
        calc
          _ = 6*((S.card:ℝ)/N) := by ring
          _ ≤ _ := by gcongr

theorem weighted_limit (α β : ℝ) (hα : 0 < α) (hab : α ≤ β) :
    Tendsto (fun N => weightedMass N α β) atTop (𝓝 (5/6 * Real.log (β/α))) := by
  classical
  let classes := range 35
  let A (N s : ℕ) : ℝ :=
    ∑ p ∈ (primeBand N α β).filter (fun p : ℕ => (p : ZMod 35) = (s : ZMod 35)), (1:ℝ)/p
  have reindex (N : ℕ) : weightedMass N α β = ∑ s ∈ classes, (weight s:ℝ)*A N s := by
    unfold A
    simp_rw [sum_filter, mul_sum]
    rw [sum_comm]
    unfold weightedMass
    apply sum_congr rfl
    intro p hp
    have eqv (s : ℕ) (hs : s ∈ classes) : ((p:ZMod 35) = (s:ZMod 35)) ↔ p%35=s := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp hs)]
    calc
      _ = ∑ s ∈ classes, if p%35 = s then (weight s:ℝ)/p else 0 := by
        simp [classes,Nat.mod_lt p (by decide : 0 < 35)]
      _ = _ := by
        apply sum_congr rfl
        intro s hs
        by_cases e : p%35 = s
        · simp [e,(eqv s hs).2 e,div_eq_mul_inv]
        · have he : (p:ZMod 35) ≠ (s:ZMod 35) := fun h => e ((eqv s hs).1 h)
          simp only [if_neg e, if_neg he, mul_zero]
  have cop : ∀ s : Fin 35, weight s.val ≠ 0 → s.val.Coprime 35 := by decide +kernel
  have hsum : ∑ s ∈ range 35, weight s = 20 := by decide +kernel
  have each (s : ℕ) (hs : s ∈ classes) : Tendsto (fun N => (weight s:ℝ)*A N s)
      atTop (𝓝 ((weight s:ℝ)*(Real.log (β/α)/24))) := by
    by_cases hz : weight s = 0
    · simp [hz]
    · have hc : IsUnit (s:ZMod 35) := (ZMod.isUnit_iff_coprime _ _).mpr (cop ⟨s,mem_range.mp hs⟩ hz)
      have h := APPrimeMass.tendsto_prime_reciprocal_band hc hα hab
      have ht : (35:ℕ).totient = 24 := by decide
      simpa only [A, primeBand, ht, Nat.cast_ofNat] using h.const_mul (weight s:ℝ)
  have htot : (∑ s ∈ classes, ((weight s:ℝ)*(Real.log (β/α)/24))) =
      5/6 * Real.log (β/α) := by
    rw [← sum_mul]
    have he : (∑ s ∈ classes, (weight s:ℝ)) = 20 := by exact_mod_cast hsum
    rw [he]
    ring
  rw [← htot]
  simpa only [reindex] using tendsto_finsetSum classes each

end OMA.TripleCarry

end

section

/- A parameter outside the exceptional sets satisfies every large-prime test. -/
namespace OMA.TripleCarry
open Finset Filter Topology

def passesLarge (P n : ℕ) : Prop := ∀ p ∈ (shiftProduct n).primeFactors, P < p →
  2*(shiftProduct n).factorization p ≤ (carries n p).card

noncomputable def excluded (P N : ℕ) (η : ℝ) : Finset ℕ :=
  squareBad P N ∪ smallBad P N ∪ mediumBad P N η ∪ transitionBad P N η ∪ upperBad P N η

lemma passes_outside {P N u : ℕ} (hP : 3000 ≤ P)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 1000)
    (hlarge : (40000 : ℝ) * (branchBound P : ℝ) ≤ (N : ℝ) ^ (2 * η))
    (hhuge : (branchBound P : ℝ) ≤ (N : ℝ) ^ η)
    (hu : u < N) (hu' : u ∉ excluded P N η) :
    passesLarge P (family (parameter P u)) := by
  classical
  let t := parameter P u
  let n := family t
  intro p hmem hpP'
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have h7 : 840 < p := by omega
  obtain ⟨b, hb⟩ := exists_branch hp hd
  have hbN := branch_le_bound (P := P) hu b
  have he : p ∈ eligible P N := mem_filter.mpr
    ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (branch_pos b t) hb).trans hbN, hp⟩, hpP'⟩
  have hno : ¬p ^ 2 ∣ branch b t := by
    intro hd'
    apply hu'
    have hU : u ∈ squareBad P N := membership_overBranches he (mem_univ b)
      (show u ∈ divisible P N p 2 b from mem_filter.mpr ⟨mem_range.mpr hu, hd'⟩)
    unfold excluded
    simp [hU]
  have hv := val_one_of_no_sq hp (branch_pos b t).ne' hb hno
  change 2 * (shiftProduct n).factorization p ≤ (carries n p).card
  rw [val_eq_branch hp h7 hb, hv, mul_one]
  have hfirst := first_carry hp h7 hd
  by_contra! hbad
  have honly : onlyFirst n p := by
    intro i hi
    by_contra! h
    exact hbad.not_ge (two_of_carry hfirst (by omega) hi)
  have huB : u ∈ branchBad P N p b := mem_filter.mpr ⟨mem_range.mpr hu, hb, honly⟩
  have hn : 0 < N := by omega
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < N := by positivity
  by_cases hsmall : 40 ≤ p.log N
  · have hpS : p ∈ (eligible P N).filter (fun p => 40 ≤ p.log N) :=
      mem_filter.mpr ⟨he, hsmall⟩
    have hU : u ∈ smallBad P N := membership_overBranches hpS (mem_univ b) huB
    exact hu' (by unfold excluded; simp [hU])
  have hl : (N : ℝ) ^ mediumExp η 81 < p := by
    by_contra! he
    have ham : mediumExp η 81 * 40 ≤ 1 := by unfold mediumExp; norm_num; linarith
    have hb' : (p : ℝ) ^ 40 ≤ N := calc
      _ ≤ ((N : ℝ) ^ mediumExp η 81) ^ 40 := pow_le_pow_left₀ (by positivity) he 40
      _ = (N : ℝ) ^ (mediumExp η 81 * 40) :=
        (Real.rpow_mul_natCast hn₀.le (mediumExp η 81) 40).symm
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn₁ ham
      _ = _ := Real.rpow_one _
    exact hsmall ((Nat.le_log_iff_pow_le hp.one_lt hn.ne').mpr (by exact_mod_cast hb'))
  by_cases hm : (p : ℝ) ≤ (N : ℝ) ^ mediumExp η 4
  · obtain ⟨j, hj, hjl, hjh⟩ := medium_cover hl hm
    have hU : u ∈ mediumBad P N η :=
      mem_biUnion.mpr ⟨j, hj, membership_bandBad hn he (mem_univ b) huB hjl hjh⟩
    exact hu' (by unfold excluded; simp [hU])
  have hmid : (N : ℝ) ^ ((1 : ℝ) / 2 - η) < p := by
    have he : mediumExp η 4 = 1 / 2 - η := by norm_num [mediumExp]
    rw [← he]
    exact lt_of_not_ge hm
  by_cases ht : (p : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 + η)
  · have hU : u ∈ transitionBad P N η := membership_bandBad hn he (mem_univ b) huB hmid ht
    exact hu' (by unfold excluded; simp [hU])
  have hpl : (N : ℝ) ^ ((1 : ℝ) / 2 + η) < p := lt_of_not_ge ht
  have hl : t+1 ≤ branchBound P * N := by
    have hsmall : t+1 ≤ branch b t := by
      have := (offset_range b).1
      unfold branch
      omega
    exact hsmall.trans hbN
  have hql : 40000*(t+1) ≤ p^2 := by
    have hle : (40000:ℝ)*((t:ℝ)+1) ≤ (p:ℝ)^2 := calc
      _ ≤ (40000:ℝ)*((branchBound P:ℝ)*N) := by
        gcongr
        exact_mod_cast hl
      _ = (40000:ℝ)*(branchBound P:ℝ)*N := by ring
      _ ≤ (N:ℝ)^(2*η)*N := mul_le_mul_of_nonneg_right hlarge hn₀.le
      _ = (N:ℝ)^(2*((1:ℝ)/2+η)) := by
        rw [← Real.rpow_add_one hn₀.ne']
        congr 1
        ring
      _ = ((N:ℝ)^((1:ℝ)/2+η))^2 := by
        rw [show (2:ℝ)*(1/2+η)=(1/2+η)*(2:ℕ) by ring,
          Real.rpow_mul_natCast hn₀.le]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hn₀.le _) hpl.le _
    exact_mod_cast hle
  have htmod : t ≡ 1 [MOD 2] :=
    (parameter_modEq (u := u) (Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ P))).trans
      (by decide : 93 ≡ 1 [MOD 2])
  have had := adverse_of_only_first b hp (by omega) htmod hb hql honly
  have hre : (p:ℝ) ≤ (N:ℝ)^(1+η) := calc
    _ ≤ (branchBound P:ℝ)*N := by exact_mod_cast (eligible_info he).2.2
    _ ≤ (N:ℝ)^η * N := mul_le_mul_of_nonneg_right hhuge hn₀.le
    _ = _ := by rw [← Real.rpow_add_one hn₀.ne', add_comm η 1]
  have hU : u ∈ upperBad P N η := mem_biUnion.mpr ⟨p,
    mem_inter.mpr ⟨he, (mem_primeBand hn).mpr ⟨hp,hpl,hre⟩⟩, mem_biUnion.mpr ⟨b,had,huB⟩⟩
  exact hu' (by unfold excluded; simp [hU])

lemma eventual_large_thresholds (P : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (40000 : ℝ) * (branchBound P : ℝ) ≤ (N : ℝ) ^ (2 * η) ∧
      (branchBound P : ℝ) ≤ (N : ℝ) ^ η := by
  have hg (x : ℝ) (hx : 0 < x) : Tendsto (fun N : ℕ => (N : ℝ) ^ x) atTop atTop :=
    (tendsto_rpow_atTop hx).comp tendsto_natCast_atTop_atTop
  exact ((tendsto_atTop.1 (hg _ (by positivity))) _).and ((tendsto_atTop.1 (hg _ hη)) _)


theorem shift_eq_product (n : ℕ) : (∏ i ∈ Icc 1 3, (n+i)) = shiftProduct n := by
  have h : Icc 1 3 = ({1,2,3} : Finset ℕ) := by decide
  rw [h]
  simp [shiftProduct, mul_assoc]

theorem registered_of_infinite (h : {u : ℕ | passesLarge 3705664 (family (parameter 3705664 u))}.Infinite) :
    OMA.R_Erdos727_erdos_727_R1.H3 := by
  apply h.mono
  intro u hu
  let n := family (parameter 3705664 u)
  change ∀ p ∈ (∏ i ∈ Icc 1 3, (n+i)).primeFactors, 3705664 < p →
    2*(∏ i ∈ Icc 1 3, (n+i)).factorization p ≤ (carries n p).card
  rw [shift_eq_product]
  exact hu

end OMA.TripleCarry

end

section

/- A numerical upper bound strictly below one for the total discarded proportion. -/
namespace OMA.TripleCarry
open Finset

noncomputable def slack : ℝ := 1/100000
lemma slack_pos : 0 < slack := by norm_num [slack]
lemma slack_lt : slack < 1/1000 := by norm_num [slack]

noncomputable def mediumLimit (η : ℝ) : ℝ := ∑ j ∈ mediumIndices,
  6 * (((1/2:ℝ)^(j-2+1) + η) * Real.log (mediumExp η j / mediumExp η (j+1)))

lemma medium_limit_bound : mediumLimit slack ≤ 38/100 := by
  have ratio_bound (j : ℕ) (hj : j ∈ mediumIndices) :
      Real.log (mediumExp slack j / mediumExp slack (j+1)) ≤ 251/1000 := by
    obtain ⟨hj4,hj80⟩ := mem_Icc.mp hj
    have hj' : (4:ℝ) ≤ j := by exact_mod_cast hj4
    have hj'' : (j:ℝ) + 1 ≤ 81 := by exact_mod_cast (show j+1 ≤ 81 by omega)
    have hj0 : 0 < (j:ℝ) := by linarith
    have hnext : 0 < (j:ℝ)+1 := by positivity
    have hlow : (2:ℝ)/81 ≤ 2/((j:ℝ)+1) :=
      div_le_div_of_nonneg_left (by norm_num) hnext hj''
    have hdiff : 2/(j:ℝ) - 2/((j:ℝ)+1) ≤ (1/4) * (2/((j:ℝ)+1)) := by
      field_simp
      linarith
    have hden := (medium_exp_bounds slack_pos slack_lt hj).1
    have hnum := (medium_exp_bounds slack_pos slack_lt hj).2.1
    have hr := Real.log_le_sub_one_of_pos (div_pos (hden.trans_le hnum) hden)
    apply hr.trans
    suffices h : mediumExp slack j / mediumExp slack (j+1) ≤ 1251/1000 by linarith
    apply (div_le_iff₀ hden).mpr
    simp only [mediumExp,slack,Nat.cast_add,Nat.cast_one]
    linarith only [hdiff,hlow]
  have hsrat : (∑ j ∈ Icc 4 80, ((1/2:ℚ)^(j-2+1)+1/100000)) ≤ 251/1000 := by
    decide +kernel
  have hs : (∑ j ∈ mediumIndices, ((1/2:ℝ)^(j-2+1)+slack)) ≤ 251/1000 := by
    unfold mediumIndices slack
    have hcast : ((∑ j ∈ Icc 4 80, ((1/2:ℚ)^(j-2+1)+1/100000) : ℚ) : ℝ)
        ≤ ((251/1000 : ℚ) : ℝ) := Rat.cast_le.mpr hsrat
    push_cast at hcast
    exact hcast
  calc
    mediumLimit slack ≤ ∑ j ∈ mediumIndices, 6 * (((1/2:ℝ)^(j-2+1)+slack) * (251/1000)) := by
      apply sum_le_sum
      intro j hj
      gcongr
      · positivity [slack_pos]
      · exact ratio_bound j hj
    _ = 6*((∑ j ∈ mediumIndices, ((1/2:ℝ)^(j-2+1)+slack))*(251/1000)) := by
      rw [sum_mul, mul_sum]
    _ ≤ _ := by linarith

lemma full_budget_bound :
    6/(3705664:ℝ) + 3/400 + mediumLimit slack +
    6*Real.log ((1/2+slack)/(1/2-slack)) +
    5/6*Real.log ((1+slack)/(1/2+slack)) < 98/100 := by
  have ht := Real.log_le_sub_one_of_pos
    (x := (1/2+slack)/(1/2-slack)) (by norm_num [slack])
  have htwo : Real.log 2 < 7/10 := by
    have he := Real.sum_le_exp_of_nonneg (x := (7/10:ℝ)) (by norm_num) 4
    norm_num [sum_range_succ,Nat.factorial] at he
    exact (Real.log_lt_iff_lt_exp (by norm_num)).2 (by linarith)
  have hu : Real.log ((1+slack)/(1/2+slack)) ≤ Real.log 2 :=
    Real.log_le_log (by norm_num [slack]) (by norm_num [slack])
  have hm := medium_limit_bound
  norm_num [slack] at ht hu hm ⊢
  linarith

end OMA.TripleCarry

end

section

/- Infinitude of parameters satisfying the exact registered large-prime condition. -/
namespace OMA.TripleCarry
open Filter Topology Finset

noncomputable def majorant (P N : ℕ) (η : ℝ) : ℝ :=
  6 / (P:ℝ) + 6*primeDensityError P N + 3/400 + mediumDensity P N η +
  6*(bandMass N (1/2-η) (1/2+η) + primeDensityError P N) +
  (weightedMass N (1/2+η) (1+η) + 6 * primeDensityError P N)

theorem exclusion_bound (P : ℕ) (hP : 3000 ≤ P) (η : ℝ) (hη : 0 < η) (hη' : η < 1/1000) :
    ∀ᶠ N : ℕ in atTop, ((excluded P N η).card:ℝ) / N ≤ majorant P N η := by
  filter_upwards [medium_bad_eventually P hP η hη hη', eventually_gt_atTop (0:ℕ)] with N hm hN
  have ht : ((transitionBad P N η).card : ℝ) / N ≤
      6 * (bandMass N (1/2-η) (1/2+η) + primeDensityError P N) := by
    simpa [transitionBad] using band_bad_crude hP hN (1/2-η) (1/2+η) allBranches
  unfold excluded majorant
  refine (normalized_union_le N _ _).trans (add_le_add ?_ (upper_bad_bound η hP hN))
  refine (normalized_union_le N _ _).trans (add_le_add ?_ ht)
  refine (normalized_union_le N _ _).trans (add_le_add ?_ hm)
  exact (normalized_union_le N _ _).trans (add_le_add (square_bad_bound hP hN) (small_bad_bound hP hN))

theorem majorant_limit (P : ℕ) (η : ℝ) (hη : 0 < η) (hη' : η < 1/1000) :
    Tendsto (fun N => majorant P N η) atTop
      (𝓝 (6/(P:ℝ) + 3/400 + mediumLimit η + 6*Real.log ((1/2+η)/(1/2-η)) +
        5/6*Real.log ((1+η)/(1/2+η)))) := by
  have he : Tendsto (primeDensityError P) atTop (𝓝 0) :=
    prime_count_error (branchBound P) (by unfold branchBound; positivity)
  have hb (α β : ℝ) (ha : 0 < α) (hab : α ≤ β) :
      Tendsto (fun N => bandMass N α β + primeDensityError P N) atTop (𝓝 (Real.log (β/α))) := by
    simpa [bandMass] using (band_tendsto α β ha hab).add he
  have hm : Tendsto (fun N => mediumDensity P N η) atTop (𝓝 (mediumLimit η)) := by
    unfold mediumDensity mediumLimit
    apply tendsto_finsetSum
    intro j hj
    have hh := medium_exp_bounds hη hη' hj
    exact ((hb _ _ hh.1 hh.2.1).const_mul _).const_mul _
  have h0 : Tendsto (fun N => 6/(P:ℝ) + 6*primeDensityError P N + 3/400) atTop
      (𝓝 (6/(P:ℝ)+3/400)) := by
    simpa using ((tendsto_const_nhds (x := 6/(P:ℝ))).add (he.const_mul (6:ℝ))).add
      (tendsto_const_nhds (x := (3/400:ℝ)))
  have ht := (hb (1/2-η) (1/2+η) (by linarith) (by linarith)).const_mul (6:ℝ)
  have hu := (weighted_limit (1/2+η) (1+η) (by linarith) (by linarith)).add (he.const_mul (6:ℝ))
  simpa only [majorant, mul_zero, add_zero] using ((h0.add hm).add ht).add hu

theorem infinite_good : {u : ℕ | passesLarge 3705664 (family (parameter 3705664 u))}.Infinite := by
  let P : ℕ := 3705664
  have hP : 3000 ≤ P := by decide
  have hm := (majorant_limit P slack slack_pos slack_lt).eventually_lt_const full_budget_bound
  have hE := exclusion_bound P hP slack slack_pos slack_lt
  have hL := eventual_large_thresholds P slack_pos
  apply Set.infinite_of_forall_exists_gt
  intro T
  obtain ⟨N, ⟨⟨hN,hNlarge⟩,hQ⟩,hZ⟩ :=
    (((eventually_ge_atTop ((T+1)*1000)).and hL).and hE).and hm |>.exists
  have hN0 : 0 < N := by omega
  have hN' : (0:ℝ) < N := by positivity
  have hsmall := (div_lt_iff₀ hN').mp (hQ.trans_lt hZ)
  have hsize : (excluded P N slack ∪ range (T+1)).card < (range N).card := by
    rw [card_range]
    have hTN : (T:ℝ)+1 ≤ (N:ℝ)/1000 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < 1000)).mpr
      exact_mod_cast hN
    have hc := card_union_le (excluded P N slack) (range (T+1))
    rw [card_range] at hc
    have hc' : ((excluded P N slack ∪ range (T+1)).card:ℝ) ≤
        (excluded P N slack).card+((T:ℝ)+1) := by exact_mod_cast hc
    exact_mod_cast (show ((excluded P N slack ∪ range (T+1)).card:ℝ) < N by linarith)
  obtain ⟨u,hu,hnu⟩ := exists_mem_notMem_of_card_lt_card hsize
  have hnot : u ∉ excluded P N slack := fun h => hnu (mem_union.mpr (Or.inl h))
  have huT : T < u := by
    have hnot' : u ∉ range (T+1) := fun h => hnu (mem_union.mpr (Or.inr h))
    rw [mem_range] at hnot'
    omega
  exact ⟨u, passes_outside hP slack_pos slack_lt hNlarge.1 hNlarge.2 (mem_range.mp hu) hnot, huT⟩

end OMA.TripleCarry

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1.H3 :=
  OMA.TripleCarry.registered_of_infinite OMA.TripleCarry.infinite_good

end
