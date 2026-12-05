import OMAStatements.S_oeis_a354571
-- Reuse: the definitions and `main` of this statement are identical to those of the merged statement
-- statements/oeis-a354570.lean; the proof below is the merged proofs/oeis-a354570.lean from main, reused with only
-- the statement namespace changed.

/-
Copyright (c) 2026 The PrimeNumberTheoremAnd contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jose Francisco Antonio Balderas, Vincent Beffara, Alex Kontorovich, Terence Tao,
  Ruben Van de Velde, Arend Mellendijk, Alastair Irving
-/
import Mathlib
noncomputable section
open Real Set MeasureTheory Filter Function intervalIntegral
open scoped Topology ContDiff Manifold


/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/


theorem integrable_inv_one_add_mul_sq {b : ℝ} (hb : b ≠ 0) :
    Integrable fun x ↦ (1 + (b * x) ^ 2)⁻¹ :=
  (integrable_inv_one_add_sq.comp_mul_left' hb).congr (by simp)

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]

/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
-/


section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

end

/-
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin H. Wilson, Alastair Irving
-/


section
variable {x₀ : ℝ} {a : ℕ} {f : ℝ → ℝ}

private theorem intervalIntegrable_subset_of_integrableOn
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a)))
    (k : ℕ) (hk : k + 1 ≤ a) : IntervalIntegrable f volume (x₀ + k) (x₀ + ↑(k + 1)) := by
  refine (hfi.mono_set ?_).intervalIntegrable
  rw [uIcc_of_le (by simp)]
  apply Icc_subset_Icc <;> simp [-Nat.cast_add, hk]

theorem AntitoneOn.sum_le_integral_of_integrableOn (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ .range a, f (x₀ + ↑(i + 1)) ≤ ∫ x in x₀..x₀ + a, f x :=
  have hii := intervalIntegrable_subset_of_integrableOn hfi
  calc
  _ = ∑ i ∈ .range a, ∫ _ in x₀ + i..x₀ + ↑(i + 1), f (x₀ + ↑(i + 1)) := by simp
  _ ≤ ∑ i ∈ .range a, ∫ x in x₀ + i..x₀ + ↑(i + 1), f x := by
    gcongr with i hi
    rw [Finset.mem_range, ← Nat.add_one_le_iff] at hi
    have := hii _ hi
    rify at hi this ⊢
    exact integral_mono_on_of_le_Ioo (by simp) (by simp) this fun _ _ ↦ by apply hf <;> grind
  _ = _ := by
    convert sum_integral_adjacent_intervals hii
    simp [-Nat.cast_add]

end

/-
Copyright (c) 2022 Dylan MacKenzie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dylan MacKenzie
-/


namespace Finset
section
variable (f g : ℕ → ℝ) (n : ℕ)

theorem sum_range_by_parts' :
    ∑ i ∈ range n, f i • g i =
      (∑ i ∈ range n, f i) • g (n - 1) -
        ∑ i ∈ range (n - 1), (∑ j ∈ range (i + 1), f j) • (g (i + 1) - g i) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ (f := fun i ↦ f i • g i), ih]
      simp only [sum_range_succ, smul_sub, add_smul]
      abel

end

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


section
variable {n : ℕ} {f g c : ℕ → ℝ}

theorem sum_mul_le_sum_mul_of_sum_range_le
    (hfc : ∀ k ≤ n, ∑ i ∈ range k, f i ≤ ∑ i ∈ range k, c i) (hg₀ : 0 ≤ g)
    (hg : AntitoneOn g (Set.Iio n)) :
    ∑ i ∈ range n, f i * g i ≤ ∑ i ∈ range n, c i * g i := by
  rw [← sub_nonneg, ← sum_sub_distrib]
  have hD (k) (hk : k ≤ n) : 0 ≤ ∑ i ∈ range k, (c i - f i) := by simpa [sub_nonneg] using hfc k hk
  simp_rw [← sub_mul, ← smul_eq_mul, sum_range_by_parts' (fun i ↦ c i - f i) g n, smul_eq_mul]
  rw [sub_nonneg]
  refine (sum_nonpos fun i hi ↦ ?_).trans (mul_nonneg (hD n le_rfl) (hg₀ (n - 1)))
  have hi' : i < n - 1 := mem_range.1 hi
  exact mul_nonpos_of_nonneg_of_nonpos (hD (i + 1) (by lia))
    (sub_nonpos.2 (hg (Set.mem_Iio.2 (by lia)) (Set.mem_Iio.2 (by lia)) (Nat.le_succ i)))

end
end Finset

/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/


section
variable {n : ℕ∞} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_contDiff_support_eq_eq_one_iff {s t : Set E} (hs : IsOpen s) (ht : IsClosed t)
    (h : t ⊆ s) :
    ∃ f : E → ℝ, ContDiff ℝ n f ∧ range f ⊆ Icc 0 1 ∧ support f = s ∧ (∀ x, x ∈ t ↔ f x = 1) := by
  simpa [contMDiff_iff_contDiff] using exists_contMDiff_support_eq_eq_one_iff (I := 𝓘(ℝ, E)) hs ht h

end

/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/


lemma HasCompactSupport.exists_bound_iteratedFDeriv {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
    (hf : HasCompactSupport f) (hf' : ContDiff 𝕜 ∞ f) (m : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ i ≤ m, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C := by
  have key i : ∃ C, ∀ y, ‖_root_.iteratedFDeriv 𝕜 i f y‖ ≤ C :=
    (hf'.continuous_iteratedFDeriv (mod_cast le_top)).bounded_above_of_compact_support
      (hf.iteratedFDeriv i)
  choose A hA using key
  refine ⟨max 0 ((Finset.range (m + 1)).sup' ⟨0, by simp⟩ A), le_max_left _ _, fun i hi y ↦ ?_⟩
  exact (hA i y).trans ((Finset.le_sup' A (by simpa using hi : i ∈ Finset.range (m + 1))).trans (le_max_right _ _))


/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Terence Tao
-/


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
  obtain ⟨A, hA0, hA⟩ := hφc.exists_bound_iteratedFDeriv hφ n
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


/-!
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

public noncomputable section

open Complex hiding log
open Real MeasureTheory Filter Set FourierTransform LSeries Asymptotics SchwartzMap
  Function
open scoped Topology ContDiff ComplexConjugate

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

private def S₁ : ℂ := ∑' n, term (fun n : ℕ ↦ (f n : ℂ)) σ n * φ (c₀ * log (n / x))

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
  (hG' : EqOn G (fun s ↦ LSeries (fun n : ℕ ↦ (f n : ℂ)) s - A / (s - 1)) {s | 1 < s.re}) (hpos : 0 ≤ f)

include bound hpos in
private lemma C_nonneg : 0 ≤ C := (hpos 0).trans (by simpa using bound 1)

section FourierIdentities

variable {x σ : ℝ} (ψ : 𝓢(ℝ, ℂ)) (hx : 0 < x) (hσ : 1 < σ)

include hpos bound hσ in
private lemma lSeriesSummable : LSeriesSummable (fun n : ℕ ↦ (f n : ℂ)) (σ : ℂ) := by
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
    S₁ f σ (𝓕 ψ) x = ∫ t : ℝ, LSeries (fun n : ℕ ↦ (f n : ℂ)) (σ + t * I) * ψ t * x ^ (t * I) :=
  calc
    _ = ∑' n, ∫ t, term (fun n : ℕ ↦ (f n : ℂ)) σ n * 𝐞 (-(c₀ * log (n / x) * t)) • ψ t := by
      simp [S₁, fourier_coe, fourier_eq, integral_const_mul]
    _ = ∫ t, ∑' n, _ := by
      refine integral_tsum_of_summable_integral_norm (fun n ↦ ?_) ?_
      · exact (ψ.integrable.norm.const_mul ‖term (fun n : ℕ ↦ (f n : ℂ)) σ n‖).mono' (by fun_prop)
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
  simp only [div_eq_mul_inv, inv_pow]
  ring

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
  exact ((integrableOn_comp_log_Ioi_zero _).2
    (((integrable_inv_one_add_mul_sq (by positivity)).comp_sub_right _).const_mul _)).congr_fun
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
      simpa using @AntitoneOn.sum_le_integral_of_integrableOn 0 m (fun t ↦ x⁻¹ * w (t / x))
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
      Finset.sum_mul_le_sum_mul_of_sum_range_le
        (fun k _ ↦ by simpa [mul_comm, Real.norm_of_nonneg (hpos _)] using bound k)
        (fun i ↦ by
          simp only [Pi.zero_apply]
          split_ifs
          exacts [zero_le_one, mul_nonneg (by positivity) (w_nonneg (by positivity))])
        ((antitone_ite_w hx₀).antitoneOn _)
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
  rw [norm_mul, term_of_ne_zero' one_ne_zero, cpow_one, norm_div, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left (Ψ.norm_fourier_le_Q_mul _) (by positivity)).trans_eq (by ring)

include bound hpos hx in
private theorem tendsto_S₁ : Tendsto (S₁ f · (𝓕 Ψ) x) (𝓝[>] 1) (𝓝 (S₁ f 1 (𝓕 Ψ) x)) := by
  simp only [S₁]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_sum_log_range bound hpos hx).mul_left Ψ.Q) (fun n ↦ ?_) ?_
  · refine (Continuous.tendsto ?_ 1).mono_left nhdsWithin_le_nhds
    rcases eq_or_ne n 0 with rfl | hn
    · simpa [term] using continuous_const
    · simp only [term, hn, ↓reduceIte]
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      exact (continuous_const.div (Complex.continuous_ofReal.const_cpow (.inl hn'))
        (fun _ ↦ Complex.cpow_ne_zero_iff.2 (.inl hn'))).mul continuous_const
  · refine eventually_nhdsWithin_of_forall fun σ (hσ : 1 < σ) n ↦ ?_
    refine le_trans ?_ ((norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp))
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
private lemma summable_term_mul : Summable fun n ↦ ‖(term (fun n : ℕ ↦ (f n : ℂ)) 1 n) * 𝓕 Ψ (c₀ * log (n / x))‖ :=
  .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_term_mul_le Ψ x (fun n : ℕ ↦ (f n : ℂ)))
    (by simpa using (summable_sum_log_range bound hpos hx).const_smul Ψ.Q)

include bound hpos hx in
/-- The map `φ ↦ S f A 1 (𝓕 φ) x` is linear in the test function. -/
private lemma S_one_sub : S f A 1 (𝓕 (φ - φ')) x = S f A 1 (𝓕 φ) x - S f A 1 (𝓕 φ') x := by
  have hs (ψ : 𝓢(ℝ, ℂ)) := (summable_term_mul bound hpos ψ hx).of_norm
  have hi (ψ : 𝓢(ℝ, ℂ)) : IntegrableOn (fun u ↦ 𝓕 ψ (c₀ * u)) (Ici (-log x)) :=
    ((𝓕 ψ).integrable.comp_mul_left' (by positivity)).integrableOn
  have hsub : 𝓕 (φ - φ') = 𝓕 φ - 𝓕 φ' := (fourierCLM ℂ 𝓢(ℝ, ℂ)).map_sub _ _
  simp only [S, S₁, S₂_one, hsub, sub_apply, mul_sub, ofReal_one]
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
          fun n ↦ (norm_term_mul_le φ x (fun n : ℕ ↦ (f n : ℂ)) n).trans_eq (by simp)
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
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff
    isOpen_Ioo isClosed_Icc (Icc_subset_Ioo hab hcd)
  have h5 := HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (h3 ▸ Ioo_subset_Icc_self)
  have h6 := indicator_le' (fun x hx ↦ ((h4 x).mp hx).ge) fun x _ ↦ (h2 (mem_range_self x)).1
  have h7 : ψ ≤ indicator (Ioo a d) 1 := fun x ↦ le_indicator_apply
    (fun _ ↦ (h2 (mem_range_self x)).2) (fun hx ↦ (notMem_support.mp (h3 ▸ hx)).le)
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



open Finset Filter
open scoped Topology

namespace Selle

noncomputable def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem chi_nontrivial : chi ≠ 1 := by
  intro h
  have hh := congrArg (fun f : DirichletCharacter ℂ 4 ↦ f (3 : ZMod 4)) h
  have h3 : IsUnit (3 : ZMod 4) := by decide
  have hχ : ZMod.χ₄ (3 : ZMod 4) = -1 := rfl
  have : (-1 : ℂ) = 1 := by simpa [chi, hχ, MulChar.one_apply h3] using hh
  norm_num at this

private noncomputable def mags (s : ℝ) (n : ℕ) : ℝ := ((2 * (n : ℝ) + 1) ^ s)⁻¹
private noncomputable def partialSum (s : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (-1 : ℝ) ^ i * mags s i

private lemma pair_partial (s : ℝ) (n : ℕ) :
    ∑ i ∈ range (2 * n), LSeries.term (fun k : ℕ ↦ chi k) (s : ℂ) i = (partialSum s n : ℂ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    have hEven : chi (2 * n : ℕ) = 0 := by
      change ((ZMod.χ₄ ((2*n : ℕ) : ZMod 4) : ℤ) : ℂ) = 0
      rw [ZMod.χ₄_nat_eq_if_mod_four, if_pos (by omega)]
      simp
    have hOdd : chi (2 * n + 1 : ℕ) = ((-1 : ℂ) ^ n) := by
      change ((ZMod.χ₄ ((2*n+1 : ℕ) : ZMod 4) : ℤ) : ℂ) = _
      rw [ZMod.χ₄_eq_neg_one_pow (by omega), show (2*n+1)/2 = n by omega]
      push_cast
      rfl
    rw [show 2 * (n + 1) = 2*n + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
    have he0 : LSeries.term (fun k : ℕ ↦ chi k) (s : ℂ) (2 * n) = 0 := by
      unfold LSeries.term
      split <;> simp only [hEven, zero_div]
    rw [he0, add_zero, LSeries.term_of_ne_zero (by omega : 2*n+1≠0), hOdd]
    simp only [partialSum, sum_range_succ, Complex.ofReal_add, add_right_inj]
    have hbase : ((2 * (n : ℝ) + 1 : ℝ) : ℂ) = (2 * n + 1 : ℕ) := by push_cast; ring
    simp only [mags, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_inv, Complex.ofReal_cpow (by positivity : 0 ≤ 2*(n:ℝ)+1), hbase, div_eq_mul_inv]

private lemma beta_partial (s : ℝ) (hs : 1 < s) :
    Tendsto (fun n ↦ (partialSum s n : ℂ)) atTop (𝓝 (chi.LFunction (s : ℂ))) := by
  have hs' : 1 < (s : ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries chi hs']
  have hh := ((DirichletCharacter.LSeriesSummable_of_one_lt_re chi hs').hasSum.tendsto_sum_nat)
  have hN : Tendsto (fun n : ℕ ↦ 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp; omega) tendsto_id
  exact (hh.comp hN).congr (pair_partial s)

private lemma mags_antitone (s : ℝ) (hs : 0 ≤ s) : Antitone (mags s) := by
  intro i j hij
  unfold mags
  gcongr

private lemma partial_cont (k : ℕ) : Continuous (fun s ↦ partialSum s k) := by
  unfold partialSum mags
  apply continuous_finsetSum _
  intro i _
  exact continuous_const.mul (Continuous.inv₀ (Real.continuous_const_rpow (by positivity))
    (fun _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne'))

private lemma beta_cont : Continuous (fun s : ℝ ↦ chi.LFunction (s : ℂ)) :=
  (DirichletCharacter.differentiable_LFunction chi_nontrivial).continuous.comp Complex.continuous_ofReal

theorem beta_one : chi.LFunction 1 = (Real.pi / 4 : ℝ) := by
  have hRe : Tendsto (fun s : ℝ ↦ (chi.LFunction (s : ℂ)).re) (𝓝[>] 1)
      (𝓝 (chi.LFunction 1).re) := by
    simpa [Function.comp_def] using ((Complex.continuous_re.comp beta_cont).tendsto 1).mono_left nhdsWithin_le_nhds
  have hIm : (chi.LFunction 1).im = 0 := by
    have him' (s : ℝ) (hs : 1 < s) : (chi.LFunction (s : ℂ)).im = 0 := by
      exact tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (beta_partial s hs))
        (by simp [Function.comp_def])
    apply tendsto_nhds_unique (f := fun s : ℝ ↦ (chi.LFunction (s : ℂ)).im) (l := 𝓝[>] 1)
    · simpa [Function.comp_def] using ((Complex.continuous_im.comp beta_cont).tendsto 1).mono_left nhdsWithin_le_nhds
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs using (him' s hs).symm
  have bounds (k : ℕ) : partialSum 1 (2*k) ≤ (chi.LFunction 1).re ∧
      (chi.LFunction 1).re ≤ partialSum 1 (2*k+1) := by
    have hb (s : ℝ) (hs : 1<s) : partialSum s (2*k) ≤ (chi.LFunction (s : ℂ)).re ∧
        (chi.LFunction (s : ℂ)).re ≤ partialSum s (2*k+1) := by
      have hp : Tendsto (partialSum s) atTop (𝓝 (chi.LFunction (s : ℂ)).re) :=
        Complex.continuous_re.continuousAt.tendsto.comp (beta_partial s hs)
      exact ⟨(mags_antitone s (by linarith)).alternating_series_le_tendsto hp k,
        (mags_antitone s (by linarith)).tendsto_le_alternating_series hp k⟩
    exact ⟨le_of_tendsto_of_tendsto (((partial_cont _).tendsto _).mono_left nhdsWithin_le_nhds)
        hRe (eventually_nhdsWithin_of_forall (fun s hs ↦ (hb s hs).1)),
      le_of_tendsto_of_tendsto hRe (((partial_cont _).tendsto _).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall (fun s hs ↦ (hb s hs).2))⟩
  have leib : Tendsto (partialSum 1) atTop (𝓝 (Real.pi / 4)) := by
    change Tendsto (fun k ↦ ∑ i ∈ range k, (-1 : ℝ) ^ i * mags 1 i) _ _
    simpa [mags, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  have he : Tendsto (fun k : ℕ ↦ 2*k) atTop atTop := tendsto_atTop_mono (by intro k; dsimp; omega) tendsto_id
  have ho : Tendsto (fun k : ℕ ↦ 2*k+1) atTop atTop := tendsto_atTop_mono (by intro k; dsimp; omega) tendsto_id
  apply Complex.ext
  · exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds (leib.comp ho) (fun k ↦ (bounds k).2))
      (le_of_tendsto_of_tendsto' (leib.comp he) tendsto_const_nhds (fun k ↦ (bounds k).1))
  · exact hIm

end Selle


namespace Selle

open Finset ArithmeticFunction


def weight : ArithmeticFunction ℕ := ArithmeticFunction.prodPrimeFactors (fun p ↦ if p%4=3 then 2 else 0)

def characterAF : ArithmeticFunction ℤ := toArithmeticFunction (fun n : ℕ ↦ ZMod.χ₄ n)
noncomputable def oddAF : ArithmeticFunction ℤ := toArithmeticFunction (fun n : ℕ ↦ (1 : DirichletCharacter ℤ 4) n)

lemma principal_value (n : ℕ) : (1 : DirichletCharacter ℤ 4) n = if n%2=1 then 1 else 0 := by
  have hp : Nat.Coprime n 4 ↔ n%2=1 := by
    rw [show 4 = 2^2 by decide, Nat.coprime_pow_right_iff (by decide : 0<2), Nat.coprime_comm,
      Nat.prime_two.coprime_iff_not_dvd]
    omega
  split_ifs with hn
  · exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n 4).2 (hp.2 hn))
  · exact MulChar.map_nonunit _ (fun h ↦ hn (hp.1 ((ZMod.isUnit_iff_coprime n 4).1 h)))

lemma oddAF_value (n : ℕ) : oddAF n = if n%2=1 then 1 else 0 := by
  by_cases hn : n=0
  · simp [hn]
  · simpa [oddAF,toArithmeticFunction,hn] using principal_value n

lemma characterAF_value (n : ℕ) : characterAF n = ZMod.χ₄ n := by
  by_cases hn : n=0
  · simp [hn]
  · simp [characterAF,toArithmeticFunction,hn]

lemma weight_pp {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weight (p^k) = if k=0 then 1 else if p%4=3 then 2 else 0 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [weight,ArithmeticFunction.prodPrimeFactors_apply]
  · simp [weight,ArithmeticFunction.prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
      Nat.primeFactors_prime_pow hk hp,hk]

lemma local_sum (a b r : ℤ) (ha : a+b=r) (hbr : b*r+a=r*r) (k : ℕ) :
    b^k + a*(∑ i ∈ range k, b^i) = r^k := by
  rcases k with _ | k
  · simp
  have hr0 : a * (r-1) = 0 := by linear_combination r*ha - hbr
  have happ (k : ℕ) : a * r^k = a := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,←mul_assoc,ih]; nlinarith
  induction k with
  | zero => simpa [add_comm] using ha
  | succ k ih =>
    rw [sum_range_succ',pow_succ' r]
    simp only [pow_zero]
    have he : (∑ i ∈ range (k+1), b^(i+1)) = b * ∑ i ∈ range (k+1), b^i := by
      rw [mul_sum]; simp [pow_succ']
    rw [he,pow_succ' b (k+1)]
    linear_combination b*ih + (happ (k+1)).symm + (r^(k+1))*ha

theorem convolution_eq : characterAF * (weight : ArithmeticFunction ℤ) = oddAF := by
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ ?_ _ ?_).2
  · intro p k hp
    let a : ℤ := if p%4=3 then 2 else 0
    let b : ℤ := ZMod.χ₄ p
    let r : ℤ := (1 : DirichletCharacter ℤ 4) p
    have ha : a+b=r := by
      simp only [a,b,r,principal_value,ZMod.χ₄_nat_eq_if_mod_four]
      have hpp : p = 2 ∨ p%2=1 := hp.eq_two_or_odd
      rcases hpp with rfl | hh
      · decide
      · rcases (show p%4=1 ∨ p%4=3 by omega) with h1|h3 <;> norm_num [*]
    have hb : b*r+a=r*r := by
      simp only [a,b,r,principal_value,ZMod.χ₄_nat_eq_if_mod_four]
      rcases hp.eq_two_or_odd with rfl | hh
      · decide
      · rcases (show p%4=1 ∨ p%4=3 by omega) with h1|h3 <;> norm_num [*]
    have hv (i : ℕ) (hi : i < k) : weight (p^k / p^i) = (if p%4=3 then 2 else 0) := by
      rw [Nat.pow_div hi.le hp.pos,weight_pp hp,if_neg (by omega)]
    have hc (i : ℕ) : characterAF (p^i) = b^i := by
      rw [characterAF_value, Nat.cast_pow,map_pow]
    have hright : oddAF (p^k) = r^k := by
      change toArithmeticFunction (fun m : ℕ ↦ (1 : DirichletCharacter ℤ 4) m) (p^k) = _
      rw [←DirichletCharacter.apply_eq_toArithmeticFunction_apply _ (pow_ne_zero _ hp.ne_zero),
        Nat.cast_pow,map_pow]
    rw [hright,ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal (fun u v ↦ characterAF u * (weight : ArithmeticFunction ℤ) v),Nat.sum_divisors_prime_pow hp,sum_range_succ]
    simp only [ArithmeticFunction.natCoe_apply,Nat.div_self (pow_pos hp.pos _),hc]
    have hw1 : weight 1 = 1 := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).map_one
    rw [hw1,Nat.cast_one,mul_one,add_comm,←local_sum a b r ha hb k,add_right_inj,mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hv i (mem_range.mp hi)]
    simp [a,mul_comm]
  · exact (DirichletCharacter.isMultiplicative_toArithmeticFunction ZMod.χ₄).mul
      (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).natCast
  · exact DirichletCharacter.isMultiplicative_toArithmeticFunction _

end Selle


namespace Selle

open Finset

private lemma regroup (x : ℕ) (g : ℕ → ℕ → ℤ) :
    (∑ n ∈ Icc 1 x, ∑ z ∈ n.divisorsAntidiagonal, g z.1 z.2) =
      ∑ d ∈ Icc 1 x, ∑ k ∈ Icc 1 (x/d), g k d := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij' (fun a _ ↦ ⟨a.2.2,a.2.1⟩) (fun a _ ↦ ⟨a.2*a.1,(a.2,a.1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,k,d⟩ ha
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at ha ⊢
    obtain ⟨⟨hn,hx⟩,heq,hne⟩ := ha
    have hd : 0<d := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    have hk : 0<k := Nat.pos_of_ne_zero (by rintro rfl; simp_all)
    exact ⟨⟨hd,(Nat.le_mul_of_pos_left d hk).trans (heq.le.trans hx)⟩,
      hk,(Nat.le_div_iff_mul_le hd).2 (heq.le.trans hx)⟩
  · rintro ⟨d,k⟩ ha
    simp only [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at ha ⊢
    exact ⟨⟨Nat.mul_pos ha.2.1 ha.1.1,(Nat.le_div_iff_mul_le ha.1.1).1 ha.2.2⟩,
      trivial,Nat.ne_of_gt (Nat.mul_pos ha.2.1 ha.1.1)⟩
  · rintro ⟨n,k,d⟩ ha
    simp only [mem_sigma,Nat.mem_divisorsAntidiagonal] at ha
    change (⟨k*d, (k,d)⟩ : Σ _ : ℕ, ℕ × ℕ) = ⟨n,(k,d)⟩
    rw [ha.2.1]
  · intros; rfl
  · intros; rfl

private def cs (x : ℕ) : ℤ := if x%4=1 ∨ x%4=2 then 1 else 0

private lemma char_partial (x : ℕ) : ∑ k ∈ Icc 1 x, characterAF k = cs x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [sum_Icc_succ_top (by omega),ih,characterAF_value,ZMod.χ₄_nat_eq_if_mod_four]
    simp only [cs]
    split_ifs <;> omega

def mass (x : ℕ) := ∑ d ∈ Icc 1 x, weight d

lemma mass_le (x : ℕ) : mass x ≤ 2*x := by
  have hconv (n : ℕ) : ∑ z ∈ n.divisorsAntidiagonal, characterAF z.1 * (weight z.2 : ℤ) = oddAF n := by
    exact congrArg (fun f : ArithmeticFunction ℤ ↦ f n) convolution_eq
  have low (x : ℕ) : (∑ d ∈ Icc 1 x, (weight d : ℤ) * cs (x/d)) ≤ (x : ℤ) := by
    calc
      _ = ∑ d ∈ Icc 1 x, ∑ k ∈ Icc 1 (x/d), characterAF k * (weight d : ℤ) := by
        apply sum_congr rfl; intro d _
        rw [←char_partial,←sum_mul,mul_comm]
      _ = ∑ n ∈ Icc 1 x, oddAF n := by rw [←regroup]; simp_rw [hconv]
      _ ≤ ∑ _d ∈ Icc 1 x, (1 : ℤ) := by
        apply sum_le_sum; intro n _; rw [oddAF_value]; split <;> norm_num
      _ = _ := by simp
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp [mass]
    have hstep : ((mass x : ℕ) : ℤ) ≤ (x : ℤ) + mass (x/3) := by
      have hfilter : (Icc 1 x).filter (fun d ↦ d≤x/3) = Icc 1 (x/3) := by
        ext d; simp only [mem_filter,mem_Icc]; omega
      calc
        _ = ∑ d ∈ Icc 1 x, (weight d : ℤ) := by simp [mass]
        _ ≤ ∑ d ∈ Icc 1 x, ((weight d : ℤ)*cs (x/d) + if d≤x/3 then (weight d : ℤ) else 0) := by
          apply sum_le_sum; intro d hd
          obtain ⟨hd1,hdx⟩ := mem_Icc.mp hd
          split_ifs with hdx3
          · have hcs : 0 ≤ cs (x/d) := by unfold cs; split <;> norm_num
            linarith [mul_nonneg (Int.natCast_nonneg (weight d)) hcs]
          · have hl : 1≤x/d := (Nat.le_div_iff_mul_le hd1).2 (by simpa using hdx)
            have hu : x/d<3 := (Nat.div_lt_iff_lt_mul hd1).2 (by omega)
            have cs1 : cs (x/d)=1 := by unfold cs; split_ifs <;> omega
            simp [cs1]
        _ = (∑ d ∈ Icc 1 x, (weight d : ℤ)*cs (x/d)) + mass (x/3) := by
          rw [sum_add_distrib,←sum_filter,hfilter]
          simp [mass]
        _ ≤ _ := add_le_add_left (low x) _
    have bound := ih (x/3) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide))
    omega

end Selle


namespace Selle

open Finset Filter Asymptotics
open scoped Topology

theorem weight_range_bound (n : ℕ) : ∑ i ∈ range n, (weight i : ℝ) ≤ 2*(n : ℝ) := by
  have extra : ∑ i ∈ range n, weight i ≤ ∑ i ∈ Icc 0 n, weight i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; exact mem_Icc.mpr ⟨by omega,(mem_range.mp hi).le⟩
    · intros; omega
  have hsplit : Icc 0 n = insert 0 (Icc 1 n) := by ext i; simp; omega
  rw [hsplit,sum_insert (by simp),ArithmeticFunction.map_zero,zero_add] at extra
  exact_mod_cast extra.trans (mass_le n)

private lemma w_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (weight : ArithmeticFunction ℂ) s := by
  have h : LSeriesSummable (fun n ↦ ((weight n : ℝ) : ℂ)) s := by
    apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (r := 1) _ (fun _ ↦ by positivity) zero_le_one hs
    apply isBigO_of_le' (c := 2)
    intro n
    rw [Real.rpow_one,Real.norm_natCast,Real.norm_of_nonneg (sum_nonneg fun _ _ ↦ by positivity)]
    exact_mod_cast mass_le n
  change LSeriesSummable (fun n : ℕ ↦ (weight n : ℂ)) s
  simpa using h

private lemma characterCast : ((characterAF : ArithmeticFunction ℂ) : ℕ → ℂ) = fun n : ℕ ↦ chi n := by
  funext n; rw [ArithmeticFunction.intCoe_apply,characterAF_value]; rfl

private lemma oddCast : ((oddAF : ArithmeticFunction ℂ) : ℕ → ℂ) = fun n : ℕ ↦ (1 : DirichletCharacter ℂ 4) n := by
  funext n; rw [ArithmeticFunction.intCoe_apply]
  by_cases h : n=0
  · subst n; rw [ArithmeticFunction.map_zero,Int.cast_zero,Nat.cast_zero,MulChar.map_nonunit _ (by decide : ¬IsUnit (0 : ZMod 4))]
  · rw [oddAF,←DirichletCharacter.apply_eq_toArithmeticFunction_apply _ h]
    rw [←MulChar.ringHomComp_one (R := ZMod 4) (Int.castRingHom ℂ)]; rfl

private lemma series_eq {s : ℂ} (hs : 1 < s.re) :
    LSeries (weight : ArithmeticFunction ℂ) s =
      DirichletCharacter.LFunctionTrivChar 4 s / chi.LFunction s := by
  have hc : ((characterAF : ArithmeticFunction ℂ) * (weight : ArithmeticFunction ℂ)) =
      (oddAF : ArithmeticFunction ℂ) := by
    ext n
    have hh := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) convolution_eq
    rw [ArithmeticFunction.mul_apply]
    simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply]
    simp only [ArithmeticFunction.mul_apply,ArithmeticFunction.natCoe_apply] at hh
    exact_mod_cast hh
  have hcs : LSeriesSummable (characterAF : ArithmeticFunction ℂ) s := by
    rw [characterCast]; exact DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs
  have hh := ArithmeticFunction.LSeries_mul' hcs (w_summable hs)
  rw [hc,oddCast,characterCast] at hh
  rw [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_eq_LSeries _ hs,
    DirichletCharacter.LFunction_eq_LSeries _ hs]
  exact (eq_div_iff (DirichletCharacter.LSeries_ne_zero_of_one_lt_re chi hs)).2 (by rw [mul_comm,←hh])

noncomputable def numerator (s : ℂ) := DirichletCharacter.LFunctionTrivChar₁ 4 s / chi.LFunction s

theorem weight_density : Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, (weight i : ℝ)) / n)
    atTop (𝓝 (2 / Real.pi)) := by
  have hder (s : ℂ) (hs : 1 ≤ s.re) : DifferentiableAt ℂ numerator s :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 4 s).div
      (DirichletCharacter.differentiable_LFunction chi_nontrivial s)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re chi (Or.inl chi_nontrivial) hs)
  have hone : numerator 1 = ((2/Real.pi : ℝ) : ℂ) := by
    rw [numerator,beta_one,DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
    norm_num [show (4 : ℕ).primeFactors = {2} by simpa using (Nat.primeFactors_prime_pow (by decide : 2≠0) Nat.prime_two)]
    field_simp
    ring
  apply WienerIkehara.tendsto_sum_range_div (G := dslope numerator 1) weight_range_bound _ _ (fun _ ↦ by positivity)
  · intro s hs
    rcases eq_or_ne s 1 with rfl | hne
    · exact (continuousAt_dslope_same.2 (hder 1 (by simp))).continuousWithinAt
    · exact ((continuousAt_dslope_of_ne hne).2 (hder s hs).continuousAt).continuousWithinAt
  · intro s hs
    have hs' : 1 < s.re := hs
    have hn : s ≠ 1 := by intro hh; simp [hh] at hs'
    rw [dslope_of_ne _ hn,slope_def_field,hone,numerator,DirichletCharacter.LFunctionTrivChar₁,
      Function.update_of_ne hn]
    change _ = LSeries (fun n : ℕ ↦ ((weight n : ℝ) : ℂ)) s - _
    simp only [Complex.ofReal_natCast]
    rw [show (fun n : ℕ ↦ (weight n : ℂ)) = (weight : ArithmeticFunction ℂ) by rfl,series_eq hs']
    field_simp [sub_ne_zero.mpr hn]

end Selle

namespace Selle

open Finset
open OMA.S_oeis_a354571

/-- Product of the full prime powers assigned to a chosen factor. -/
private def blocks (n : ℕ) (t : Finset ℕ) : ℕ := ∏ p ∈ t, p ^ n.factorization p

private lemma blocks_nz {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors) : blocks n t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero

private lemma blocks_factors {n : ℕ} {t : Finset ℕ} (ht : t ⊆ n.primeFactors) :
    (blocks n t).primeFactors = t := by
  induction t using Finset.induction_on with
  | empty => simp [blocks]
  | @insert p t hpt ih =>
    have hp := Nat.mem_primeFactors.mp (ht (mem_insert_self p t))
    have ht' : t ⊆ n.primeFactors := fun q hq ↦ ht (mem_insert_of_mem hq)
    rw [blocks,prod_insert hpt]
    change (p^n.factorization p * blocks n t).primeFactors = _
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.1.ne_zero) (blocks_nz ht'),
      Nat.primeFactors_prime_pow (hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1).ne' hp.1,ih ht']
    simp

private lemma blocks_all {n : ℕ} (hn : n ≠ 0) : blocks n n.primeFactors = n :=
  Nat.prod_factorization_pow_eq_self hn

private lemma blocks_one_side {d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0) (hc : d.Coprime e) :
    blocks (d*e) d.primeFactors = d := by
  calc
    _ = blocks d d.primeFactors := ?_
    _ = _ := blocks_all hd
  change (∏ p ∈ d.primeFactors, p ^ (d*e).factorization p) = ∏ p ∈ d.primeFactors, p ^ d.factorization p
  apply prod_congr rfl
  intro p hp
  have hpn : p ∉ e.primeFactors := Finset.disjoint_left.mp hc.disjoint_primeFactors hp
  have hnd : ¬p ∣ e := fun hh ↦ hpn (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hh,he⟩)
  rw [Nat.factorization_mul hd he,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero]

private theorem unitary_card {n : ℕ} (hn : n ≠ 0) :
    (n.divisorsAntidiagonal.filter (fun z ↦ z.1.Coprime z.2)).card = 2^n.primeFactors.card := by
  rw [←card_powerset]
  apply Finset.card_bij' (fun (z : ℕ × ℕ) _ ↦ z.1.primeFactors)
    (fun t _ ↦ (blocks n t,blocks n (n.primeFactors \ t)))
  case hi =>
    intro z hi
    simp only [mem_filter,Nat.mem_divisorsAntidiagonal] at hi
    obtain ⟨⟨heq,_⟩,_⟩ := hi
    exact mem_powerset.mpr (Nat.primeFactors_mono (heq ▸ dvd_mul_right _ _) hn)
  case hj =>
    intro t ht
    have ht' := mem_powerset.mp ht
    have hc : (blocks n t).Coprime (blocks n (n.primeFactors \ t)) :=
      (Nat.disjoint_primeFactors (blocks_nz ht') (blocks_nz sdiff_subset)).mp (by
        rw [blocks_factors ht',blocks_factors sdiff_subset]; exact disjoint_sdiff_self_right)
    exact mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨by
      rw [mul_comm]; exact (Finset.prod_sdiff ht').trans (blocks_all hn),hn⟩,hc⟩
  case left_inv =>
    intro z hz
    obtain ⟨⟨heq,_⟩,hc⟩ := (mem_filter.mp hz).imp_left Nat.mem_divisorsAntidiagonal.mp
    rcases z with ⟨d,e⟩
    change d*e=n at heq
    subst n
    have hde := mul_ne_zero_iff.mp hn
    have hs : (d*e).primeFactors \ d.primeFactors = e.primeFactors := by
      rw [Nat.primeFactors_mul hde.1 hde.2]; ext p
      have dis : p ∈ d.primeFactors → p ∉ e.primeFactors := fun h ↦ Finset.disjoint_left.mp hc.disjoint_primeFactors h
      constructor
      · intro h
        exact (Finset.mem_union.mp (Finset.mem_sdiff.mp h).1).resolve_left (Finset.mem_sdiff.mp h).2
      · intro h
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ h,fun h' ↦ dis h' h⟩
    change (blocks (d*e) d.primeFactors,blocks (d*e) ((d*e).primeFactors \ d.primeFactors))=(d,e)
    rw [hs,blocks_one_side hde.1 hde.2 hc,mul_comm d e,blocks_one_side hde.2 hde.1 hc.symm]
  case right_inv =>
    intro t ht
    exact blocks_factors (mem_powerset.mp ht)

theorem pairs_weight (n : ℕ) : pairs n = weight n := by
  by_cases hn : n=0
  · simp [hn,pairs]
  rw [pairs,weight,ArithmeticFunction.prodPrimeFactors_apply hn]
  split_ifs with hp
  · rw [unitary_card hn,Finset.prod_congr rfl (fun p h ↦ if_pos (hp p h))]
    simp
  · push Not at hp
    obtain ⟨p,hp,hv⟩ := hp
    exact (Finset.prod_eq_zero hp (if_neg hv)).symm

end Selle

namespace Selle

open Finset Filter
open scoped Topology

/-- If an integer sequence has a density, dividing its values by a fixed positive
integer divides its density by the same factor. -/
theorem divide_values {u : ℕ → ℕ} {D : ℝ} (m : ℕ) (hm : 0 < m)
    (h : Tendsto (fun n : ℕ ↦ (u n : ℝ) / n) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ ↦ ((u n / m : ℕ) : ℝ) / n) atTop (𝓝 (D/m)) := by
  have rem : Tendsto (fun n : ℕ ↦ ((u n % m : ℕ):ℝ) / n) atTop (𝓝 0) := by
    exact tendsto_bdd_div_atTop_nhds_zero (b := 0) (B := (m:ℝ))
      (.of_forall fun _ ↦ by positivity)
      (.of_forall fun n ↦ by exact_mod_cast (Nat.mod_lt (u n) hm).le) tendsto_natCast_atTop_atTop
  have H := (h.sub rem).div_const (m : ℝ)
  rw [sub_zero] at H
  refine H.congr fun n ↦ ?_
  have he : ((u n % m : ℕ) : ℝ) + m * ((u n / m : ℕ) : ℝ) = u n := by exact_mod_cast Nat.mod_add_div _ _
  have hm' : (m : ℝ) ≠ 0 := by positivity
  change ((u n / (n:ℝ)) - ((u n % m : ℕ):ℝ)/n)/m = _
  rw [←sub_div, div_right_comm, show ((u n : ℝ) - (u n % m : ℕ)) / m = ((u n / m : ℕ) : ℝ) by
    apply (div_eq_iff hm').2
    linarith [he, mul_comm (m:ℝ) ((u n / m : ℕ):ℝ)]]

private theorem divide_inputs {u : ℕ → ℕ} {D : ℝ} (m : ℕ) (hm : 0 < m) (hu : u 0=0)
    (h : Tendsto (fun n : ℕ ↦ (u n : ℝ) / n) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ ↦ (u (n/m) : ℝ) / n) atTop (𝓝 (D/m)) := by
  have hi : Tendsto (fun n : ℕ ↦ n/m) atTop atTop := by
    refine tendsto_atTop.mpr fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (k*m)] with n hn using (Nat.le_div_iff_mul_le hm).2 hn
  have hid : Tendsto (fun n : ℕ ↦ (n : ℝ)/n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (div_self (by positivity : (n:ℝ)≠0)).symm
  have hh := (h.comp hi).mul (divide_values m hm hid)
  rw [←div_eq_mul_one_div D (m:ℝ)] at hh
  apply hh.congr
  intro n
  dsimp
  by_cases hn : n/m=0
  · simp [hn,hu]
  · field_simp

theorem dyadic_density (u : ℕ → ℕ) {D : ℝ} (hz : u 0=0) (hb : ∀ n, u n ≤ 2*n)
    (hd : Tendsto (fun n : ℕ ↦ (u n : ℝ)/n) atTop (𝓝 D)) :
    Tendsto (fun n : ℕ ↦ ((∑ j ∈ range (n+1), u (n / 2^(j+2)) : ℕ) : ℝ)/n)
      atTop (𝓝 (D/2)) := by
  let f (n j : ℕ) := (u (n / 2^(j+2)) : ℝ) / n
  let g (j : ℕ) := D / (2:ℝ)^(j+2)
  have hg : HasSum g (D/2) := by
    convert! hasSum_geometric_two' (D/2) using 1
    ext j; dsimp [g]; rw [pow_add]; ring
  have hsum : Summable fun j : ℕ ↦ 2 / (2:ℝ)^(j+2) := by
    convert! summable_geometric_two' 1 using 1
    ext j; rw [pow_add]; ring
  have hlim : Tendsto (fun n ↦ ∑' j, f n j) atTop (𝓝 (∑' j,g j)) := by
    apply tendsto_tsum_of_dominated_convergence hsum
    · intro j
      simpa [f,g] using divide_inputs (2^(j+2)) (by positivity) hz hd
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn j
      have hd' := Nat.div_mul_le_self n (2^(j+2))
      have hk : ((n / 2^(j+2) : ℕ):ℝ) * 2^(j+2) ≤ n := by exact_mod_cast hd'
      have hu : (u (n / 2^(j+2)) : ℝ) ≤ 2*((n / 2^(j+2) : ℕ):ℝ) := by exact_mod_cast hb _
      rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<n) (by positivity : (0:ℝ)<2^(j+2))).2
      nlinarith [mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ)≤2^(j+2))]
  rw [hg.tsum_eq] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := range (n+1))]
  · simp [f,sum_div]
  · intro j hj
    have hlt : n < 2^(j+2) := by
      have hj' : j+2 < 2^(j+2) := Nat.lt_two_pow_self
      simp only [mem_range,not_lt] at hj
      omega
    simp [f,Nat.div_eq_of_lt hlt,hz]

end Selle


open Filter
open scoped Topology

namespace Selle

/-- Inverting a cumulative count preserves multiplicities at repeated terms. Here C(k) counts
terms strictly below k, and the first catalogue term has index one. -/
theorem invertCount {C w : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (hmono : Monotone C)
    (hlo : ∀ n, 0 < n → C (w n) < n) (hhi : ∀ n, n ≤ C (w n + 1))
    (hdens : Tendsto (fun k : ℕ ↦ (C k : ℝ) / k) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ ↦ (w n : ℝ) / n) atTop (𝓝 d⁻¹) := by
  have hw : Tendsto w atTop atTop := by
    refine tendsto_atTop.mpr fun k ↦ ?_
    filter_upwards [eventually_gt_atTop (C (k + 1))] with n hn
    by_contra! hk
    have := (hhi n).trans (hmono (show w n + 1 ≤ k + 1 by omega))
    omega
  have hw1 : Tendsto (fun n ↦ w n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hw
  have hz : Tendsto (fun n ↦ (w n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw)
  have hbound : Tendsto (fun n ↦ ((C (w n + 1) : ℝ) / ((w n : ℝ) + 1)) *
      (1 + (w n : ℝ)⁻¹)) atTop (𝓝 d) := by
    simpa using (hdens.comp hw1).mul (tendsto_const_nhds (x := (1 : ℝ)) |>.add hz)
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) / w n) atTop (𝓝 d) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hdens.comp hw) hbound
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact div_le_div_of_nonneg_right (by exact_mod_cast (hlo n hn).le) (by positivity)
    · filter_upwards [hw.eventually (eventually_gt_atTop (0 : ℕ))] with n hn
      have hn' : (0 : ℝ) < w n := by exact_mod_cast hn
      have hval : (((w n : ℝ) + 1)⁻¹ * (1 + (w n : ℝ)⁻¹)) = (w n : ℝ)⁻¹ := by
        field_simp
      simp only [div_eq_mul_inv, mul_assoc, hval]
      gcongr
      exact_mod_cast hhi n
  simpa only [inv_div] using hc.inv₀ hd.ne'

end Selle

namespace Selle

open Filter Finset
open scoped Topology
open OMA.S_oeis_a354571

private lemma kernel_le (n : ℕ) : kernel n ≤ 2*n := by
  simp only [kernel,pairs_weight]
  exact (sum_le_sum_of_subset_of_nonneg (by intro k hk; simp only [mem_Icc] at *; omega)
    (by intros; omega) : (∑ k ∈ Icc 2 n, weight k) ≤ mass n).trans (mass_le n)

private lemma kernel_mono : Monotone kernel := by
  intro a b hab
  apply sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hab)
  intros; omega

private lemma kernel_density : Tendsto (fun n : ℕ ↦ (kernel n : ℝ)/n) atTop (𝓝 (2/Real.pi)) := by
  have hk (n : ℕ) (hn : 0 < n) : (∑ i ∈ range (n+1), weight i) = kernel n + 1 := by
    have hs : range (n+1) = insert 0 (insert 1 (Icc 2 n)) := by ext i; simp; omega
    have h1 : weight 1 = 1 := (ArithmeticFunction.IsMultiplicative.prodPrimeFactors _).map_one
    simp [hs,kernel,pairs_weight,h1,add_comm]
  have hr : Tendsto (fun n : ℕ ↦ ((n:ℝ)+1)/n) atTop (𝓝 1) := by
    have H := tendsto_const_nhds (x := (1:ℝ)) |>.add (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    field_simp
  have h := ((weight_density.comp (tendsto_add_atTop_nat 1)).mul hr).sub tendsto_inv_atTop_nhds_zero_nat
  rw [mul_one,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hk' : (∑ i ∈ range (n+1), (weight i : ℝ)) = (kernel n : ℝ)+1 := by exact_mod_cast hk n hn
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,hk']
  field_simp
  ring

private lemma odd_mono : Monotone oddCount := fun _ _ h ↦ Nat.div_le_div_right (kernel_mono h)

private lemma even_mono : Monotone evenCount := by
  intro x y h
  calc
    evenCount x ≤ ∑ j ∈ range (x+1), kernel (y / 2^(j+2)) :=
      sum_le_sum (fun j _ ↦ kernel_mono (Nat.div_le_div_right h))
    _ ≤ evenCount y := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)

private lemma ordered_limit {C : ℕ → ℕ} (h0 : C 0=0) (hm : Monotone C)
    (hC : Tendsto (fun n : ℕ ↦ (C n : ℝ)/n) atTop (𝓝 (1/Real.pi))) :
    Tendsto (fun n : ℕ ↦ (ordered C n : ℝ)/n) atTop (𝓝 Real.pi) := by
  have hpos : 0 < 1/Real.pi := by positivity
  have htop : Tendsto (fun n : ℕ ↦ (C n : ℝ)) atTop atTop := by
    refine (hC.pos_mul_atTop hpos tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    change (C n : ℝ)/ n * n = _
    field_simp
  have hx (n : ℕ) : {k : ℕ | n≤C k}.Nonempty := by
    obtain ⟨k,hk⟩ := (htop.eventually (eventually_ge_atTop (n:ℝ))).exists
    exact ⟨k,by exact_mod_cast hk⟩
  have lo (n : ℕ) (hn : 0<n) : C (ordered C n - 1) < n := by
    by_contra! hh
    have hj : 0 < ordered C n := by
      by_contra! h
      have hh' : n≤C (ordered C n) := Nat.sInf_mem (hx n)
      rw [Nat.eq_zero_of_le_zero h,h0] at hh'; omega
    have hle : ordered C n ≤ ordered C n - 1 := Nat.sInf_le (s := {k | n≤C k}) hh
    omega
  have hh : Tendsto (fun n : ℕ ↦ ((n-1:ℕ):ℝ)/n) atTop (𝓝 1) := by
    have H := tendsto_const_nhds (x := (1:ℝ)) |>.sub (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Nat.cast_sub hn,Nat.cast_one]; field_simp
  have hprev : Tendsto (fun n : ℕ ↦ (C (n-1) : ℝ)/n) atTop (𝓝 (1/Real.pi)) := by
    have H := (hC.comp (tendsto_sub_atTop_nat 1)).mul hh
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    change (C (n-1) : ℝ) / (n-1:ℕ) * (((n-1:ℕ):ℝ) / n) = _
    have hp : (0:ℝ) < (n-1:ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    field_simp
  have H := invertCount hpos (C := fun k ↦ C (k-1)) (w := ordered C)
    (fun _ _ h ↦ hm (Nat.sub_le_sub_right h _)) lo
    (fun n ↦ by simp only [Nat.add_sub_cancel]; exact Nat.sInf_mem (hx n)) hprev
  simpa using H

theorem both : OMA.S_oeis_a354571.Statement := by
  have hodd := divide_values 2 (by omega) kernel_density
  have heven := dyadic_density kernel (by simp [kernel]) kernel_le kernel_density
  have half : (2/Real.pi)/2 = 1/Real.pi := by ring
  norm_num only [Nat.cast_ofNat] at hodd
  rw [half] at hodd heven
  exact ⟨ordered_limit (by simp [oddCount,kernel]) odd_mono hodd,
    ordered_limit (by simp [evenCount,kernel]) even_mono heven⟩

end Selle

theorem OMA.solution : type_of% @OMA.S_oeis_a354571.main := Selle.both
