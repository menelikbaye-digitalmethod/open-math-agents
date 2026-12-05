import OMAStatements.S_mo_255707
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
Disproof of `OMA.S_mo_255707.main` (MathOverflow 255707 — Smoothing inside the null space of a
partial differential operator).

Take `n = 2`, `U = ℝ²`, `k = 1`, `p = 2`, and the smooth-coefficient first-order Euler operator
  `L v(x) = x₀ ∂₀ v(x) + x₁ ∂₁ v(x) - v(x)`.
Consider the positively homogeneous radial function
  `u(x) = √(x₀² + x₁²)`.
1. `u ∈ W^{1,2}_loc(ℝ²)` with weak derivatives `D₀ u(x) = x₀ / u(x)` and `D₁ u(x) = x₁ / u(x)`
   (verified via `u_ε(x) = √(x₀² + x₁² + ε²)`, integration by parts, and dominated convergence).
2. By the same regularization `u_ε` and dominated convergence, `L u = 0` in the sense of
   distributions on `ℝ²` (`∫ u · L^* φ = 0` for every `φ ∈ C_c^∞(ℝ²)`).
3. Every smooth solution `v ∈ C^∞(ℝ²)` of `L v = 0` satisfies `v(0) = 0` and
   `(d/dt)(v(t • x) / t) = 0` for `t > 0`, hence `v(x) = fderiv ℝ v 0 x` is linear and therefore
   ODD (`v(-x) = -v(x)`).
4. Because `u` is EVEN (`u(-x) = u(x)`), for every smooth solution `v` of `L v = 0` on the compact
   square `K = [-1, 1]²`, symmetry under `x ↦ -x` yields
     `∫ x in K, |v x - u x|² = ∫ x in K, (v x² + u x²) ≥ ∫ x in K, (x₀² + x₁²) = 8 / 3 > 0`.
   Thus no sequence `u_j ∈ C^∞(ℝ²)` solving `L u_j = 0` can converge to `u` in `W^{1,2}_loc(ℝ²)`.
-/

namespace OMA.P_mo_255707

open OMA.S_mo_255707 MeasureTheory Filter
open scoped ContDiff Topology

private abbrev R2 := Fin 2 → ℝ
private abbrev MI2 := Fin 2 → ℕ

private def α0 : MI2 := 0
private def α1 : MI2 := Pi.single 0 1
private def α2 : MI2 := Pi.single 1 1

private def eulerS : Finset MI2 := {α0, α1, α2}

private def eulerA (α : MI2) (x : R2) : ℝ :=
  if α = α1 then x 0 else if α = α2 then x 1 else if α = α0 then -1 else 0

private lemma α0_ne_α1 : α0 ≠ α1 := by
  intro h; have := congr_fun h 0; simp [α0, α1] at this

private lemma α0_ne_α2 : α0 ≠ α2 := by
  intro h; have := congr_fun h 1; simp [α0, α2] at this

private lemma α1_ne_α2 : α1 ≠ α2 := by
  intro h; have := congr_fun h 0; simp [α1, α2] at this

private lemma multiOrder_α0 : multiOrder α0 = 0 := by
  simp [multiOrder, α0]

private lemma multiOrder_α1 : multiOrder α1 = 1 := by
  simp [multiOrder, α1]

private lemma multiOrder_α2 : multiOrder α2 = 1 := by
  simp [multiOrder, α2]

private lemma multiPartial_α0 (f : R2 → ℝ) : multiPartial α0 f = f := by
  simp [multiPartial, List.finRange, α0]

private lemma multiPartial_α1 (f : R2 → ℝ) : multiPartial α1 f = partialDeriv 0 f := by
  simp [multiPartial, List.finRange, α1]

private lemma multiPartial_α2 (f : R2 → ℝ) : multiPartial α2 f = partialDeriv 1 f := by
  simp [multiPartial, List.finRange, α2]

private lemma multiOrder_le_one_cases {β : MI2} (hβ : multiOrder β ≤ 1) :
    β = α0 ∨ β = α1 ∨ β = α2 := by
  rw [multiOrder, Fin.sum_univ_two] at hβ
  have h0 := Nat.le_of_add_right_le hβ
  have h1 := Nat.le_of_add_left_le hβ
  by_cases hb0 : β 0 = 0
  · by_cases hb1 : β 1 = 0
    · left; ext i; fin_cases i <;> simp [α0, hb0, hb1]
    · right; right
      have hb1' : β 1 = 1 := by omega
      ext i; fin_cases i <;> simp [α2, hb0, hb1']
  · right; left
    have hb0' : β 0 = 1 := by omega
    have hb1' : β 1 = 0 := by omega
    ext i; fin_cases i <;> simp [α1, hb0', hb1']

private lemma eulerA_smooth : ∀ α ∈ eulerS, ContDiffOn ℝ ∞ (eulerA α) Set.univ := by
  intro α hα
  simp only [eulerS, Finset.mem_insert, Finset.mem_singleton] at hα
  rcases hα with rfl | rfl | rfl
  · have : eulerA α0 = fun _ => (-1 : ℝ) := by
      funext x; simp [eulerA, α0_ne_α1, α0_ne_α2]
    rw [this]; exact contDiff_const.contDiffOn
  · have : eulerA α1 = fun x : R2 => x 0 := by
      funext x; simp [eulerA]
    rw [this]; exact (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffOn
  · have : eulerA α2 = fun x : R2 => x 1 := by
      funext x; simp [eulerA, α1_ne_α2.symm]
    rw [this]; exact (contDiff_apply ℝ ℝ (1 : Fin 2)).contDiffOn

private lemma applyPDO_euler (v : R2 → ℝ) (x : R2) :
    applyPDO eulerS eulerA v x =
      x 0 * partialDeriv 0 v x + x 1 * partialDeriv 1 v x - v x := by
  unfold applyPDO eulerS
  rw [Finset.sum_insert (by simp [α0_ne_α1, α0_ne_α2]),
    Finset.sum_insert (by simp [α1_ne_α2]), Finset.sum_singleton]
  rw [multiPartial_α0, multiPartial_α1, multiPartial_α2]
  simp only [eulerA, α0_ne_α1, α0_ne_α2, α1_ne_α2.symm, ↓reduceIte]
  ring

private lemma applyPDOTranspose_euler (φ : R2 → ℝ) (x : R2) :
    applyPDOTranspose eulerS eulerA φ x =
      -partialDeriv 0 (fun y => y 0 * φ y) x - partialDeriv 1 (fun y => y 1 * φ y) x - φ x := by
  unfold applyPDOTranspose eulerS
  rw [Finset.sum_insert (by simp [α0_ne_α1, α0_ne_α2]),
    Finset.sum_insert (by simp [α1_ne_α2]), Finset.sum_singleton]
  rw [multiOrder_α0, multiOrder_α1, multiOrder_α2,
    multiPartial_α0, multiPartial_α1, multiPartial_α2]
  have h0 : eulerA α0 = fun _ => (-1 : ℝ) := by
    funext y; simp [eulerA, α0_ne_α1, α0_ne_α2]
  have h1 : eulerA α1 = fun y : R2 => y 0 := by
    funext y; simp [eulerA]
  have h2 : eulerA α2 = fun y : R2 => y 1 := by
    funext y; simp [eulerA, α1_ne_α2.symm]
  rw [h0, h1, h2]
  ring

-- The radial solution `u(x) = √(x₀² + x₁²)` and its smooth regularizations `uEps ε`.
private noncomputable def uRad (x : R2) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def uEps (ε : ℝ) (x : R2) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2)

private noncomputable def eulerD (β : MI2) (x : R2) : ℝ :=
  if β = α0 then uRad x
  else if β = α1 then x 0 / uRad x
  else if β = α2 then x 1 / uRad x
  else 0

private lemma continuous_uRad : Continuous uRad :=
  Real.continuous_sqrt.comp
    (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2))

private lemma uRad_nonneg (x : R2) : 0 ≤ uRad x := Real.sqrt_nonneg _

private lemma uEps_pos {ε : ℝ} (hε : 0 < ε) (x : R2) : 0 < uEps ε x :=
  Real.sqrt_pos.mpr (by positivity)

private lemma abs_coord_le_uRad (i : Fin 2) (x : R2) : |x i| ≤ uRad x := by
  unfold uRad
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> dsimp <;> nlinarith

private lemma abs_coord_div_uRad_le_one (i : Fin 2) (x : R2) : |x i / uRad x| ≤ 1 := by
  by_cases h0 : uRad x = 0
  · simp [h0]
  · have hpos : 0 < uRad x := lt_of_le_of_ne (uRad_nonneg x) (Ne.symm h0)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_coord_le_uRad i x

private lemma abs_coord_div_uEps_le_one {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : R2) :
    |x i / uEps ε x| ≤ 1 := by
  have hpos := uEps_pos hε x
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  unfold uEps
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> dsimp <;> nlinarith

private lemma hasDerivAt_uEps_zero {ε : ℝ} (hε : 0 < ε) (x : R2) :
    HasDerivAt (fun t : ℝ => uEps ε (Function.update x 0 t)) (x 0 / uEps ε x) (x 0) := by
  have hfun : (fun t : ℝ => uEps ε (Function.update x 0 t)) =
      (fun t : ℝ => Real.sqrt (t ^ 2 + x 1 ^ 2 + ε ^ 2)) := by
    funext t; simp [uEps]
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ => t ^ 2 + x 1 ^ 2 + ε ^ 2) (2 * x 0) (x 0) := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 0) (x 0) := by
      simpa using (hasDerivAt_pow 2 (x 0))
    simpa using (hsq.add_const (x 1 ^ 2)).add_const (ε ^ 2)
  have hne : x 0 ^ 2 + x 1 ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hne).comp (x 0) hinner
  have hval : 1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2)) * (2 * x 0) = x 0 / uEps ε x := by
    unfold uEps
    have hsq_pos : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2) ≠ 0 := (uEps_pos hε x).ne'
    field_simp [hsq_pos]
  rwa [hval] at hsqrt

private lemma hasDerivAt_uEps_one {ε : ℝ} (hε : 0 < ε) (x : R2) :
    HasDerivAt (fun t : ℝ => uEps ε (Function.update x 1 t)) (x 1 / uEps ε x) (x 1) := by
  have hfun : (fun t : ℝ => uEps ε (Function.update x 1 t)) =
      (fun t : ℝ => Real.sqrt (x 0 ^ 2 + t ^ 2 + ε ^ 2)) := by
    funext t; simp [uEps]
  rw [hfun]
  have hinner : HasDerivAt (fun t : ℝ => x 0 ^ 2 + t ^ 2 + ε ^ 2) (2 * x 1) (x 1) := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 1) (x 1) := by
      simpa using (hasDerivAt_pow 2 (x 1))
    simpa using (hsq.const_add (x 0 ^ 2)).add_const (ε ^ 2)
  have hne : x 0 ^ 2 + x 1 ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hsqrt := (Real.hasDerivAt_sqrt hne).comp (x 1) hinner
  have hval : 1 / (2 * Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2)) * (2 * x 1) = x 1 / uEps ε x := by
    unfold uEps
    have hsq_pos : Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + ε ^ 2) ≠ 0 := (uEps_pos hε x).ne'
    field_simp [hsq_pos]
  rwa [hval] at hsqrt

private lemma partialDeriv_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : R2) :
    partialDeriv i (uEps ε) x = x i / uEps ε x := by
  fin_cases i
  · exact (hasDerivAt_uEps_zero hε x).deriv
  · exact (hasDerivAt_uEps_one hε x).deriv

private lemma continuous_uEps (ε : ℝ) : Continuous (uEps ε) :=
  Real.continuous_sqrt.comp
    ((((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)).add continuous_const)

private lemma continuous_partialDeriv_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) :
    Continuous (partialDeriv i (uEps ε)) := by
  have : partialDeriv i (uEps ε) = fun x => x i / uEps ε x := by
    funext x; exact partialDeriv_uEps hε i x
  rw [this]
  exact (continuous_apply i).div (continuous_uEps ε) (fun x => (uEps_pos hε x).ne')

-- 1D integration by parts for `C^1` function against compactly supported `C^1` function.
private lemma ibp_1d {g ψ g' ψ' : ℝ → ℝ}
    (hg : ∀ t, HasDerivAt g (g' t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hg'_cont : Continuous g') (hψ'_cont : Continuous ψ')
    (hsupp : HasCompactSupport ψ) :
    ∫ t : ℝ, g t * ψ' t = - ∫ t : ℝ, g' t * ψ t := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr (fun t => (hg t).continuousAt)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr (fun t => (hψ t).continuousAt)
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hψ_zero : ∀ t : ℝ, M < |t| → ψ t = 0 := by
    intro t ht
    by_contra hne
    have hmem : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport ψ hne)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    linarith [le_max_left R 1]
  have hψ'_zero : ∀ t : ℝ, M + 1 < |t| → ψ' t = 0 := by
    intro t ht
    have hev : ψ =ᶠ[nhds t] 0 := by
      refine Filter.eventually_iff_exists_mem.mpr ⟨{s : ℝ | M < |s|}, ?_, fun s hs => hψ_zero s hs⟩
      exact (isOpen_lt continuous_const continuous_abs).mem_nhds (show M < |t| by linarith)
    have h0 : HasDerivAt ψ 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    exact (hψ t).unique h0
  let B : ℝ := M + 2
  have hsupp_gψ' : Function.support (fun t => g t * ψ' t) ⊆ Set.Ioc (-B) B := by
    intro t ht
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
    have hle : |t| ≤ M + 1 := by
      by_contra hgt; push Not at hgt; exact ht.2 (hψ'_zero t hgt)
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hsupp_g'ψ : Function.support (fun t => g' t * ψ t) ⊆ Set.Ioc (-B) B := by
    intro t ht
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at ht
    have hle : |t| ≤ M := by
      by_contra hgt; push Not at hgt; exact ht.2 (hψ_zero t hgt)
    rw [abs_le] at hle
    exact ⟨by linarith, by linarith⟩
  have hint1 : ∫ t : ℝ, g t * ψ' t = ∫ t in (-B)..B, g t * ψ' t := by
    rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B),
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    by_contra hne
    exact ht (hsupp_gψ' hne)
  have hint2 : ∫ t : ℝ, g' t * ψ t = ∫ t in (-B)..B, g' t * ψ t := by
    rw [intervalIntegral.integral_of_le (by linarith : -B ≤ B),
      ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    by_contra hne
    exact ht (hsupp_g'ψ hne)
  rw [hint1, hint2]
  have hprod_deriv : ∀ t ∈ Set.uIcc (-B) B,
      HasDerivAt (fun s => g s * ψ s) (g' t * ψ t + g t * ψ' t) t :=
    fun t _ => (hg t).mul (hψ t)
  have hi_a : IntervalIntegrable (fun t : ℝ => g' t * ψ t) volume (-B) B :=
    (hg'_cont.mul hψ_cont).intervalIntegrable (-B) B
  have hi_b : IntervalIntegrable (fun t : ℝ => g t * ψ' t) volume (-B) B :=
    (hg_cont.mul hψ'_cont).intervalIntegrable (-B) B
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hi_a.add hi_b)
  have hψB : ψ B = 0 := hψ_zero B (by rw [abs_of_pos (by linarith : 0 < B)]; linarith)
  have hψnB : ψ (-B) = 0 := hψ_zero (-B) (by rw [abs_neg, abs_of_pos (by linarith : 0 < B)]; linarith)
  rw [hψB, hψnB, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hi_a hi_b] at hftc
  linarith

-- Auxiliary: smooth compactly supported functions have smooth partial derivatives.
private lemma hasDerivAt_coord_of_contDiff {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 2) (x : R2) :
    HasDerivAt (fun t : ℝ => ψ (Function.update x i t)) (partialDeriv i ψ x) (x i) := by
  have hdiff : DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x i t)) (x i) := by
    have hupd : ContDiff ℝ ∞ (fun t : ℝ => Function.update x i t) := by
      rw [contDiff_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self]
        exact contDiff_id
      · simpa [Function.update_of_ne hji] using (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ => x j))
    exact ((hψ.comp hupd).differentiable (by simp)).differentiableAt
  exact hdiff.hasDerivAt

private lemma continuous_partialDeriv_of_contDiff {ψ : R2 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin 2) : Continuous (partialDeriv i ψ) := by
  have heq : partialDeriv i ψ = fun x : R2 => fderiv ℝ ψ x (Pi.single i 1) := by
    funext x
    have hupd : HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hji : j = i
      · subst hji
        simpa [Function.update_self] using hasDerivAt_id' (x j)
      · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (x i) (x j)
    have hfx : HasFDerivAt ψ (fderiv ℝ ψ x) (Function.update x i (x i)) := by
      rw [Function.update_eq_self]
      exact (hψ.differentiable (by simp) x).hasFDerivAt
    have hcomp := hfx.comp_hasDerivAt (x i) hupd
    have hsame : (fun t => ψ (Function.update x i t)) = ψ ∘ (fun t => Function.update x i t) := rfl
    rw [partialDeriv, hsame]
    exact hcomp.deriv
  rw [heq]
  exact ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma hasCompactSupport_partialDeriv {ψ : R2 → ℝ} (hψ : HasCompactSupport ψ)
    (i : Fin 2) : HasCompactSupport (partialDeriv i ψ) := by
  refine HasCompactSupport.of_support_subset_isCompact hψ.isCompact ?_
  intro x hx
  by_contra hnot
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have hupd_cont : Continuous (fun t : ℝ => Function.update x i t) := by
    rw [continuous_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self]
      exact continuous_id
    · simpa [Function.update_of_ne hji] using continuous_const
  have hmem_nhds : (fun t : ℝ => Function.update x i t) ⁻¹' (tsupport ψ)ᶜ ∈ nhds (x i) := by
    refine (hopen.preimage hupd_cont).mem_nhds ?_
    simpa [Function.update_eq_self] using hnot
  have hev : (fun t : ℝ => ψ (Function.update x i t)) =ᶠ[nhds (x i)] 0 := by
    filter_upwards [hmem_nhds] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  have h0 : partialDeriv i ψ x = 0 := by
    unfold partialDeriv
    rw [hev.deriv_eq]
    simp
  exact hx h0

private lemma hasCompactSupport_slice {ψ : R2 → ℝ} (hψ : HasCompactSupport ψ)
    (i : Fin 2) (x : R2) : HasCompactSupport (fun t : ℝ => ψ (Function.update x i t)) := by
  obtain ⟨R, hR⟩ := hψ.isBounded.subset_closedBall (0 : R2)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) ?_
  intro t ht
  have hmem : Function.update x i t ∈ Metric.closedBall (0 : R2) R := hR (subset_tsupport ψ ht)
  rw [Metric.mem_closedBall, dist_zero_right] at hmem ⊢
  have hcoord : ‖(Function.update x i t) i‖ ≤ ‖Function.update x i t‖ := norm_le_pi_norm _ i
  simpa using le_trans hcoord hmem

-- 2D integration by parts for `uEps ε` against any `ψ ∈ C_c^∞(ℝ²)`.
private lemma ibp_uEps {ε : ℝ} (hε : 0 < ε) (i : Fin 2) {ψ : R2 → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x : R2, uEps ε x * partialDeriv i ψ x = - ∫ x : R2, partialDeriv i (uEps ε) x * ψ x := by
  have h1_int : Integrable (fun x : R2 => uEps ε x * partialDeriv i ψ x) volume :=
    ((continuous_uEps ε).mul (continuous_partialDeriv_of_contDiff hψ_smooth i)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hψ_supp i).mul_left
  have h2_int : Integrable (fun x : R2 => partialDeriv i (uEps ε) x * ψ x) volume :=
    ((continuous_partialDeriv_uEps hε i).mul (hψ_smooth.continuous)).integrable_of_hasCompactSupport
      hψ_supp.mul_left
  let e : R2 ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have he_symm_mp : MeasurePreserving e.symm volume volume := hmp.symm
  have h1_eq : (∫ x : R2, uEps ε x * partialDeriv i ψ x) =
      ∫ p : ℝ × ℝ, uEps ε (e.symm p) * partialDeriv i ψ (e.symm p) :=
    (he_symm_mp.integral_comp' (fun x : R2 => uEps ε x * partialDeriv i ψ x)).symm
  have h2_eq : (∫ x : R2, partialDeriv i (uEps ε) x * ψ x) =
      ∫ p : ℝ × ℝ, partialDeriv i (uEps ε) (e.symm p) * ψ (e.symm p) :=
    (he_symm_mp.integral_comp' (fun x : R2 => partialDeriv i (uEps ε) x * ψ x)).symm
  have h1_prod_int : Integrable (fun p : ℝ × ℝ => uEps ε (e.symm p) * partialDeriv i ψ (e.symm p))
      (volume.prod volume) := (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr h1_int
  have h2_prod_int : Integrable (fun p : ℝ × ℝ => partialDeriv i (uEps ε) (e.symm p) * ψ (e.symm p))
      (volume.prod volume) := (he_symm_mp.integrable_comp_emb e.symm.measurableEmbedding).mpr h2_int
  rw [h1_eq, h2_eq]
  change (∫ p : ℝ × ℝ, uEps ε (e.symm p) * partialDeriv i ψ (e.symm p) ∂(volume.prod volume)) =
      - ∫ p : ℝ × ℝ, partialDeriv i (uEps ε) (e.symm p) * ψ (e.symm p) ∂(volume.prod volume)
  fin_cases i
  · rw [integral_prod_symm _ h1_prod_int, integral_prod_symm _ h2_prod_int, ← integral_neg]
    congr 1; funext y
    let x0 : R2 := ![0, y]
    have hupd : ∀ t : ℝ, e.symm (t, y) = Function.update x0 0 t := by
      intro t; ext j; fin_cases j <;> simp [e, x0]
    simp_rw [hupd]
    have h_ibp := ibp_1d
      (g := fun t => uEps ε (Function.update x0 0 t))
      (ψ := fun t => ψ (Function.update x0 0 t))
      (g' := fun t => partialDeriv 0 (uEps ε) (Function.update x0 0 t))
      (ψ' := fun t => partialDeriv 0 ψ (Function.update x0 0 t))
      (fun t => by
        rw [partialDeriv_uEps hε 0]
        simpa [Function.update_idem] using hasDerivAt_uEps_zero hε (Function.update x0 0 t))
      (fun t => by
        simpa [Function.update_idem] using hasDerivAt_coord_of_contDiff hψ_smooth 0 (Function.update x0 0 t))
      ((continuous_partialDeriv_uEps hε 0).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_id
        · simpa using continuous_const))
      ((continuous_partialDeriv_of_contDiff hψ_smooth 0).comp (continuous_pi fun j => by
        fin_cases j
        · exact continuous_id
        · simpa using continuous_const))
      (hasCompactSupport_slice hψ_supp 0 x0)
    exact h_ibp
  · rw [integral_prod _ h1_prod_int, integral_prod _ h2_prod_int, ← integral_neg]
    congr 1; funext x
    let x0 : R2 := ![x, 0]
    have hupd : ∀ t : ℝ, e.symm (x, t) = Function.update x0 1 t := by
      intro t; ext j; fin_cases j <;> simp [e, x0]
    simp_rw [hupd]
    have h_ibp := ibp_1d
      (g := fun t => uEps ε (Function.update x0 1 t))
      (ψ := fun t => ψ (Function.update x0 1 t))
      (g' := fun t => partialDeriv 1 (uEps ε) (Function.update x0 1 t))
      (ψ' := fun t => partialDeriv 1 ψ (Function.update x0 1 t))
      (fun t => by
        rw [partialDeriv_uEps hε 1]
        simpa [Function.update_idem] using hasDerivAt_uEps_one hε (Function.update x0 1 t))
      (fun t => by
        simpa [Function.update_idem] using hasDerivAt_coord_of_contDiff hψ_smooth 1 (Function.update x0 1 t))
      ((continuous_partialDeriv_uEps hε 1).comp (continuous_pi fun j => by
        fin_cases j
        · simpa using continuous_const
        · exact continuous_id))
      ((continuous_partialDeriv_of_contDiff hψ_smooth 1).comp (continuous_pi fun j => by
        fin_cases j
        · simpa using continuous_const
        · exact continuous_id))
      (hasCompactSupport_slice hψ_supp 1 x0)
    exact h_ibp

-- Dominated convergence: pass `ε_m = 1 / (m + 1) → 0` in `ibp_uEps`.
private lemma epsSeq_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

private lemma tendsto_uEps_uRad (x : R2) :
    Tendsto (fun m : ℕ => uEps (1 / ((m : ℝ) + 1)) x) atTop (nhds (uRad x)) := by
  unfold uEps uRad
  have h0 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) ^ 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using h1.pow 2
  have hsum : Tendsto (fun m : ℕ => x 0 ^ 2 + x 1 ^ 2 + (1 / ((m : ℝ) + 1)) ^ 2)
      atTop (nhds (x 0 ^ 2 + x 1 ^ 2)) := by
    simpa using tendsto_const_nhds.add h0
  exact (Real.continuous_sqrt.tendsto _).comp hsum

private lemma uEps_le_uRad_add_one (m : ℕ) (x : R2) :
    uEps (1 / ((m : ℝ) + 1)) x ≤ uRad x + 1 := by
  unfold uEps uRad
  have heps : (1 / ((m : ℝ) + 1)) ^ 2 ≤ 1 := by
    have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    nlinarith [epsSeq_pos m]
  have hnonneg : 0 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)]

private lemma ibp_uRad (i : Fin 2) {ψ : R2 → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x : R2, uRad x * partialDeriv i ψ x = - ∫ x : R2, (x i / uRad x) * ψ x := by
  have hLHS : Tendsto
      (fun m : ℕ => ∫ x : R2, uEps (1 / ((m : ℝ) + 1)) x * partialDeriv i ψ x)
      atTop (nhds (∫ x : R2, uRad x * partialDeriv i ψ x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : R2 => (uRad x + 1) * |partialDeriv i ψ x|) ?_ ?_ ?_ ?_
    · intro m
      exact ((continuous_uEps _).mul (continuous_partialDeriv_of_contDiff hψ_smooth i)).aestronglyMeasurable
    · exact ((continuous_uRad.add continuous_const).mul
        (continuous_partialDeriv_of_contDiff hψ_smooth i).abs).integrable_of_hasCompactSupport
        ((hasCompactSupport_partialDeriv hψ_supp i).comp_left abs_zero).mul_left
    · intro m
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (uEps_pos (epsSeq_pos m) x)]
      exact mul_le_mul_of_nonneg_right (uEps_le_uRad_add_one m x) (abs_nonneg _)
    · refine Filter.Eventually.of_forall (fun x => (tendsto_uEps_uRad x).mul_const _)
  have hRHS : Tendsto
      (fun m : ℕ => ∫ x : R2, partialDeriv i (uEps (1 / ((m : ℝ) + 1))) x * ψ x)
      atTop (nhds (∫ x : R2, (x i / uRad x) * ψ x)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x : R2 => |ψ x|) ?_ ?_ ?_ ?_
    · intro m
      exact ((continuous_partialDeriv_uEps (epsSeq_pos m) i).mul
        hψ_smooth.continuous).aestronglyMeasurable
    · exact hψ_smooth.continuous.abs.integrable_of_hasCompactSupport (hψ_supp.comp_left abs_zero)
    · intro m
      refine Filter.Eventually.of_forall (fun x => ?_)
      rw [partialDeriv_uEps (epsSeq_pos m) i, Real.norm_eq_abs, abs_mul]
      calc |x i / uEps (1 / ((m : ℝ) + 1)) x| * |ψ x|
          ≤ 1 * |ψ x| := mul_le_mul_of_nonneg_right
            (abs_coord_div_uEps_le_one (epsSeq_pos m) i x) (abs_nonneg _)
        _ = |ψ x| := one_mul _
    · refine Filter.Eventually.of_forall (fun x => ?_)
      simp_rw [partialDeriv_uEps (epsSeq_pos _) i]
      by_cases hx : x i = 0
      · simp [hx]
      · have hu_ne : uRad x ≠ 0 := by
          intro h0
          have := abs_coord_le_uRad i x
          rw [h0] at this
          exact hx (abs_eq_zero.mp (le_antisymm this (abs_nonneg _)))
        exact ((tendsto_const_nhds.div (tendsto_uEps_uRad x) hu_ne)).mul_const _
  have heq : ∀ m : ℕ,
      (∫ x : R2, uEps (1 / ((m : ℝ) + 1)) x * partialDeriv i ψ x) =
      - ∫ x : R2, partialDeriv i (uEps (1 / ((m : ℝ) + 1))) x * ψ x :=
    fun m => ibp_uEps (epsSeq_pos m) i hψ_smooth hψ_supp
  have hRHS' : Tendsto
      (fun m : ℕ => ∫ x : R2, uEps (1 / ((m : ℝ) + 1)) x * partialDeriv i ψ x)
      atTop (nhds (- ∫ x : R2, (x i / uRad x) * ψ x)) := by
    have hneg := hRHS.neg
    have hfun : (fun m : ℕ => - ∫ x : R2, partialDeriv i (uEps (1 / ((m : ℝ) + 1))) x * ψ x) =
        fun m : ℕ => ∫ x : R2, uEps (1 / ((m : ℝ) + 1)) x * partialDeriv i ψ x := by
      funext m; exact (heq m).symm
    rwa [hfun] at hneg
  exact tendsto_nhds_unique hLHS hRHS'

-- Verify `uRad ∈ W^{1,2}_loc(ℝ²)` with weak derivatives `eulerD`.
private lemma isWkpLoc_uRad : IsWkpLoc Set.univ 1 2 uRad eulerD := by
  refine ⟨by funext x; simp [eulerD, α0], ?_⟩
  intro β hβ
  rcases multiOrder_le_one_cases hβ with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · intro K hK _
      have hcont : Continuous (fun x : R2 => |eulerD α0 x| ^ (2 : ℝ)) := by
        have heq : (fun x : R2 => |eulerD α0 x| ^ (2 : ℝ)) = fun x => uRad x ^ 2 := by
          funext x
          simp only [eulerD, ↓reduceIte, abs_of_nonneg (uRad_nonneg x)]
          exact Real.rpow_two (uRad x)
        rw [heq]; exact continuous_uRad.pow 2
      exact hcont.continuousOn.integrableOn_compact hK
    · intro φ _
      rw [multiOrder_α0, multiPartial_α0]
      simp [eulerD]
  · refine ⟨?_, ?_⟩
    · intro K hK _
      have heq : (fun x : R2 => |eulerD α1 x| ^ (2 : ℝ)) = fun x => (x 0 / uRad x) ^ 2 := by
        funext x
        simp only [eulerD, α0_ne_α1.symm, ↓reduceIte]
        rw [Real.rpow_two, sq_abs]
      rw [heq]
      have hmeas : AEStronglyMeasurable (fun x : R2 => (x 0 / uRad x) ^ 2) (volume.restrict K) :=
        (((measurable_pi_apply 0).div continuous_uRad.measurable).pow_const 2).aestronglyMeasurable
      have hbound : ∀ x : R2, ‖(x 0 / uRad x) ^ 2‖ ≤ (1 : ℝ) := by
        intro x
        rw [Real.norm_eq_abs, abs_pow]
        have h1 := abs_coord_div_uRad_le_one 0 x
        nlinarith [abs_nonneg (x 0 / uRad x)]
      exact (integrableOn_const (hs := hK.measure_lt_top.ne)).mono' hmeas
        (Filter.Eventually.of_forall hbound)
    · intro φ ⟨hφ_smooth, hφ_supp, _⟩
      rw [multiOrder_α1, multiPartial_α1]
      have hD : (fun x : R2 => eulerD α1 x * φ x) = fun x => (x 0 / uRad x) * φ x := by
        funext x; simp [eulerD, α0_ne_α1.symm]
      rw [hD, pow_one, neg_one_mul]
      exact ibp_uRad 0 hφ_smooth hφ_supp
  · refine ⟨?_, ?_⟩
    · intro K hK _
      have heq : (fun x : R2 => |eulerD α2 x| ^ (2 : ℝ)) = fun x => (x 1 / uRad x) ^ 2 := by
        funext x
        simp only [eulerD, α0_ne_α2.symm, α1_ne_α2.symm, ↓reduceIte]
        rw [Real.rpow_two, sq_abs]
      rw [heq]
      have hmeas : AEStronglyMeasurable (fun x : R2 => (x 1 / uRad x) ^ 2) (volume.restrict K) :=
        (((measurable_pi_apply 1).div continuous_uRad.measurable).pow_const 2).aestronglyMeasurable
      have hbound : ∀ x : R2, ‖(x 1 / uRad x) ^ 2‖ ≤ (1 : ℝ) := by
        intro x
        rw [Real.norm_eq_abs, abs_pow]
        have h1 := abs_coord_div_uRad_le_one 1 x
        nlinarith [abs_nonneg (x 1 / uRad x)]
      exact (integrableOn_const (hs := hK.measure_lt_top.ne)).mono' hmeas
        (Filter.Eventually.of_forall hbound)
    · intro φ ⟨hφ_smooth, hφ_supp, _⟩
      rw [multiOrder_α2, multiPartial_α2]
      have hD : (fun x : R2 => eulerD α2 x * φ x) = fun x => (x 1 / uRad x) * φ x := by
        funext x; simp [eulerD, α0_ne_α2.symm, α1_ne_α2.symm]
      rw [hD, pow_one, neg_one_mul]
      exact ibp_uRad 1 hφ_smooth hφ_supp

-- Verify `L uRad = 0` in the sense of distributions on `ℝ²`.
private lemma dist_euler_uRad (φ : R2 → ℝ) (hφ : IsTestFun Set.univ φ) :
    ∫ x : R2, uRad x * applyPDOTranspose eulerS eulerA φ x = 0 := by
  rcases hφ with ⟨hφ_smooth, hφ_supp, _⟩
  let ψ0 : R2 → ℝ := fun y => y 0 * φ y
  let ψ1 : R2 → ℝ := fun y => y 1 * φ y
  have hψ0_smooth : ContDiff ℝ ∞ ψ0 := (contDiff_apply ℝ ℝ (0 : Fin 2)).mul hφ_smooth
  have hψ1_smooth : ContDiff ℝ ∞ ψ1 := (contDiff_apply ℝ ℝ (1 : Fin 2)).mul hφ_smooth
  have hψ0_supp : HasCompactSupport ψ0 := hφ_supp.mul_left
  have hψ1_supp : HasCompactSupport ψ1 := hφ_supp.mul_left
  have hI0 : Integrable (fun x : R2 => uRad x * partialDeriv 0 ψ0 x) volume :=
    (continuous_uRad.mul (continuous_partialDeriv_of_contDiff hψ0_smooth 0)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hψ0_supp 0).mul_left
  have hI1 : Integrable (fun x : R2 => uRad x * partialDeriv 1 ψ1 x) volume :=
    (continuous_uRad.mul (continuous_partialDeriv_of_contDiff hψ1_smooth 1)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hψ1_supp 1).mul_left
  have hI2 : Integrable (fun x : R2 => uRad x * φ x) volume :=
    (continuous_uRad.mul hφ_smooth.continuous).integrable_of_hasCompactSupport hφ_supp.mul_left
  have hsplit : (fun x : R2 => uRad x * applyPDOTranspose eulerS eulerA φ x) =
      fun x => -(uRad x * partialDeriv 0 ψ0 x) - (uRad x * partialDeriv 1 ψ1 x) - (uRad x * φ x) := by
    funext x
    rw [applyPDOTranspose_euler]
    dsimp only [ψ0, ψ1]
    ring
  have hI0_neg : Integrable (fun x : R2 => -(uRad x * partialDeriv 0 ψ0 x)) volume := hI0.neg
  have hI01 : Integrable
      (fun x : R2 => -(uRad x * partialDeriv 0 ψ0 x) - (uRad x * partialDeriv 1 ψ1 x)) volume :=
    hI0_neg.sub hI1
  rw [hsplit, integral_sub hI01 hI2, integral_sub hI0_neg hI1, integral_neg]
  rw [ibp_uRad 0 hψ0_smooth hψ0_supp, ibp_uRad 1 hψ1_smooth hψ1_supp]
  have hJ0 : Integrable (fun x : R2 => (x 0 / uRad x) * ψ0 x) volume := by
    refine (hφ_smooth.continuous.abs.mul (continuous_apply 0).abs).integrable_of_hasCompactSupport
      (hφ_supp.comp_left abs_zero).mul_right |>.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (((measurable_pi_apply 0).div continuous_uRad.measurable).mul
        hψ0_smooth.continuous.measurable).aestronglyMeasurable
    · dsimp only [ψ0]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |x 0 / uRad x| * (|x 0| * |φ x|)
          ≤ 1 * (|x 0| * |φ x|) := mul_le_mul_of_nonneg_right
            (abs_coord_div_uRad_le_one 0 x) (by positivity)
        _ = |φ x| * |x 0| := by ring
  have hJ1 : Integrable (fun x : R2 => (x 1 / uRad x) * ψ1 x) volume := by
    refine (hφ_smooth.continuous.abs.mul (continuous_apply 1).abs).integrable_of_hasCompactSupport
      (hφ_supp.comp_left abs_zero).mul_right |>.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (((measurable_pi_apply 1).div continuous_uRad.measurable).mul
        hψ1_smooth.continuous.measurable).aestronglyMeasurable
    · dsimp only [ψ1]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |x 1 / uRad x| * (|x 1| * |φ x|)
          ≤ 1 * (|x 1| * |φ x|) := mul_le_mul_of_nonneg_right
            (abs_coord_div_uRad_le_one 1 x) (by positivity)
        _ = |φ x| * |x 1| := by ring
  have hadd : (∫ x : R2, (x 0 / uRad x) * ψ0 x) + (∫ x : R2, (x 1 / uRad x) * ψ1 x) =
      ∫ x : R2, uRad x * φ x := by
    rw [← integral_add hJ0 hJ1]
    congr 1; funext x
    dsimp only [ψ0, ψ1]
    by_cases h0 : uRad x = 0
    · have hx0 : x 0 = 0 := by
        have := abs_coord_le_uRad 0 x; rw [h0] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      have hx1 : x 1 = 0 := by
        have := abs_coord_le_uRad 1 x; rw [h0] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      simp [h0, hx0, hx1]
    · have hsq : x 0 ^ 2 + x 1 ^ 2 = uRad x ^ 2 :=
        (Real.sq_sqrt (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)).symm
      field_simp [h0]
      rw [← hsq]
      ring
  linarith

-- Every smooth solution `v` of `L v = 0` on `ℝ²` is linear, hence ODD (`v (-x) = -v x`).
private lemma smooth_euler_odd {v : R2 → ℝ} (hv_smooth : ContDiff ℝ ∞ v)
    (hv_pde : ∀ x : R2, applyPDO eulerS eulerA v x = 0) :
    ∀ x : R2, v (-x) = -v x := by
  have hv_diff : Differentiable ℝ v := hv_smooth.differentiable (by simp)
  have hv0 : v 0 = 0 := by
    have h0 := hv_pde 0
    rw [applyPDO_euler] at h0
    simp at h0
    linarith
  have hv_lin : ∀ x : R2, v x = fderiv ℝ v 0 x := by
    intro x
    have hrad : ∀ t : ℝ, HasDerivAt (fun s : ℝ => v (s • x))
        (x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) t := by
      intro t
      have hline : HasDerivAt (fun s : ℝ => s • x) x t := by
        simpa using (hasDerivAt_id t).smul_const x
      have hcomp := (hv_diff (t • x)).hasFDerivAt.comp_hasDerivAt t hline
      have hdecomp : x = x 0 • Pi.single (0 : Fin 2) (1 : ℝ) + x 1 • Pi.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp
      have hpd : ∀ i : Fin 2, partialDeriv i v (t • x) = fderiv ℝ v (t • x) (Pi.single i 1) := by
        intro i
        have hupd : HasDerivAt (fun s : ℝ => Function.update (t • x) i s)
            (Pi.single i (1 : ℝ)) ((t • x) i) := by
          rw [hasDerivAt_pi]
          intro j
          by_cases hji : j = i
          · subst hji
            simpa [Function.update_self] using hasDerivAt_id' ((t • x) j)
          · simpa [Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
              hasDerivAt_const ((t • x) i) ((t • x) j)
        have hfv : HasFDerivAt v (fderiv ℝ v (t • x)) (Function.update (t • x) i ((t • x) i)) := by
          rw [Function.update_eq_self]
          exact (hv_diff (t • x)).hasFDerivAt
        exact (hfv.comp_hasDerivAt ((t • x) i) hupd).deriv
      have hderiv_val : fderiv ℝ v (t • x) x =
          x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x) := by
        have h := congr_arg (fderiv ℝ v (t • x)) hdecomp
        rw [map_add, map_smul, map_smul, ← hpd 0, ← hpd 1] at h
        simpa [smul_eq_mul] using h
      rw [hderiv_val] at hcomp
      exact hcomp
    have hquot_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun s : ℝ => v (s • x) / s) 0 t := by
      intro t ht
      have htne : t ≠ 0 := ne_of_gt ht
      have hd := (hrad t).div (hasDerivAt_id' t) htne
      have hpde := hv_pde (t • x)
      rw [applyPDO_euler] at hpde
      simp only [Pi.smul_apply, smul_eq_mul] at hpde
      have hval : ((x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) * t -
          v (t • x) * 1) / t ^ 2 = 0 := by
        have hnum : (x 0 * partialDeriv 0 v (t • x) + x 1 * partialDeriv 1 v (t • x)) * t -
            v (t • x) * 1 = 0 := by linarith
        rw [hnum, zero_div]
      rwa [hval] at hd
    have hconst : ∀ t ∈ Set.Ioi (0 : ℝ), v (t • x) / t = v x := by
      intro t ht
      have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr zero_lt_one
      have heq := (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun s hs => (hquot_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [fderivWithin_of_isOpen isOpen_Ioi hs, (hquot_deriv s hs).hasFDerivAt.fderiv]
          simp)
        ht h1
      simpa using heq
    have htend1 : Tendsto (fun t : ℝ => v (t • x) / t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (v x)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hconst t ht).symm
    have htend2 : Tendsto (fun t : ℝ => v (t • x) / t) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (fderiv ℝ v 0 x)) := by
      have hline0 : HasDerivAt (fun s : ℝ => s • x) x 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
      have hfv0 : HasFDerivAt v (fderiv ℝ v 0) ((0 : ℝ) • x) := by
        simpa using (hv_diff 0).hasFDerivAt
      have hcomp0 : HasDerivAt (fun s : ℝ => v (s • x)) (fderiv ℝ v 0 x) 0 :=
        hfv0.comp_hasDerivAt 0 hline0
      have hsl := hcomp0.tendsto_slope_zero_right
      simpa [slope, vsub_eq_sub, hv0, smul_eq_mul, inv_mul_eq_div] using hsl
    exact tendsto_nhds_unique htend1 htend2
  intro x
  rw [hv_lin (-x), hv_lin x, map_neg]

-- Lower bound on `K = [-1, 1]²`: for every odd `v`, `∫ x in K, |v x - uRad x|² ≥ ∫ x in K, uRad x² > 0`.
private def boxK : Set R2 := Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1)

private lemma isCompact_boxK : IsCompact boxK :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

private lemma boxK_neg_preimage : Neg.neg ⁻¹' boxK = boxK := by
  ext x
  simp only [Set.mem_preimage, boxK, Set.mem_univ_pi, Set.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> constructor <;> linarith [(h i).1, (h i).2]

private def subBox : Set R2 := Set.pi Set.univ (fun _ => Set.Icc (1 / 2 : ℝ) 1)

private lemma subBox_subset_boxK : subBox ⊆ boxK := by
  intro x hx i _
  have hi := hx i (Set.mem_univ i)
  exact ⟨by linarith [hi.1], hi.2⟩

private lemma integral_uRad_sq_boxK_pos : 0 < ∫ x in boxK, uRad x ^ 2 := by
  have hu_cont : Continuous (fun x : R2 => uRad x ^ 2) := continuous_uRad.pow 2
  have hu_int : IntegrableOn (fun x : R2 => uRad x ^ 2) boxK volume :=
    hu_cont.continuousOn.integrableOn_compact isCompact_boxK
  have hsub_compact : IsCompact subBox := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hstep1 : ∫ x in subBox, (1 / 2 : ℝ) ≤ ∫ x in subBox, uRad x ^ 2 := by
    refine setIntegral_mono_on (integrableOn_const (hs := hsub_compact.measure_lt_top.ne))
      (hu_cont.continuousOn.integrableOn_compact hsub_compact)
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc) ?_
    intro x hx
    have h0 := hx 0 (Set.mem_univ 0)
    have h1 := hx 1 (Set.mem_univ 1)
    rw [uRad, Real.sq_sqrt (by positivity)]
    nlinarith [h0.1, h1.1]
  have hstep2 : ∫ x in subBox, uRad x ^ 2 ≤ ∫ x in boxK, uRad x ^ 2 :=
    setIntegral_mono_set hu_int (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (Filter.Eventually.of_forall subBox_subset_boxK)
  have hvol_pos : (0 : ℝ) < (volume : Measure R2).real subBox := by
    rw [Measure.real]
    have hvol : (volume : Measure R2) subBox =
        ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) := by
      change Measure.pi (fun _ : Fin 2 => (volume : Measure ℝ)) subBox = _
      rw [subBox, Measure.pi_pi]
      simp only [Real.volume_Icc, Fin.prod_univ_two]
      norm_num
    rw [hvol]
    have hne : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := by
      refine mul_ne_zero ?_ ?_ <;> simp
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    exact ENNReal.toReal_pos hne hlt
  have hconst : ∫ _ in subBox, (1 / 2 : ℝ) = (volume : Measure R2).real subBox * (1 / 2) := by
    rw [setIntegral_const, smul_eq_mul]
  linarith

private lemma odd_l2_lower_bound {v : R2 → ℝ} (hv_cont : Continuous v)
    (hv_odd : ∀ x : R2, v (-x) = -v x) :
    ∫ x in boxK, uRad x ^ 2 ≤ ∫ x in boxK, |v x - uRad x| ^ (2 : ℝ) := by
  have heq_rpow : (fun x : R2 => |v x - uRad x| ^ (2 : ℝ)) = fun x => (v x - uRad x) ^ 2 := by
    funext x
    rw [Real.rpow_two, sq_abs]
  rw [heq_rpow]
  have hneg_mp : MeasurePreserving (fun x : R2 => -x) (volume : Measure R2) volume := by
    have h1 : MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) volume :=
      ⟨measurable_neg, Measure.map_neg_eq_self (volume : Measure ℝ)⟩
    exact MeasureTheory.measurePreserving_pi (fun _ : Fin 2 => (volume : Measure ℝ))
      (fun _ : Fin 2 => (volume : Measure ℝ)) (fun _ : Fin 2 => h1)
  have hneg_eq : (∫ x in boxK, (v x - uRad x) ^ 2) = ∫ x in boxK, (v x + uRad x) ^ 2 := by
    have h := hneg_mp.setIntegral_preimage_emb (Homeomorph.neg R2).measurableEmbedding
      (fun x : R2 => (v x - uRad x) ^ 2) boxK
    rw [boxK_neg_preimage] at h
    rw [← h]
    congr 1; funext x
    have hu_even : uRad (-x) = uRad x := by simp [uRad]
    rw [hv_odd x, hu_even]
    ring
  have hI1 : IntegrableOn (fun x : R2 => (v x - uRad x) ^ 2) boxK volume :=
    ((hv_cont.sub continuous_uRad).pow 2).continuousOn.integrableOn_compact isCompact_boxK
  have hI2 : IntegrableOn (fun x : R2 => (v x + uRad x) ^ 2) boxK volume :=
    ((hv_cont.add continuous_uRad).pow 2).continuousOn.integrableOn_compact isCompact_boxK
  have hIu : IntegrableOn (fun x : R2 => 2 * uRad x ^ 2) boxK volume :=
    (continuous_const.mul (continuous_uRad.pow 2)).continuousOn.integrableOn_compact isCompact_boxK
  have hsum : (∫ x in boxK, (v x - uRad x) ^ 2) + (∫ x in boxK, (v x + uRad x) ^ 2) =
      ∫ x in boxK, ((v x - uRad x) ^ 2 + (v x + uRad x) ^ 2) :=
    (integral_add hI1 hI2).symm
  have hmono : ∫ x in boxK, (2 * uRad x ^ 2) ≤
      ∫ x in boxK, ((v x - uRad x) ^ 2 + (v x + uRad x) ^ 2) := by
    refine setIntegral_mono_on hIu (hI1.add hI2)
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc) (fun x _ => ?_)
    have hid : (v x - uRad x) ^ 2 + (v x + uRad x) ^ 2 = 2 * v x ^ 2 + 2 * uRad x ^ 2 := by ring
    linarith [sq_nonneg (v x)]
  rw [integral_const_mul] at hmono
  linarith

end OMA.P_mo_255707

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_255707.main) := by
  open OMA.S_mo_255707 OMA.P_mo_255707 MeasureTheory Filter in
  open scoped ContDiff in
  intro hmain
  rcases hmain 2 (by norm_num) Set.univ isOpen_univ eulerS eulerA eulerA_smooth
      1 2 (by norm_num) uRad eulerD isWkpLoc_uRad dist_euler_uRad with
    ⟨uSeq, hu_smooth, hu_pde, hu_tendsto⟩
  have htend0 : Tendsto
      (fun j => ∫ x in boxK, |uSeq j x - uRad x| ^ (2 : ℝ)) atTop (nhds 0) := by
    have h := hu_tendsto boxK isCompact_boxK (Set.subset_univ _) α0 (by rw [multiOrder_α0]; norm_num)
    simpa [multiPartial_α0, eulerD] using h
  have hge : ∀ j : ℕ, ∫ x in boxK, uRad x ^ 2 ≤ ∫ x in boxK, |uSeq j x - uRad x| ^ (2 : ℝ) := by
    intro j
    have hs : ContDiff ℝ ∞ (uSeq j) := contDiffOn_univ.mp (hu_smooth j)
    have hodd := smooth_euler_odd hs (fun x => hu_pde j x (Set.mem_univ x))
    exact odd_l2_lower_bound hs.continuous hodd
  have hle0 : ∫ x in boxK, uRad x ^ 2 ≤ 0 :=
    ge_of_tendsto' htend0 hge
  linarith [integral_uRad_sq_boxK_pos]

