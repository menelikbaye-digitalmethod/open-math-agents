import OMAReductions.R_mo_442224_R1
import Mathlib

/-!
# Pólya's graph cone-area inequality (MO 442224, H1)

We prove `OMA.R_mo_442224_R1.H1`: for `a, b > 0` and a regular convex nonnegative function `f` on
`[0, a]` with `f 0 = 0`, `f a = b`, derivative `p` on `(0, a)` satisfying `p' = q ≥ 0`,
`2 * ∫ t in 0..a, f t * √(1 + (p t)^2) ≤ b * √(a^2 + b^2)`.

First, `t ↦ t * p t - f t` vanishes at `0`, is continuous on `[0, a]`, and has derivative
`t * q t ≥ 0` on `(0, a)`, so `f t ≤ t * p t` for all `t ∈ (0, a)`.
Then `H t = f t * √(t^2 + (f t)^2) - 2 * ∫ s in 0..t, f s * √(1 + (p s)^2)` vanishes at `0`, is
continuous on `[0, a]`, and has nonnegative derivative on `(0, a)` via the algebraic factorization
`(t * p t - f t) * (p t * t^3 + 3 * t^2 * f t + 4 * (f t)^3) ≥ 0`.
Monotonicity on `[0, a]` yields `0 = H 0 ≤ H a`.
-/

open OMA.S_mo_442224 Set

namespace MO442224H1Proof

private lemma pointwise_ineq {t f p : ℝ}
    (ht : 0 < t) (hf : 0 ≤ f) (hslope : f ≤ t * p) :
    2 * (f * Real.sqrt (1 + p ^ 2)) ≤
      p * Real.sqrt (t ^ 2 + f ^ 2) +
        f * ((t + f * p) / Real.sqrt (t ^ 2 + f ^ 2)) := by
  have hp : 0 ≤ p := by nlinarith
  have htf_pos : 0 < t ^ 2 + f ^ 2 := by positivity
  set R := Real.sqrt (t ^ 2 + f ^ 2)
  set S := Real.sqrt (1 + p ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 htf_pos
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = t ^ 2 + f ^ 2 := Real.sq_sqrt (le_of_lt htf_pos)
  have hS_sq : S ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  have hrhs_eq :
      p * R + f * ((t + f * p) / R) = (p * t ^ 2 + 2 * p * f ^ 2 + t * f) / R := by
    field_simp [ne_of_gt hR_pos]
    nlinarith [hR_sq]
  rw [hrhs_eq, le_div_iff₀ hR_pos]
  have hL_nonneg : 0 ≤ 2 * (f * S) * R := by positivity
  have hR_nonneg : 0 ≤ p * t ^ 2 + 2 * p * f ^ 2 + t * f := by positivity
  have hsq : (2 * (f * S) * R) ^ 2 ≤ (p * t ^ 2 + 2 * p * f ^ 2 + t * f) ^ 2 := by
    have h1 : (2 * (f * S) * R) ^ 2 = 4 * f ^ 2 * (t ^ 2 + f ^ 2) * (1 + p ^ 2) := by
      calc (2 * (f * S) * R) ^ 2 = 4 * f ^ 2 * R ^ 2 * S ^ 2 := by ring
        _ = 4 * f ^ 2 * (t ^ 2 + f ^ 2) * (1 + p ^ 2) := by rw [hR_sq, hS_sq]
    rw [h1]
    have hfac :
        (p * t ^ 2 + 2 * p * f ^ 2 + t * f) ^ 2 -
          4 * f ^ 2 * (t ^ 2 + f ^ 2) * (1 + p ^ 2) =
        (t * p - f) * (p * t ^ 3 + 3 * t ^ 2 * f + 4 * f ^ 3) := by
      ring
    have hnonneg : 0 ≤ (t * p - f) * (p * t ^ 3 + 3 * t ^ 2 * f + 4 * f ^ 3) := by
      refine mul_nonneg (by linarith) ?_
      positivity
    linarith
  nlinarith

end MO442224H1Proof

theorem OMA.solution : OMA.R_mo_442224_R1.H1 := by
  intro a b f p q ha _hb hf0 hfa hreg hfnonneg hpq
  rcases hreg with ⟨hfc, hpc, hfd⟩
  have hslope : ∀ t ∈ Ioo 0 a, f t ≤ t * p t := by
    let K : ℝ → ℝ := fun t => t * p t - f t
    have hKc : ContinuousOn K (Icc 0 a) := (continuousOn_id.mul hpc).sub hfc
    have hKd : ∀ t ∈ Ioo 0 a, HasDerivAt K (t * q t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s => s * p s - f s) (1 * p t + t * q t - p t) t :=
        ((hasDerivAt_id t).mul (hpq t ht).1).sub (hfd t ht)
      convert h1 using 1
      ring
    have hKmono : MonotoneOn K (Icc 0 a) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hKc ?_ ?_
      · rw [interior_Icc]
        intro t ht
        exact (hKd t ht).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        rw [(hKd t ht).deriv]
        exact mul_nonneg (le_of_lt ht.1) (hpq t ht).2
    intro t ht
    have hle := hKmono ⟨le_rfl, le_of_lt ha⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ (le_of_lt ht.1)
    have hK0 : K 0 = 0 := by simp [K, hf0]
    dsimp only [K] at hle hK0
    linarith
  let g : ℝ → ℝ := fun s => f s * Real.sqrt (1 + (p s) ^ 2)
  have hgc : ContinuousOn g (Icc 0 a) :=
    hfc.mul ((continuousOn_const.add (hpc.pow 2)).sqrt)
  let G : ℝ → ℝ := fun t => f t * Real.sqrt (t ^ 2 + (f t) ^ 2)
  let F : ℝ → ℝ := fun t => 2 * (∫ s in (0 : ℝ)..t, g s)
  let H : ℝ → ℝ := fun t => G t - F t
  have hGc : ContinuousOn G (Icc 0 a) :=
    hfc.mul (((continuousOn_id.pow 2).add (hfc.pow 2)).sqrt)
  have hFc : ContinuousOn F (Icc 0 a) := by
    refine continuousOn_const.mul ?_
    have hint : MeasureTheory.IntegrableOn g (uIcc 0 a) MeasureTheory.volume := by
      rw [uIcc_of_le (le_of_lt ha)]
      exact hgc.integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval hint
    simpa [uIcc_of_le (le_of_lt ha)] using hprim
  have hHc : ContinuousOn H (Icc 0 a) := hGc.sub hFc
  have hderiv : ∀ t ∈ Ioo 0 a, ∃ d : ℝ, HasDerivAt H d t ∧ 0 ≤ d := by
    intro t ht
    have htpos : 0 < t := ht.1
    have hft : 0 ≤ f t := hfnonneg t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have htf_pos : 0 < t ^ 2 + (f t) ^ 2 := by positivity
    have hsum_d : HasDerivAt (fun s => s ^ 2 + (f s) ^ 2) (2 * t + 2 * f t * p t) t := by
      have h1 : HasDerivAt (fun s => s * s + f s * f s)
          (1 * t + t * 1 + (p t * f t + f t * p t)) t :=
        ((hasDerivAt_id t).mul (hasDerivAt_id t)).add ((hfd t ht).mul (hfd t ht))
      convert h1 using 1
      · ext s; ring
      · ring
    have hsqrt_d : HasDerivAt (fun s => Real.sqrt (s ^ 2 + (f s) ^ 2))
        ((t + f t * p t) / Real.sqrt (t ^ 2 + (f t) ^ 2)) t := by
      have h1 := hsum_d.sqrt (ne_of_gt htf_pos)
      convert h1 using 1
      ring
    have hGd : HasDerivAt G
        (p t * Real.sqrt (t ^ 2 + (f t) ^ 2) +
          f t * ((t + f t * p t) / Real.sqrt (t ^ 2 + (f t) ^ 2))) t :=
      (hfd t ht).mul hsqrt_d
    have hFd : HasDerivAt F (2 * g t) t := by
      have hsub : uIcc 0 t ⊆ Icc 0 a := by
        rw [uIcc_of_le (le_of_lt ht.1)]
        exact Icc_subset_Icc_right (le_of_lt ht.2)
      have hint_t : IntervalIntegrable g MeasureTheory.volume 0 t :=
        (hgc.mono hsub).intervalIntegrable
      have hmeas := hgc.stronglyMeasurableAtFilter_nhdsWithin (μ := MeasureTheory.volume)
        measurableSet_Icc t
      rw [nhdsWithin_eq_nhds.2 (Icc_mem_nhds ht.1 ht.2)] at hmeas
      have hcont_t : ContinuousAt g t := hgc.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have h1 := intervalIntegral.integral_hasDerivAt_right hint_t hmeas hcont_t
      exact h1.const_mul 2
    refine ⟨_, hGd.sub hFd, ?_⟩
    have hineq := MO442224H1Proof.pointwise_ineq ht.1 hft (hslope t ht)
    dsimp only [g]
    linarith
  have hmono : MonotoneOn H (Icc 0 a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 a) hHc ?_ ?_
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hd, _⟩ := hderiv t ht
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      obtain ⟨d, hd, hd0⟩ := hderiv t ht
      rw [hd.deriv]
      exact hd0
  have hle : H 0 ≤ H a := hmono ⟨le_rfl, le_of_lt ha⟩ ⟨le_of_lt ha, le_rfl⟩ (le_of_lt ha)
  have hH0 : H 0 = 0 := by
    simp [H, G, F, hf0]
  dsimp only [H, G, F] at hle hH0
  rw [hfa] at hle
  linarith
