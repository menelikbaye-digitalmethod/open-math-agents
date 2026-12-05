import OMAReductions.R_mo_442224_R1
import Mathlib

/-!
# Pólya's two-function cone-area inequality (MO 442224, H2)

We prove `OMA.R_mo_442224_R1.H2`: for `a > 0` and regular functions `(x, v)` and `(y, w)` on
`[0, a]` with `x 0 = 0`, `y 0 = 0`, and `0 < x t`, `0 ≤ y t`, `0 ≤ v t`, `y t * v t ≤ x t * w t`
on `(0, a)`,
`2 * ∫ t in 0..a, y t * √((v t)^2 + (w t)^2) ≤ y a * √((x a)^2 + (y a)^2)`.

Define `H t = y t * √((x t)^2 + (y t)^2) - 2 * ∫ s in 0..t, y s * √((v s)^2 + (w s)^2)`.
Then `H 0 = 0`, `H` is continuous on `[0, a]`, and for every `t ∈ (0, a)` its derivative satisfies
`H' t = (w t * (x t)^2 + 2 * w t * (y t)^2 + x t * y t * v t) / √((x t)^2 + (y t)^2) - 2 * y t * √((v t)^2 + (w t)^2) ≥ 0`,
because the squared difference factors as
`(x t * w t - y t * v t) * (w t * (x t)^3 + 3 * (x t)^2 * y t * v t + 4 * (y t)^3 * v t) ≥ 0`.
Monotonicity on `[0, a]` gives `0 = H 0 ≤ H a`.
-/

open OMA.S_mo_442224 Set

namespace MO442224H2Proof

private lemma pointwise_ineq {x y v w : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hv : 0 ≤ v) (hslope : y * v ≤ x * w) :
    2 * (y * Real.sqrt (v ^ 2 + w ^ 2)) ≤
      w * Real.sqrt (x ^ 2 + y ^ 2) +
        y * ((x * v + y * w) / Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hw : 0 ≤ w := by nlinarith
  have hxy_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  set R := Real.sqrt (x ^ 2 + y ^ 2)
  set S := Real.sqrt (v ^ 2 + w ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.2 hxy_pos
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (le_of_lt hxy_pos)
  have hS_sq : S ^ 2 = v ^ 2 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hrhs_eq :
      w * R + y * ((x * v + y * w) / R) = (w * x ^ 2 + 2 * w * y ^ 2 + x * y * v) / R := by
    field_simp [ne_of_gt hR_pos]
    nlinarith [hR_sq]
  rw [hrhs_eq, le_div_iff₀ hR_pos]
  have hL_nonneg : 0 ≤ 2 * (y * S) * R := by positivity
  have hR_nonneg : 0 ≤ w * x ^ 2 + 2 * w * y ^ 2 + x * y * v := by positivity
  have hsq : (2 * (y * S) * R) ^ 2 ≤ (w * x ^ 2 + 2 * w * y ^ 2 + x * y * v) ^ 2 := by
    have h1 : (2 * (y * S) * R) ^ 2 = 4 * y ^ 2 * (x ^ 2 + y ^ 2) * (v ^ 2 + w ^ 2) := by
      calc (2 * (y * S) * R) ^ 2 = 4 * y ^ 2 * R ^ 2 * S ^ 2 := by ring
        _ = 4 * y ^ 2 * (x ^ 2 + y ^ 2) * (v ^ 2 + w ^ 2) := by rw [hR_sq, hS_sq]
    rw [h1]
    have hfac :
        (w * x ^ 2 + 2 * w * y ^ 2 + x * y * v) ^ 2 -
          4 * y ^ 2 * (x ^ 2 + y ^ 2) * (v ^ 2 + w ^ 2) =
        (x * w - y * v) * (w * x ^ 3 + 3 * x ^ 2 * y * v + 4 * y ^ 3 * v) := by
      ring
    have hnonneg : 0 ≤ (x * w - y * v) * (w * x ^ 3 + 3 * x ^ 2 * y * v + 4 * y ^ 3 * v) := by
      refine mul_nonneg (by linarith) ?_
      positivity
    linarith
  nlinarith

end MO442224H2Proof

theorem OMA.solution : OMA.R_mo_442224_R1.H2 := by
  intro a x y v w ha hx0 hy0 hregx hregy hcond
  rcases hregx with ⟨hxc, hvc, hxd⟩
  rcases hregy with ⟨hyc, hwc, hyd⟩
  let g : ℝ → ℝ := fun s => y s * Real.sqrt ((v s) ^ 2 + (w s) ^ 2)
  have hgc : ContinuousOn g (Icc 0 a) :=
    hyc.mul (((hvc.pow 2).add (hwc.pow 2)).sqrt)
  let G : ℝ → ℝ := fun t => y t * Real.sqrt ((x t) ^ 2 + (y t) ^ 2)
  let F : ℝ → ℝ := fun t => 2 * (∫ s in (0 : ℝ)..t, g s)
  let H : ℝ → ℝ := fun t => G t - F t
  have hGc : ContinuousOn G (Icc 0 a) :=
    hyc.mul (((hxc.pow 2).add (hyc.pow 2)).sqrt)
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
    obtain ⟨hxt, hyt, hvt, hslope⟩ := hcond t ht
    have hxy_pos : 0 < (x t) ^ 2 + (y t) ^ 2 := by positivity
    have hsum_d : HasDerivAt (fun s => (x s) ^ 2 + (y s) ^ 2)
        (2 * x t * v t + 2 * y t * w t) t := by
      have h1 : HasDerivAt (fun s => x s * x s + y s * y s)
          (v t * x t + x t * v t + (w t * y t + y t * w t)) t :=
        ((hxd t ht).mul (hxd t ht)).add ((hyd t ht).mul (hyd t ht))
      convert h1 using 1
      · ext s; ring
      · ring
    have hsqrt_d : HasDerivAt (fun s => Real.sqrt ((x s) ^ 2 + (y s) ^ 2))
        ((x t * v t + y t * w t) / Real.sqrt ((x t) ^ 2 + (y t) ^ 2)) t := by
      have h1 := hsum_d.sqrt (ne_of_gt hxy_pos)
      convert h1 using 1
      ring
    have hGd : HasDerivAt G
        (w t * Real.sqrt ((x t) ^ 2 + (y t) ^ 2) +
          y t * ((x t * v t + y t * w t) / Real.sqrt ((x t) ^ 2 + (y t) ^ 2))) t :=
      (hyd t ht).mul hsqrt_d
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
    have hineq := MO442224H2Proof.pointwise_ineq hxt hyt hvt hslope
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
    simp [H, G, F, hx0, hy0]
  dsimp only [H, G, F] at hle hH0
  linarith
