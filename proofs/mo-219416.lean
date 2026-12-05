import OMAStatements.S_mo_219416
import Mathlib

/-- Fundamental theorem of calculus for an affine weight against `-f''`. -/
theorem OMA.S_mo_219416.ftc_aux (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (c d u v : ℝ) :
    ∫ t in u..v, (c * t + d) * (-(deriv (deriv f) t))
      = -((c * v + d) * deriv f v - c * f v) - -((c * u + d) * deriv f u - c * f u) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hg : Continuous (deriv (deriv f)) :=
    (ContDiff.deriv' (n := 1) hf).continuous_deriv_one
  have hc : Continuous (fun t : ℝ => (c * t + d) * (-(deriv (deriv f) t))) := by fun_prop
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -((c * t + d) * deriv f t - c * f t))
    (f' := fun t => (c * t + d) * (-(deriv (deriv f) t))) ?_
    (hc.intervalIntegrable (μ := MeasureTheory.volume) u v)
  intro x _
  have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id' x
  have hL : HasDerivAt (fun t : ℝ => c * t + d) (c * 1) x := (h1.const_mul c).add_const d
  have hP : HasDerivAt (fun t : ℝ => (c * t + d) * deriv f t)
      (c * 1 * deriv f x + (c * x + d) * deriv (deriv f) x) x := hL.mul (hf2 x).hasDerivAt
  have hQ : HasDerivAt (fun t : ℝ => c * f t) (c * deriv f x) x := (hf1 x).hasDerivAt.const_mul c
  have hR : HasDerivAt (fun t : ℝ => -((c * t + d) * deriv f t - c * f t))
      (-(c * 1 * deriv f x + (c * x + d) * deriv (deriv f) x - c * deriv f x)) x := (hP.sub hQ).neg
  refine HasDerivAt.congr_deriv hR ?_
  ring

/-- Derivative in `s` of the polynomial part of the kernel. -/
theorem OMA.S_mo_219416.poly_aux (t x : ℝ) :
    HasDerivAt (fun s : ℝ => -(s * t) - s * ((1 - s) * (1 - s)) + s * (1 - s) * (1 - 2 * s) * t)
      (-(1 * t) - (1 * ((1 - x) * (1 - x)) + x * (-1 * (1 - x) + (1 - x) * -1))
        + ((1 * (1 - x) + x * -1) * (1 - 2 * x) + x * (1 - x) * -(2 * 1)) * t) x := by
  have h1 : HasDerivAt (fun s : ℝ => s) 1 x := hasDerivAt_id' x
  have hA : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := h1.const_sub 1
  have hB : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-(2 * 1)) x := (h1.const_mul 2).const_sub 1
  have hA2 : HasDerivAt (fun s : ℝ => (1 - s) * (1 - s)) (-1 * (1 - x) + (1 - x) * -1) x :=
    hA.mul hA
  have hT1 : HasDerivAt (fun s : ℝ => s * t) (1 * t) x := h1.mul_const t
  have hT2 : HasDerivAt (fun s : ℝ => s * ((1 - s) * (1 - s)))
      (1 * ((1 - x) * (1 - x)) + x * (-1 * (1 - x) + (1 - x) * -1)) x := h1.mul hA2
  have hT3a : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 * (1 - x) + x * -1) x := h1.mul hA
  have hT3b : HasDerivAt (fun s : ℝ => s * (1 - s) * (1 - 2 * s))
      ((1 * (1 - x) + x * -1) * (1 - 2 * x) + x * (1 - x) * -(2 * 1)) x := hT3a.mul hB
  have hT3 : HasDerivAt (fun s : ℝ => s * (1 - s) * (1 - 2 * s) * t)
      (((1 * (1 - x) + x * -1) * (1 - 2 * x) + x * (1 - x) * -(2 * 1)) * t) x := hT3b.mul_const t
  exact (hT1.neg.sub hT2).add hT3

theorem OMA.solution : type_of% @OMA.S_mo_219416.main := by
  refine ⟨fun s t => min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t,
    fun _ _ => rfl, ?_, ?_⟩
  · intro f hf h0 h1 d0 d1 s hs
    have hg : Continuous (deriv (deriv f)) :=
      (ContDiff.deriv' (n := 1) hf).continuous_deriv_one
    have e1 : ∫ t in (0 : ℝ)..s,
        (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t)
          * (-(deriv (deriv f) t))
        = ∫ t in (0 : ℝ)..s, ((1 - s + s * (1 - s) * (1 - 2 * s)) * t + -(s * (1 - s) ^ 2))
          * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.1] at ht
      simp only [min_eq_right ht.2]
      ring
    have e2 : ∫ t in s..(1 : ℝ),
        (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t)
          * (-(deriv (deriv f) t))
        = ∫ t in s..(1 : ℝ), ((s * (1 - s) * (1 - 2 * s) - s) * t + (s - s * (1 - s) ^ 2))
          * (-(deriv (deriv f) t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hs.2] at ht
      simp only [min_eq_left ht.1]
      ring
    have hcG : Continuous (fun t : ℝ =>
        (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t)
          * (-(deriv (deriv f) t))) := by
      fun_prop
    have split := intervalIntegral.integral_add_adjacent_intervals
      (hcG.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
      (hcG.intervalIntegrable (μ := MeasureTheory.volume) s 1)
    show f s = ∫ t in (0 : ℝ)..1,
      (min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t) * (-(deriv (deriv f) t))
    rw [← split, e1, e2, OMA.S_mo_219416.ftc_aux f hf, OMA.S_mo_219416.ftc_aux f hf]
    simp only [h0, h1, d0, d1]
    ring
  · intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · show min (0 : ℝ) t - 0 * t - 0 * (1 - 0) ^ 2 + 0 * (1 - 0) * (1 - 2 * 0) * t = 0
      rw [min_eq_left ht0.le]; ring
    · show min (1 : ℝ) t - 1 * t - 1 * (1 - 1) ^ 2 + 1 * (1 - 1) * (1 - 2 * 1) * t = 0
      rw [min_eq_right ht1.le]; ring
    · apply HasDerivAt.hasDerivWithinAt
      have hp : HasDerivAt (fun s : ℝ =>
          s + (-(s * t) - s * ((1 - s) * (1 - s)) + s * (1 - s) * (1 - 2 * s) * t)) 0 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id' (0 : ℝ)
        refine HasDerivAt.congr_deriv (h1.add (OMA.S_mo_219416.poly_aux t 0)) ?_
        ring
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht0] with s hs
      show min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t = _
      rw [min_eq_left (le_of_lt hs)]
      ring
    · apply HasDerivAt.hasDerivWithinAt
      have hp : HasDerivAt (fun s : ℝ =>
          t + (-(s * t) - s * ((1 - s) * (1 - s)) + s * (1 - s) * (1 - 2 * s) * t)) 0 1 := by
        refine HasDerivAt.congr_deriv ((OMA.S_mo_219416.poly_aux t 1).const_add t) ?_
        ring
      refine hp.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht1] with s hs
      show min s t - s * t - s * (1 - s) ^ 2 + s * (1 - s) * (1 - 2 * s) * t = _
      rw [min_eq_right (le_of_lt hs)]
      ring
