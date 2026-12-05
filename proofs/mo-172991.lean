import OMAStatements.S_mo_172991
import Mathlib

-- Problem: The closures in C^0(C,C) of the set of integer valued polynomials
-- Disproof: complex conjugation takes integer values on integers, but it is not a locally
-- uniform limit of polynomials: on the unit circle its contour integral is 2*pi*i, while every
-- polynomial has contour integral 0.

open Complex Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172991.main) := by
  intro h
  let f0 : C(ℂ, ℂ) := ⟨fun z => (starRingEnd ℂ) z, Complex.continuous_conj⟩
  have hf0 : f0 ∈ OMA.S_mo_172991.intOnInts := by
    intro n
    exact ⟨n, by simp [f0]⟩
  rw [← h] at hf0
  obtain ⟨u, hu, hle⟩ := mem_closure_iff_ultrafilter.mp hf0
  have ht : Tendsto (fun g : C(ℂ, ℂ) => g) (u : Filter C(ℂ, ℂ)) (𝓝 f0) := hle
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at ht
  have h1 := Metric.tendstoUniformlyOn_iff.mp (ht (Metric.sphere 0 1) (isCompact_sphere 0 1))
    (1 / 2) (by norm_num)
  obtain ⟨g, hg, ⟨p, -, hp⟩⟩ := (h1.and hu).exists
  have hI1 : (∮ z in C(0, 1), (z - 0)⁻¹) = 2 * Real.pi * I :=
    circleIntegral.integral_sub_center_inv 0 one_ne_zero
  have hI2 : (∮ z in C(0, 1), p.eval z) = 0 :=
    Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
      Set.countable_empty p.continuous.continuousOn (fun z _ => p.differentiableAt)
  have hc : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (Metric.sphere 0 1) := by
    intro z hz
    have hz0 : z - 0 ≠ 0 := by
      intro h0
      have : ‖z - 0‖ = 1 := by simpa [dist_eq_norm] using hz
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact ((continuousAt_id.sub continuousAt_const).inv₀ hz0).continuousWithinAt
  have hsub : (∮ z in C(0, 1), ((z - 0)⁻¹ - p.eval z)) = 2 * Real.pi * I := by
    rw [circleIntegral.integral_sub (hc.circleIntegrable zero_le_one)
      (p.continuous.continuousOn.circleIntegrable zero_le_one), hI1, hI2, sub_zero]
  have hb : ‖∮ z in C(0, 1), ((z - 0)⁻¹ - p.eval z)‖ ≤ 2 * Real.pi * 1 * (1 / 2) := by
    apply circleIntegral.norm_integral_le_of_norm_le_const zero_le_one
    intro z hz
    have h2 := hg z hz
    have hn : ‖z‖ = 1 := by simpa [dist_eq_norm] using hz
    have hinv : (z - 0)⁻¹ = (starRingEnd ℂ) z := by
      rw [sub_zero, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
      simp
    rw [hinv, ← hp z, ← dist_eq_norm]
    exact h2.le
  rw [hsub] at hb
  have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [hn] at hb
  nlinarith [Real.pi_pos]
