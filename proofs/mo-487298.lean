import OMAStatements.S_mo_487298
import Mathlib.Analysis.Calculus.Deriv.Add

open Set Manifold Bundle
open scoped Bundle ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487298.main) := by
  intro smoothOfMinimizing
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ) ∞ ℝ
      (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨(riemannianMetricVectorSpace ℝ).inner,
      (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top,
      fun _ _ _ ↦ rfl⟩
  let γ (t : ℝ) := t + max t 0
  have strictlyIncreasing : StrictMono γ := by
    intro x y hxy
    exact add_lt_add_of_lt_of_le hxy (max_le_max hxy.le le_rfl)
  have continuousCurve : Continuous γ :=
    continuous_id.add (continuous_id.max continuous_const)
  have lengthEqDistance : eVariationOn γ (Icc (-1) 1) = edist (γ (-1)) (γ 1) := by
    rw [edist_comm, edist_dist, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (strictlyIncreasing.monotone (by norm_num)))]
    have h : MonotoneOn γ (univ : Set ℝ) := strictlyIncreasing.monotone.monotoneOn univ
    simpa only [univ_inter] using h.eVariationOn_eq (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
  have rectifiable : BoundedVariationOn γ (Icc (-1) 1) :=
    lengthEqDistance.trans_ne (edist_ne_top _ _)
  have smooth := smoothOfMinimizing ℝ ℝ (-1) 1 γ (by norm_num)
    continuousCurve.continuousOn rectifiable lengthEqDistance
  have differentiable : DifferentiableAt ℝ γ 0 :=
    (smooth.contDiffOn.differentiableOn (by simp) 0 (by norm_num [mem_Icc])).differentiableAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  have leftDerivative : HasDerivWithinAt γ 1 (Iic 0) 0 := by
    refine (hasDerivWithinAt_id 0 (Iic 0)).congr_of_mem (fun t ht ↦ ?_) self_mem_Iic
    change t + max t 0 = t
    rw [max_eq_right ht, add_zero]
  have rightDerivative : HasDerivWithinAt γ 2 (Ici 0) 0 := by
    have hid := hasDerivWithinAt_id (0 : ℝ) (Ici 0)
    have hsum : HasDerivWithinAt (fun t : ℝ ↦ t + t) 2 (Ici 0) 0 := by
      change HasDerivWithinAt ((id : ℝ → ℝ) + id) 2 (Ici 0) 0
      simpa only [one_add_one_eq_two] using hid.add hid
    refine hsum.congr_of_mem (fun t ht ↦ ?_) self_mem_Ici
    change t + max t 0 = t + t
    rw [max_eq_left ht]
  have leftSlope : deriv γ 0 = 1 :=
    (uniqueDiffOn_Iic 0 0 self_mem_Iic).eq_deriv _
      differentiable.hasDerivAt.hasDerivWithinAt leftDerivative
  have rightSlope : deriv γ 0 = 2 :=
    (uniqueDiffOn_Ici 0 0 self_mem_Ici).eq_deriv _
      differentiable.hasDerivAt.hasDerivWithinAt rightDerivative
  norm_num [leftSlope] at rightSlope
