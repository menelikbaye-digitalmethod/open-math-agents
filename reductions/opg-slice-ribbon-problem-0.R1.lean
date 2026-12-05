import OMAStatements.S_opg_slice_ribbon_problem_0

/-!
Reduction opg-slice-ribbon-problem-0.R1 of the smooth slice-ribbon conjecture.

Proved here (no extra assumptions): every equatorial great-circle unknot
`K = ι '' BoundaryCircle`, for a linear isometry `ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4`, bounds the
flat disk `ι`, which is a smooth slice disk in ribbon position. Its radial height is `‖x‖ ^ 2`, whose
only critical point in the open unit disk is the origin; there the Hessian `2 • innerSL ℝ` is
nondegenerate and the origin is a strict minimum, not a local maximum.

The remaining non-equatorial slice knots are split into:
- `H1` (radial Morse generic position, via Thom transversality relative to the boundary): every
  such knot bounds a slice disk whose radial height has only nondegenerate interior critical points,
- `H2` (elimination of interior radial maxima): every such knot bounding a Morse slice disk bounds a
  slice disk in ribbon position.
-/

namespace OMA.R_opg_slice_ribbon_problem_0_R1

open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff

private lemma radialHeight_linearIsometry (ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4) :
    radialHeight (fun x => ι x) = fun x : Euclidean 2 => ‖x‖ ^ 2 := by
  funext x
  simp only [radialHeight, LinearIsometry.norm_map]

private lemma fderiv_radialHeight_linearIsometry (ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4) :
    fderiv ℝ (radialHeight (fun x => ι x)) =
      fun y => (2 • (innerSL ℝ : Euclidean 2 →L[ℝ] Euclidean 2 →L[ℝ] ℝ)) y := by
  rw [radialHeight_linearIsometry]
  funext y
  rw [fderiv_norm_sq_apply]
  rfl

private lemma two_innerSL_eq_zero {u : Euclidean 2}
    (hu : (2 • (innerSL ℝ : Euclidean 2 →L[ℝ] Euclidean 2 →L[ℝ] ℝ)) u = 0) : u = 0 := by
  have h1 := congrArg (fun φ : Euclidean 2 →L[ℝ] ℝ => φ u) hu
  simpa using h1

private lemma linearIsometry_isSliceDisk (ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4) :
    IsSliceDisk (fun x => ι x) := by
  refine ⟨ι.toContinuousLinearMap.contDiff, ι.injective.injOn, fun x _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hfd : fderiv ℝ (fun x => ι x) x = ι.toContinuousLinearMap :=
      ι.toContinuousLinearMap.fderiv
    rw [hfd]
    exact ι.injective
  · rw [LinearIsometry.norm_map]
    exact mem_closedBall_zero_iff.mp (by assumption)
  · rw [LinearIsometry.norm_map, mem_sphere_zero_iff_norm]
  · intro hx h0
    rw [fderiv_radialHeight_linearIsometry] at h0
    have hx0 : x = 0 := two_innerSL_eq_zero h0
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    rw [hx0, norm_zero] at hn
    exact zero_ne_one hn

private lemma not_isLocalMax_norm_sq_zero :
    ¬ IsLocalMax (fun x : Euclidean 2 => ‖x‖ ^ 2) 0 := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp h
  let y : Euclidean 2 := (ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hy_norm : ‖y‖ = ε / 2 := by
    simp only [y, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact abs_of_pos (half_pos hε)
  have hy_dist : dist y 0 < ε := by
    rw [dist_zero_right, hy_norm]
    exact half_lt_self hε
  have hle := hball hy_dist
  simp only [norm_zero] at hle
  rw [hy_norm] at hle
  have hpos : 0 < (ε / 2) ^ 2 := pow_pos (half_pos hε) 2
  linarith

private lemma linearIsometry_isRibbonPosition (ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4) :
    IsRibbonPosition (fun x => ι x) := by
  intro x _ hcrit
  have hd1 := fderiv_radialHeight_linearIsometry ι
  have hx0 : x = 0 := by
    rw [hd1] at hcrit
    exact two_innerSL_eq_zero hcrit
  subst hx0
  refine ⟨?_, ?_⟩
  · have hd2 : fderiv ℝ (fderiv ℝ (radialHeight (fun x => ι x))) 0 =
        2 • (innerSL ℝ : Euclidean 2 →L[ℝ] Euclidean 2 →L[ℝ] ℝ) := by
      rw [hd1]
      exact ContinuousLinearMap.fderiv _
    rw [hd2]
    intro u v huv
    have hsub : (2 • (innerSL ℝ : Euclidean 2 →L[ℝ] Euclidean 2 →L[ℝ] ℝ)) (u - v) = 0 := by
      rw [map_sub, huv, sub_self]
    exact sub_eq_zero.mp (two_innerSL_eq_zero hsub)
  · rw [radialHeight_linearIsometry]
    exact not_isLocalMax_norm_sq_zero

/-- Radial Morse generic position (Thom transversality relative to the boundary): every
non-equatorial slice knot bounds a slice disk whose radial height has only nondegenerate
critical points in the open unit disk. -/
def H1 : Prop :=
  ∀ K : Set (Euclidean 4),
    (∃ f : Euclidean 2 → Euclidean 4, IsSliceDisk f ∧ f '' BoundaryCircle = K) →
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    ∃ f₀ : Euclidean 2 → Euclidean 4, IsSliceDisk f₀ ∧ f₀ '' BoundaryCircle = K ∧
      ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₀) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₀)) x)

/-- Elimination of interior radial maxima: every non-equatorial knot bounding a Morse slice disk
bounds a slice disk in ribbon position. -/
def H2 : Prop :=
  ∀ K : Set (Euclidean 4),
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    (∃ f₀ : Euclidean 2 → Euclidean 4, IsSliceDisk f₀ ∧ f₀ '' BoundaryCircle = K ∧
      ∀ x ∈ Metric.ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f₀) x = 0 →
        Function.Injective (fderiv ℝ (fderiv ℝ (radialHeight f₀)) x)) →
    ∃ g : Euclidean 2 → Euclidean 4,
      IsSliceDisk g ∧ g '' BoundaryCircle = K ∧ IsRibbonPosition g

theorem main : H1 → H2 → type_of% @OMA.S_opg_slice_ribbon_problem_0.main := by
  intro h1 h2 K hK
  by_cases heq : ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K
  · obtain ⟨ι, rfl⟩ := heq
    exact ⟨fun x => ι x, linearIsometry_isSliceDisk ι, rfl, linearIsometry_isRibbonPosition ι⟩
  · exact h2 K heq (h1 K hK heq)

end OMA.R_opg_slice_ribbon_problem_0_R1
