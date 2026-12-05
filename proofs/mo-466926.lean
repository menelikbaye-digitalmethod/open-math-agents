import OMAStatements.S_mo_466926
import Mathlib
open Filter Real OMA.S_mo_466926
open scoped Topology InnerProductSpace
private theorem cone_eq (y u v : E) (hy : 0 < ‖y‖) :
    cone y u v = ⟪u,v⟫_ℝ / (4 * ‖y‖) := by
  have hs := Real.sq_sqrt hy.le
  have hs0 := Real.sqrt_pos.2 hy
  simp only [cone, angular, radial, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm u y]
  field_simp
  rw [hs]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_466926.main := by
  constructor
  · intro p u v hp hpu hpv hu hv huv
    have h (w : E) : fderiv ℝ (fun z : E => (2 : ℝ) • z) p w = (2 : ℝ) • w := by
      have hh := ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul (2 : ℝ)).fderiv
      exact congrArg (fun f : E →L[ℝ] E => f w) hh
    have hvu : ⟪v,u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    norm_num [linkCurvature, h, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, hv, huv, hvu]
  · let b : E := EuclideanSpace.single 0 1
    have hb : ‖b‖ = 1 := by simp [b]
    refine ⟨fun _ => b, fun y => -⟪y,b⟫_ℝ / (2 * ‖y‖ ^ 2), contDiff_const, ?_, ?_, ?_⟩
    · exact ⟨b, by rw [hb], by intro h; simp [h] at hb⟩
    · intro y u v hy
      have hyp : 0 < ‖y‖ := by linarith
      have hl : HasDerivAt (fun t : ℝ => y + t • b) b 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add y
      have hsq : HasDerivAt (fun t : ℝ => ⟪y + t • b, y + t • b⟫_ℝ) (2 * ⟪y,b⟫_ℝ) 0 := by
        apply (hl.inner ℝ hl).congr_deriv
        simp [real_inner_comm b y, two_mul]
      have hr : HasDerivAt (fun t : ℝ => ‖y + t • b‖) (⟪y,b⟫_ℝ / ‖y‖) 0 := by
        have hh := hsq.sqrt (by simpa [real_inner_self_eq_norm_sq] using pow_ne_zero 2 hyp.ne')
        simp only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
          zero_smul, add_zero] at hh
        convert hh using 1 <;> ring
      have hd := (hasDerivAt_const (0 : ℝ) ⟪u,v⟫_ℝ).div (hr.const_mul 4)
        (by simpa using hyp.ne')
      have he : (fun t : ℝ => cone (y + t • b) u v) =ᶠ[𝓝 0]
          (fun t : ℝ => ⟪u,v⟫_ℝ / (4 * ‖y + t • b‖)) := by
        have hp := hr.continuousAt.eventually (lt_mem_nhds (show 0 < ‖y + (0 : ℝ) • b‖ by simpa only [zero_smul, add_zero] using hyp))
        filter_upwards [hp] with t ht using cone_eq _ _ _ ht
      apply (hd.congr_of_eventuallyEq he).congr_deriv
      simp [cone_eq y u v hyp, cone_eq y 0 v hyp, cone_eq y u 0 hyp]
      field_simp
      <;> ring
    · have hlarge : ∀ᶠ y : E in comap (fun y : E => ‖y‖) atTop, 1 ≤ ‖y‖ :=
        (eventually_ge_atTop (1 : ℝ)).comap (fun y : E => ‖y‖)
      have ht : Tendsto (fun y : E => (1 : ℝ) / (4 * ‖y‖))
          (comap (fun y : E => ‖y‖) atTop) (𝓝 0) := by
        have h : Tendsto (fun x : ℝ => (4 : ℝ) * x) atTop atTop :=
          (tendsto_const_mul_atTop_of_pos (by norm_num)).2 tendsto_id
        exact (tendsto_const_nhds.div_atTop h).comp tendsto_comap
      have ht' : Tendsto (fun y : E => √(1 / (4 * ‖y‖)))
          (comap (fun y : E => ‖y‖) atTop) (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp ht
      apply ht'.congr'
      filter_upwards [hlarge] with y hy
      change √(1 / (4 * ‖y‖)) = √(cone y b b)
      rw [cone_eq _ _ _ (by linarith), real_inner_self_eq_norm_sq, hb, one_pow]
