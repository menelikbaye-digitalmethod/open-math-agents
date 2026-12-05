import OMAStatements.S_mo_153803
import Mathlib

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory OMA.S_mo_153803

theorem OMA.solution : type_of% @OMA.S_mo_153803.main := by
  rintro ⟨μ, hp, hzero, hb, hcont⟩
  let F : State →ᵇ ℝ :=
    { toFun := fun v => min 1 |v leftEnd|
      continuous_toFun := continuous_const.min ((ContinuousEvalConst.continuous_eval_const leftEnd).abs)
      map_bounded' := by
        refine ⟨1, fun x y => ?_⟩
        rw [Real.dist_eq, abs_le]
        have hx : 0 ≤ min 1 |x leftEnd| := le_min (by norm_num) (abs_nonneg _)
        have hy : 0 ≤ min 1 |y leftEnd| := le_min (by norm_num) (abs_nonneg _)
        have hx' := min_le_left (1 : ℝ) |x leftEnd|
        have hy' := min_le_left (1 : ℝ) |y leftEnd|
        constructor <;> linarith }
  let u : State := ContinuousMap.const _ 1
  have hz : (∫ v, F v ∂(μ 0 u)) = 1 := by
    rw [hzero, integral_dirac]
    change min 1 |(1 : ℝ)| = 1
    norm_num
  have he : (fun t : ℝ => ∫ v, F v ∂(μ t u)) =ᶠ[𝓝[Set.Ioi 0] 0] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t ht
    calc
      (∫ v, F v ∂(μ t u)) = ∫ _v : State, (0 : ℝ) ∂(μ t u) := by
        apply integral_congr_ae
        filter_upwards [hb t u ht] with v hv
        change min 1 |v leftEnd| = 0
        rw [hv, abs_zero, min_eq_right (by norm_num)]
      _ = 0 := integral_zero _ _
  have h0 : Tendsto (fun t : ℝ => ∫ v, F v ∂(μ t u)) (𝓝[Set.Ioi 0] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' he.symm
  have h1 := hcont F u
  rw [hz] at h1
  haveI : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := nhdsWithin_Ioi_neBot le_rfl
  exact zero_ne_one (tendsto_nhds_unique h0 h1)
