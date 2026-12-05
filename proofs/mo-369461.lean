import OMAStatements.S_mo_369461
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_369461.main := by
  intro E n path b _ cost hnonneg q hmin hfeasible
  let endpoint := path ⟨1, zero_le_one, le_rfl⟩
  have bound (e) (he : endpoint e = b) (L : ℝ) (hL : 0 < L) :
      cost (q L) ≤ cost e ∧ ‖endpoint (q L) - b‖ ^ 2 ≤ cost e / L := by
    have h : cost (q L) + L * ‖endpoint (q L) - b‖ ^ 2 ≤ cost e := by
      change path ⟨1, zero_le_one, le_rfl⟩ e = b at he
      simpa [endpoint, he] using hmin L hL (Set.mem_univ e)
    refine ⟨?_, (le_div_iff₀ hL).mpr ?_⟩
    · linarith [mul_nonneg hL.le (sq_nonneg ‖endpoint (q L) - b‖)]
    · linarith [hnonneg (q L)]
  refine ⟨bound, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  obtain ⟨e, he⟩ := hfeasible
  have hzero : Tendsto (fun L : ℝ => ‖endpoint (q L) - b‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ ((tendsto_const_nhds (x := cost e)).div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL using (bound e he L hL).2
  simpa [dist_eq_norm, Function.comp_def, Real.sqrt_sq, norm_nonneg] using
    (Real.continuous_sqrt.tendsto 0).comp hzero
