import OMAStatements.S_mo_413904
import Mathlib
open Filter Asymptotics
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_413904.main := by
  refine ⟨fun _ => 1, 1, 0, ?_, ?_⟩
  · intro t ht ht1
    constructor <;> refine ⟨contDiff_const, ⟨0, ⟨by linarith, ht⟩, by norm_num⟩, ?_, ?_, ?_⟩ <;>
      first | simp | (intro x hx; simp)
  · intro h
    have hz : Tendsto (fun t : ℝ => (0 : ℝ) / t^2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    have hone := h.tendsto_nhds_iff.mpr hz
    have heq : (0 : ℝ) = 1 := tendsto_nhds_unique hone tendsto_const_nhds
    norm_num at heq
