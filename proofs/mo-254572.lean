import OMAStatements.S_mo_254572
import Mathlib

open OMA.S_mo_254572 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_254572.main := by
  intro n m S z hz H B
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (S.finite_toSet.isClosed.isOpen_compl) z hz
  let b : ContDiffBump z := ⟨r/4, r/2, by positivity, by linarith⟩
  let a := H z + |B| + 1
  let f : Space n → ℝ := fun x => a * b x
  refine ⟨f, contDiff_const.mul b.contDiff, ?_, ?_⟩
  · intro x hx
    have hdist : r ≤ dist x z := by
      by_contra! h
      exact (hball (Metric.mem_ball.mpr h)) hx
    have hlt : b.rOut < dist x z := by change r/2 < _; linarith
    have he : f =ᶠ[𝓝 x] (0 : Space n → ℝ) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := z)))).mem_nhds hlt] with y hy
      change b.rOut < dist y z at hy
      simp [f, b.zero_of_le_dist hy.le]
    refine ⟨he.eq_of_nhds, fun k _ => ?_⟩
    simpa only [iteratedFDeriv_zero, Pi.zero_apply] using (he.iteratedFDeriv ℝ k).eq_of_nhds
  · have hb : b z = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp only [f, hb, mul_one, a]
    rw [show H z + |B| + 1 - H z = |B| + 1 by ring, abs_of_nonneg (by positivity : 0 ≤ |B| + 1)]
    linarith [le_abs_self B]
