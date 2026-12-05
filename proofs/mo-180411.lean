import OMAStatements.S_mo_180411
import Mathlib
open OMA.S_mo_180411
open Set Metric
theorem OMA.solution : type_of% @OMA.S_mo_180411.main := by
  intro n hn
  refine ⟨isCompact_closedBall _ _, ?_⟩
  intro B hB hs h0 he
  obtain ⟨x,hx,hout⟩ := he (closedBall 0 1) (isCompact_closedBall _ _)
  have hlt : 1 < ‖x‖ := by simpa using hout
  have hz : (0 : E n) ∈ connectedComponentIn Bᶜ 0 := mem_connectedComponentIn h0
  have hc := isPreconnected_connectedComponentIn (F := Bᶜ) (x := (0 : E n))
  obtain ⟨y,hy,heq⟩ := hc.intermediate_value hz hx continuous_norm.continuousOn (show (1:ℝ) ∈ Icc ‖(0 : E n)‖ ‖x‖ by simpa using hlt.le)
  exact (connectedComponentIn_subset Bᶜ 0 hy) (hs (by simpa using heq))
