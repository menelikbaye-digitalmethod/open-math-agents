import OMAStatements.S_mo_471673
import Mathlib

-- Problem: finitely many discs of radius r cover the graph of a continuous function
-- (MathOverflow 471673)
-- Credit: @yhay81
-- The graph {(x, f x) : x ∈ [a, b]} is the continuous image of the compact interval [a, b],
-- hence compact, and a compact set is covered by finitely many open balls of radius r.

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  have hg : ContinuousOn (fun x : ℝ => !₂[x, f x]) (Set.Icc a b) := by
    fun_prop
  have hK := isCompact_Icc.image_of_continuousOn hg
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover (fun p => Metric.ball p r)
    (fun p _ => Metric.ball_mem_nhds p hr)
  refine ⟨t, fun x hx => ?_⟩
  have hmem := ht.2 ⟨x, hx, rfl⟩
  simp only [Set.mem_iUnion] at hmem
  obtain ⟨c, hc, hball⟩ := hmem
  exact ⟨c, hc, (Metric.mem_ball.1 hball).le⟩
