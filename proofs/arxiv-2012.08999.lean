import OMAStatements.S_arxiv_2012_08999
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro X J _ n center radius layer _cover h i y hy
  simp only [Set.mem_iUnion, Metric.mem_ball] at hy ⊢
  obtain ⟨j, hij, hyj⟩ := hy
  rcases lt_or_eq_of_le hij with hlt | heq
  · obtain ⟨k, hk, hr, z, hzj, hzk⟩ := h.2 i j hlt
    rw [Metric.mem_ball] at hzj hzk
    refine ⟨k, hk, ?_⟩
    have h1 := dist_triangle y (center j) (center k)
    have h2 := dist_triangle (center j) z (center k)
    have h3 : dist (center j) z = dist z (center j) := dist_comm _ _
    have h4 := dist_nonneg (x := z) (y := center k)
    linarith
  · refine ⟨j, heq.symm, ?_⟩
    have := dist_nonneg (x := y) (y := center j)
    linarith
