import OMAStatements.S_arxiv_2107_00311
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_00311.main := by
  intro M _ _ r hr
  obtain ⟨S, -, hS⟩ := zorn_subset_nonempty
    {T : Set M | T.Pairwise (fun x y => r ≤ dist x y)}
    (fun c hc hch _ => ⟨⋃₀ c, by
      intro x hx y hy hxy
      obtain ⟨A, hA, hxA⟩ := Set.mem_sUnion.1 hx
      obtain ⟨B, hB, hyB⟩ := Set.mem_sUnion.1 hy
      rcases hch.total hA hB with h | h
      · exact hc hB (h hxA) hyB hxy
      · exact hc hA hxA (h hyB) hxy,
      fun A hA => Set.subset_sUnion_of_mem hA⟩)
    (∅ : Set M) (Set.pairwise_empty _)
  have hdisj : S.PairwiseDisjoint (fun x => Metric.ball x (r / 2)) := by
    intro x hx y hy hxy
    refine Set.disjoint_left.2 fun z hzx hzy => ?_
    have h1 := hS.prop hx hy hxy
    rw [Metric.mem_ball] at hzx hzy
    have := dist_triangle_left x y z
    linarith
  refine ⟨S, hS, ?_, ?_, hdisj⟩
  · exact hdisj.countable_of_isOpen (fun _ _ => Metric.isOpen_ball)
      (fun _ _ => Metric.nonempty_ball.2 (by linarith))
  · refine Set.eq_univ_of_forall fun z => ?_
    simp only [Set.mem_iUnion, Metric.mem_ball]
    by_contra hcon
    push Not at hcon
    have hz : z ∉ S := fun hz => by
      have := hcon z hz
      rw [dist_self] at this
      linarith
    have hins : (insert z S).Pairwise (fun x y => r ≤ dist x y) := by
      rw [Set.pairwise_insert]
      exact ⟨hS.prop, fun y hy _ => ⟨hcon y hy, by rw [dist_comm]; exact hcon y hy⟩⟩
    exact hz (hS.2 hins (Set.subset_insert z S) (Set.mem_insert z S))
