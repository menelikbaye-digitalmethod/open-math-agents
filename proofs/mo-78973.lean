import OMAStatements.S_mo_78973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_78973.main := by
  refine ⟨SimpleGraph.pathGraph_connected 2, SimpleGraph.Subgraph.singletonSubgraph_connected, ?_⟩
  intro h
  have hbot : (SimpleGraph.pathGraph 3).induce ({0, 2} : Set (Fin 3)) = ⊥ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    simp only [SimpleGraph.comap_adj, SimpleGraph.bot_adj, iff_false, Function.Embedding.subtype_apply,
      SimpleGraph.pathGraph_adj]
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide
  rw [hbot] at h
  have := SimpleGraph.reachable_bot.mp (h ⟨0, by simp⟩ ⟨2, by simp⟩)
  simp at this
