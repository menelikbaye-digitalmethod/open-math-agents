import OMAStatements.S_mo_236613
import Mathlib

theorem OMA.aux236613a {V : Type} (G : SimpleGraph V) (v : V) :
    (G.singletonSubgraph v).coe.IsTree ∧
      ∃ r : (G.singletonSubgraph v).verts, ∀ u : (G.singletonSubgraph v).verts,
        (G.singletonSubgraph v).coe.edist r u ≤ 0 := by
  refine ⟨SimpleGraph.IsTree.coe_singletonSubgraph G v, default, fun u => ?_⟩
  rw [Subsingleton.elim u default, SimpleGraph.edist_self]

theorem OMA.aux236613b {V : Type} (G : SimpleGraph V) {a b : V} (hab : G.Adj a b) :
    (G.subgraphOfAdj hab).coe.IsTree ∧
      ∃ r : (G.subgraphOfAdj hab).verts, ∀ u : (G.subgraphOfAdj hab).verts,
        (G.subgraphOfAdj hab).coe.edist r u ≤ 1 := by
  refine ⟨SimpleGraph.IsTree.coe_subgraphOfAdj hab, ⟨a, by simp⟩, fun u => ?_⟩
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  obtain ⟨u, hu⟩ := u
  simp only [SimpleGraph.subgraphOfAdj_verts, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · right; rfl
  · left
    simp [SimpleGraph.Subgraph.coe_adj]

theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro V G vs es hvs hes
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro H hH
    simp only [OMA.S_mo_236613.edgeCover, List.mem_append, List.mem_map] at hH
    rcases hH with ⟨v, -, rfl⟩ | ⟨e, -, rfl⟩
    · obtain ⟨h1, r, hr⟩ := OMA.aux236613a G v
      exact ⟨h1, r, fun u => (hr u).trans (by norm_num)⟩
    · exact OMA.aux236613b G e.property
  · intro v
    refine ⟨G.singletonSubgraph v, ?_, by simp⟩
    simp only [OMA.S_mo_236613.edgeCover, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, hvs v, rfl⟩
  · intro v w hvw
    rcases hes v w hvw with h | h
    · refine ⟨G.subgraphOfAdj hvw, ?_, by simp⟩
      simp only [OMA.S_mo_236613.edgeCover, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, h, rfl⟩
    · refine ⟨G.subgraphOfAdj hvw.symm, ?_, by simp⟩
      simp only [OMA.S_mo_236613.edgeCover, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, h, rfl⟩
  · simp [OMA.S_mo_236613.edgeCover]
  · constructor
    · rintro ⟨L, hL1, -, hL3⟩
      ext v w
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hvw
      obtain ⟨H, hH, hHa⟩ := hL3 v w hvw
      obtain ⟨-, r, hr⟩ := hL1 H hH
      have hv := hr ⟨v, H.edge_vert hHa⟩
      have hw := hr ⟨w, H.edge_vert hHa.symm⟩
      rw [Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff] at hv hw
      have : v = w := by
        have := hv.symm.trans hw
        exact congrArg Subtype.val this
      subst this; exact hvw.ne rfl
    · intro hG
      refine ⟨vs.map G.singletonSubgraph, ?_, ?_, ?_⟩
      · intro H hH
        simp only [List.mem_map] at hH
        obtain ⟨v, -, rfl⟩ := hH
        exact OMA.aux236613a G v
      · intro v
        exact ⟨G.singletonSubgraph v, List.mem_map.2 ⟨v, hvs v, rfl⟩, by simp⟩
      · intro v w hvw
        rw [hG] at hvw
        exact absurd hvw (by simp)
