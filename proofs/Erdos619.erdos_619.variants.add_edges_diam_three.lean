import FormalConjectures.ErdosProblems.«619»

open SimpleGraph

-- In a maximal triangle-free graph, every pair at distance above two would
-- have a common neighbor, since adding its missing edge creates a triangle.
theorem OMA.solution : type_of% @Erdos619.erdos_619.variants.add_edges_diam_three := by
  classical
  intro V _ G _ hG
  obtain ⟨H, hGH, hH⟩ := Finite.exists_le_maximal (p := fun K => CliqueFree K 3) hG
  refine ⟨H, hGH, hH.1, ediam_le_iff.2 fun u v => ?_⟩
  suffices H.edist u v ≤ 2 by exact this.trans (by decide)
  by_contra! hd
  obtain ⟨hne, hn, hempty⟩ := two_lt_edist_iff.mp hd
  obtain ⟨s, hu, hv, hsu, hsv⟩ := exists_of_maximal_cliqueFree_not_adj (n := 2) hH hne hn
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 (by simpa [Finset.card_insert_of_notMem hu] using hsu.2)
  have edgeAt (x : V) (hx : x ∉ ({w} : Finset V)) (hc : H.IsNClique 2 (insert x {w})) :
      H.Adj x w := isClique_pair.mp (by simpa using hc.1) (by simpa using hx)
  simpa [hempty] using H.mem_commonNeighbors.mpr ⟨edgeAt u hu hsu, edgeAt v hv hsv⟩
