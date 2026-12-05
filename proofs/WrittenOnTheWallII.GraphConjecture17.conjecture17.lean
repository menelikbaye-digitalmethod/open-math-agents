import FormalConjectures.WrittenOnTheWallII.GraphConjecture17

open SimpleGraph Finset

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture17.conjecture17 := by
  intro V _ _ _ G hc
  obtain ⟨a, b, hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist a b
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  let k := (p.length + 2) / 3
  have place {n} (hn : n ≤ p.length) : G.dist a (p.getVert n) = n := by
    simpa [Nat.min_eq_left hn] using (length_eq_dist_of_subwalk hp (p.isSubwalk_take n)).symm
  have pair (i : Fin k) : ∃ v ∉ s, 3 * i.1 ≤ G.dist a v ∧ G.dist a v ≤ 3 * i.1 + 1 := by
    have hn : 3 * i.1 + 1 ≤ p.length := by have := i.2; omega
    have he := p.adj_getVert_succ (by omega : 3 * i.1 < p.length)
    by_cases h0 : p.getVert (3 * i.1) ∈ s
    · refine ⟨_, fun h1 => hs.isIndepSet h0 h1 he.ne he, ?_⟩; rw [place hn]; omega
    · refine ⟨_, h0, ?_⟩; rw [place (by omega)]; omega
  choose f fout flo fhi using pair
  let t : Finset V := univ.map ⟨f, fun i j hij => Fin.ext (by have := congrArg (G.dist a) hij; grind)⟩
  have ht : G.IsIndepSet t := fun u hu v hv _ h => by
    simp [t] at hu hv; obtain ⟨i, rfl⟩ := hu; obtain ⟨j, rfl⟩ := hv
    change G.Adj (f i) (f j) at h
    have hne : i.1 ≠ j.1 := fun e => h.ne (congrArg f (Fin.ext e))
    have := flo i; have := fhi i; have := flo j; have := fhi j
    have := h.symm.diff_dist_adj (u := a); omega
  unfold SimpleGraph.b
  have hle : s.card + t.card ≤ G.largestInducedBipartiteSubgraphSize := le_csSup
    ⟨Fintype.card V, fun _ ⟨z, _, hz⟩ => hz ▸ z.card_le_univ⟩
    ⟨s ∪ t, (induce_isBipartite_iff_exists_coloring G _).2 ⟨fun v => if v ∈ s then 0 else 1, fun v hv w hw h => by
      by_cases hvs : v ∈ s <;> by_cases hws : w ∈ s <;> simp [hvs, hws]
      · exact absurd h (hs.isIndepSet hvs hws h.ne)
      · exact absurd h (ht (by simpa [hvs] using hv) (by simpa [hws] using hw) h.ne)⟩,
      card_union_of_disjoint (disjoint_left.2 fun v hv ht => by rcases mem_map.1 ht with ⟨i, _, rfl⟩; exact fout i hv)⟩
  simp [t, hs.card_eq] at hle
  have : ⌈(G.diam : ℝ) / 3⌉ ≤ k := Int.ceil_le.2 ((div_le_iff₀ (by norm_num)).2 (by norm_cast; omega))
  norm_cast; omega
