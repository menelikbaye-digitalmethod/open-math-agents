import OMAStatements.S_arxiv_2105_09806

namespace OMA.S_arxiv_2105_09806

private theorem inward_unique {V : Type*} {G : SimpleGraph V} (ht : G.IsTree)
    {root v a b : V} (ha : G.Adj v a) (hb : G.Adj v b)
    (hda : G.dist v root = G.dist a root + 1)
    (hdb : G.dist v root = G.dist b root + 1) : a = b := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist a root
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist b root
  have hpa : (p.cons ha).IsPath := (p.cons ha).isPath_of_length_eq_dist
    (by simp [SimpleGraph.Walk.length_cons, hp, hda])
  have hqb : (q.cons hb).IsPath := (q.cons hb).isPath_of_length_eq_dist
    (by simp [SimpleGraph.Walk.length_cons, hq, hdb])
  have he := (ht.existsUnique_path v root).unique hpa hqb
  simpa only [SimpleGraph.Walk.snd_cons] using congrArg SimpleGraph.Walk.snd he

private theorem leaf_separates {V : Type*} [Fintype V] {G : SimpleGraph V} (ht : G.IsTree)
    {x y : V} (hxy : x ≠ y) : ∃ z, (∃! w, G.Adj z w) ∧ G.dist z x ≠ G.dist z y := by
  classical
  let branch : Finset V := Finset.univ.filter fun v => G.dist v y = G.dist v x + G.dist x y
  have hx : x ∈ branch := by simp [branch]
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image branch (fun v => G.dist v y) ⟨x, hx⟩
  have hzdist := (Finset.mem_filter.mp hz).2
  have hxypos := ht.connected.pos_dist_of_ne hxy
  have hzy : z ≠ y := by
    intro he
    subst z
    simp at hzdist
    omega
  have hinward (w : V) (hw : G.Adj z w) :
      G.dist z y = G.dist w y + 1 := by
    rcases ht.dist_eq_dist_add_one_of_adj y hw with h | h
    · simpa only [G.dist_comm (u := y) (v := z), G.dist_comm (u := y) (v := w)] using h
    · simp only [G.dist_comm (u := y) (v := z), G.dist_comm (u := y) (v := w)] at h
      exfalso
      have htri : G.dist w y ≤ G.dist w x + G.dist x y := ht.connected.dist_triangle
      have htri' : G.dist w x ≤ G.dist z x + 1 := by
        have ht' : G.dist w x ≤ G.dist w z + G.dist z x := ht.connected.dist_triangle
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hw.symm] at ht'
        omega
      have hw' : w ∈ branch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      have hm : G.dist w y ≤ G.dist z y := hmax w hw'
      omega
  have hzleaf : ∃! w, G.Adj z w := by
    obtain ⟨p, _⟩ := ht.connected.exists_walk_length_eq_dist z y
    cases p with
    | nil => exact (hzy rfl).elim
    | cons hadj q =>
        exact ⟨_, hadj, fun _ hw => inward_unique ht hw hadj (hinward _ hw) (hinward _ hadj)⟩
  exact ⟨z, hzleaf, by omega⟩

end OMA.S_arxiv_2105_09806

open OMA.S_arxiv_2105_09806 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_09806.main := by
  intro V _ _ G _ j _ ht hj
  subst hj
  refine ⟨fun i => ((Finset.univ.filter (fun v : V => G.degree v = 1)).equivFin.symm i : V), ?_⟩
  intro x y hxy
  by_contra hne
  obtain ⟨z, ⟨w, hw, hu⟩, hz⟩ := leaf_separates ht hne
  have hzl : z ∈ Finset.univ.filter (fun v : V => G.degree v = 1) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
    refine ⟨w, ?_⟩
    ext u
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    exact ⟨fun h => hu u h, fun h => h ▸ hw⟩
  have h := congrFun hxy ((Finset.univ.filter (fun v : V => G.degree v = 1)).equivFin ⟨z, hzl⟩)
  simp only [Equiv.symm_apply_apply] at h
  exact hz h
