import OMAStatements.S_mo_155630

namespace OMA.S_mo_155630
open SimpleGraph Finset
open scoped Classical

private theorem twoConnected {V : Type} {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hm : ∀ v, v ∈ c.support) : TwoConn G := by
  classical
  letI : Nonempty V := ⟨u⟩
  refine ⟨⟨fun x y => (show G.Reachable x y from ⟨(c.takeUntil x (hm x)).reverse.append (c.takeUntil y (hm y))⟩)⟩, fun v => ?_⟩
  let p := c.rotate v (hm v)
  have hp : p.IsCycle := hc.rotate _
  have hpm (w : V) : w ∈ p.support := (Walk.mem_support_rotate_iff _ _ _).mpr (hm w)
  have hs : {w | w ∈ p.tail.dropLast.support} = ({v}ᶜ : Set V) := by
    ext w
    change w ∈ p.tail.dropLast.support ↔ w ≠ v
    have hn : ¬ p.tail.Nil := by
      have hl := hp.three_le_length
      have h := Walk.length_tail_add_one hp.not_nil
      intro hnil
      have hz := Walk.length_eq_zero_iff.mpr hnil
      omega
    have hns := hp.isPath_tail.support_nodup
    have hsup := Walk.support_dropLast_concat (p := p.tail) hn
    constructor
    · intro hw he
      subst w
      have h' := hns
      rw [← hsup, List.nodup_append] at h'
      exact h'.2.2 v hw v (by simp) rfl
    · intro hw
      have h' : w ∈ p.tail.support := by
        rw [Walk.support_tail_of_not_nil _ hp.not_nil]
        exact ((Walk.mem_support_iff p).mp (hpm w)).resolve_left hw
      rw [← hsup, List.mem_append] at h'
      exact h'.resolve_right (by simpa using hw)
  rw [← hs]
  exact Walk.connected_induce_support _

private theorem allEdges {V : Type} [Finite V] {G : SimpleGraph V}
    (hr : G.IsCycles) (hcon : G.Connected) {v : V} (c : G.Walk v v) (hc : c.IsCycle) :
    ∀ e ∈ G.edgeSet, e ∈ c.edges := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : G.LocallyFinite := fun _ => Set.toFinite _ |>.fintype
  have aux {a b : V} (p : G.Walk a b) : b ∈ c.toSubgraph.verts → a ∈ c.toSubgraph.verts := by
    induction p with
    | nil => exact id
    | cons hadj p ih =>
      intro hv
      exact c.toSubgraph.edge_vert ((hc.adj_toSubgraph_iff_of_isCycles hr (ih hv) _).mpr hadj.symm).symm
  have hv (x : V) : x ∈ c.toSubgraph.verts := by
    obtain ⟨p⟩ := hcon x v
    exact aux p (c.mem_verts_toSubgraph.mpr c.start_mem_support)
  intro e he
  induction e with
  | h x y =>
    exact Walk.adj_toSubgraph_iff_mem_edges.mp
      ((hc.adj_toSubgraph_iff_of_isCycles hr (hv x) y).mpr (show G.Adj x y from he))

private theorem cycleInfo (n : ℕ) :
    (cycleGraph (n+3)).IsCycles ∧ TwoConn (cycleGraph (n+3)) ∧ (cycleGraph (n+3)).edgeFinset.card = n+3 := by
  classical
  let G := cycleGraph (n+3)
  have hdeg (x : Fin (n+3)) : G.degree x = 2 := cycleGraph_degree_three_le
  have ht : ∀ v, v ∈ (cycleGraph.cycle n).support := by
    let T := (cycleGraph.cycle n).support.tail.toFinset
    have hT : T.card = n+3 := by
      rw [List.toFinset_card_of_nodup cycleGraph.isCycle_cycle.support_nodup,
        List.length_tail, Walk.length_support, cycleGraph.length_cycle]
      omega
    have hU : T = univ := eq_of_subset_of_card_le (subset_univ T) (by simpa [hT])
    intro v
    have hv : v ∈ T := hU ▸ mem_univ v
    exact List.mem_of_mem_tail (List.mem_toFinset.mp hv)
  refine ⟨?_, twoConnected (c := cycleGraph.cycle n) cycleGraph.isCycle_cycle ht, ?_⟩
  · intro x _
    change (G.neighborSet x).ncard = 2
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def]
    exact hdeg x
  · change G.edgeFinset.card = n+3
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, Fintype.card_fin, card_univ, smul_eq_mul] at h
    omega

private theorem graphEq {V : Type}  (G : SimpleGraph V) [Fintype G.edgeSet]
    (B : Finset (Sym2 V)) : fromEdgeSet ((G.edgeFinset \ B : Finset (Sym2 V)) : Set (Sym2 V)) =
      G.deleteEdges (B : Set (Sym2 V)) := by
  ext u v
  simp only [fromEdgeSet_adj, coe_sdiff, coe_edgeFinset, deleteEdges_adj, Set.mem_sdiff, mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

private theorem goodUnique {V : Type} [Finite V]  (G : SimpleGraph V)
    [Fintype G.edgeSet] (hr : G.IsCycles) (hc : G.Connected) {B S : Finset (Sym2 V)} (hB : B ⊆ G.edgeFinset)
    (hS : S ∈ good G.edgeFinset B) : B.card = 1 ∧ S = G.edgeFinset \ B := by
  classical
  obtain ⟨hs, hDS, u, v, hb, hR⟩ := mem_filter.mp hS
  have hS' := mem_powerset.mp hs
  have hE : s(u,v) ∈ G.edgeFinset := hB hb
  have huv : G.Adj u v := mem_edgeFinset.mp hE
  have hd : s(u,v) ∉ S := fun he => Finset.disjoint_left.mp hDS hb he
  obtain ⟨p⟩ := hR
  have hle : fromEdgeSet (S : Set (Sym2 V)) ≤ G := by
    rw [← fromEdgeSet_edgeSet G, ← coe_edgeFinset]
    exact fromEdgeSet_mono hS'
  have he (e : Sym2 V) (he : e ∈ (p.mapLe hle).edges) : e ∈ S := by
    have h' : e ∈ p.edges := by simpa using he
    have hh := p.edges_subset_edgeSet h'
    rw [edgeSet_fromEdgeSet] at hh
    exact hh.1
  let hp : G.Walk u v := (p.mapLe hle).toPath
  have hpS (e : Sym2 V) (he' : e ∈ hp.edges) : e ∈ S := he e (Walk.edges_toPath_subset_edges _ he')
  let c := Walk.cons huv.symm hp
  have hcyc : c.IsCycle := by
    apply Path.cons_isCycle
    intro he'
    exact hd (hpS _ (by simpa [Sym2.eq_swap] using he'))
  have cover (e : Sym2 V) (he' : e ∈ G.edgeFinset) : e = s(u,v) ∨ e ∈ S := by
    have hw := allEdges hr hc c hcyc e (mem_edgeFinset.mp he')
    simp only [c, Walk.edges_cons, List.mem_cons] at hw
    exact hw.imp (by simpa [Sym2.eq_swap]) (hpS e)
  have hsingleton : B = {s(u,v)} := by
    ext e
    simp only [mem_singleton]
    exact ⟨fun h => (cover e (hB h)).resolve_right (Finset.disjoint_left.mp hDS h), fun h => h ▸ hb⟩
  refine ⟨by simp [hsingleton], subset_antisymm ?_ ?_⟩
  · intro e he'; exact mem_sdiff.mpr ⟨hS' he', fun h => Finset.disjoint_left.mp hDS h he'⟩
  · intro e he'; exact (cover e (mem_sdiff.mp he').1).resolve_left (by simpa [hsingleton] using (mem_sdiff.mp he').2)

private theorem memGood {V : Type} {E B S : Finset (Sym2 V)} :
    S ∈ good E B ↔ S ⊆ E ∧ Disjoint B S ∧
      ∃ u v : V, s(u,v) ∈ B ∧ (fromEdgeSet (S : Set (Sym2 V))).Reachable u v := by
  classical
  simp only [good, mem_filter, mem_powerset]

private theorem uniqueS {V : Type} [d : DecidableEq V] (E B S : Finset (Sym2 V))
    (h : S = @SDiff.sdiff _ (@Finset.instSDiff _ (@Sym2.instDecidableEq V (fun a b => Classical.propDecidable (a = b)))) E B) :
    S = E \ B := by
  ext x
  rw [h]
  simp only [mem_sdiff]

set_option maxHeartbeats 1000000 in
private theorem cycleP (n : ℕ) : let G := cycleGraph (n+3)
    TwoConn G ∧ ∀ B ⊆ G.edgeFinset,
      probability G.edgeFinset B = if B.card = 1 then 1/(2:ℝ)^(n+3) else 0 := by
  classical
  intro G
  obtain ⟨hr, hc, hcard⟩ := cycleInfo n
  have hcard' : G.edgeFinset.card = n+3 := hcard
  refine ⟨hc, fun B hB => ?_⟩
  unfold probability
  by_cases h : B.card = 1
  · obtain ⟨e, rfl⟩ := card_eq_one.mp h
    have hp : good G.edgeFinset {e} = {G.edgeFinset \ {e}} := by
      ext S
      simp only [mem_singleton]
      constructor
      · exact fun hS => uniqueS _ _ _ (goodUnique G hr hc.1 hB hS).2
      · rintro rfl
        apply memGood.mpr
        refine ⟨sdiff_subset, disjoint_sdiff, ?_⟩
        obtain ⟨u,v⟩ := e
        refine ⟨u,v,mem_singleton_self _,?_⟩
        have huv : G.Adj u v := mem_edgeFinset.mp (hB (mem_singleton_self _))
        have hh : fromEdgeSet ((G.edgeFinset \ {s(u,v)} : Finset (Sym2 (Fin (n+3)))) : Set _) =
            G.deleteEdges {s(u,v)} := by
          ext a b
          simp only [fromEdgeSet_adj, coe_sdiff, coe_edgeFinset, coe_singleton, deleteEdges_adj,
            Set.mem_sdiff, mem_edgeSet]
          exact ⟨fun h => h.1, fun h => ⟨h,h.1.ne⟩⟩
        rw [hh]
        exact hr.reachable_deleteEdges huv
    simp [hcard', hp]
  · have hp : good G.edgeFinset B = ∅ := eq_empty_iff_forall_notMem.mpr fun S hS =>
      h (goodUnique G hr hc.1 hB hS).1
    simp [h, hp]

private theorem structural (V : Type) (E B W : Finset (Sym2 V)) (hB : B ⊆ E) (hW : W ⊆ E)
    (hD : Disjoint B W)
    (hP : ∃ u v : V, s(u,v) ∈ B ∧ (fromEdgeSet (W : Set (Sym2 V))).Reachable u v) :
    1 / (2:ℝ)^(B.card+W.card) ≤ probability E B := by
  classical
  obtain ⟨u,v,he,hR⟩ := hP
  let C := E \ (B ∪ W)
  have inj : Set.InjOn (fun S : Finset (Sym2 V) => S ∪ W) C.powerset := by
    intro S hS T hT heq
    have dis (U : Finset (Sym2 V)) (hU : U ∈ C.powerset) : (U ∪ W) \ W = U := by
      have h := mem_powerset.mp hU
      ext x
      have hh : x ∈ U → x ∉ W := fun hx hw => (mem_sdiff.mp (h hx)).2 (mem_union_right _ hw)
      simp only [mem_sdiff, mem_union]
      tauto
    exact (dis S hS).symm.trans ((congrArg (fun R : Finset (Sym2 V) => R \ W) heq).trans (dis T hT))
  have bound : 2^C.card ≤ (good E B).card := by
    rw [← card_powerset]
    apply card_le_card_of_injOn (fun S => S ∪ W) _ inj
    intro S hS
    have hh := mem_powerset.mp hS
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hh.trans sdiff_subset) hW), ?_, u,v,he,?_⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases mem_union.mp hy with hy | hy
      · exact (mem_sdiff.mp (hh hy)).2 (mem_union_left _ hx)
      · exact Finset.disjoint_left.mp hD hx hy
    · exact hR.mono (fromEdgeSet_mono fun _ hx => mem_union_right _ hx)
  have hE : E.card = C.card + (B.card+W.card) := by
    dsimp [C]
    rw [card_sdiff_of_subset (union_subset hB hW), card_union_of_disjoint hD]
    have := card_le_card (union_subset hB hW)
    have hd := card_union_of_disjoint hD
    omega
  unfold probability
  have hden : 0 < (2:ℝ)^E.card := by positivity
  rw [le_div_iff₀ hden]
  conv_lhs => rhs; rw [hE, pow_add]
  have hnz : (2:ℝ)^(B.card+W.card) ≠ 0 := by positivity
  calc
    1 / (2:ℝ)^(B.card+W.card) * ((2:ℝ)^C.card * (2:ℝ)^(B.card+W.card)) = (2:ℝ)^C.card := by
      field_simp
    _ ≤ (good E B).card := by exact_mod_cast bound

end OMA.S_mo_155630

open OMA.S_mo_155630 in
theorem OMA.solution : type_of% @OMA.S_mo_155630.main := ⟨cycleP, structural⟩
