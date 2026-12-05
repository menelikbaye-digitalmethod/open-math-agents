import OMAStatements.S_mo_330734

-- Credit: @Ha-Yo-Han

/-!
# Alternating colors along an Euler trail

In a monochromatic induced subgraph at most one edge in every block of four
consecutive trail edges is present. Two edges of the same color in one block
would force the intervening edge of the opposite color. Hence a graph admitting
an Euler trail with at most `4*(m-1)` edges satisfies the required bound.

Graphs with fewer than `2*m-1` edges admit a balanced coloring. At equality,
some edge has an additional incident edge at each endpoint. Put those two outer
edges in a color class of size `m` and the middle edge in its complement.
Every induced subgraph containing that entire color class also contains the
middle edge. With exactly `2*m` edges, there is a trail of four distinct edges:
alternate its colors, then balance both color classes. The two edges in either
color force an intervening edge in the other color. The remaining non-Eulerian
and higher-density cases are H1 and H2.
-/

namespace OMA.R_mo_330734_R2

open OMA.S_mo_330734

/-- Two red edges force the presence of a blue edge in any induced set containing them. -/
theorem color_of_forced_edge {α : Type*} [DecidableEq α] {m : ℕ} (hm : 2 ≤ m)
    (E : Finset α) (hE : E.card = 2 * m - 1)
    {a b c : α} (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ color : α → Bool, ∀ T ⊆ E, m ≤ T.card → (a ∈ T → b ∈ T → c ∈ T) →
      ∃ i ∈ T, ∃ j ∈ T, color i ≠ color j := by
  have hab : ({a, b} : Finset α) ⊆ E.erase c := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact Finset.mem_erase.mpr ⟨hac, ha⟩
    · obtain rfl := Finset.mem_singleton.mp he
      exact Finset.mem_erase.mpr ⟨hbc, hb⟩
  have hsmall : ({a, b} : Finset α).card ≤ m := by
    exact (Finset.card_le_two).trans hm
  have hlarge : m ≤ (E.erase c).card := by rw [Finset.card_erase_of_mem hc, hE]; omega
  obtain ⟨R, habR, hRE, hR⟩ := Finset.exists_subsuperset_card_eq hab hsmall hlarge
  have hsub : R ⊆ E := hRE.trans (Finset.erase_subset _ _)
  have hcR : c ∉ R := fun hc' => (Finset.mem_erase.mp (hRE hc')).1 rfl
  refine ⟨fun e => decide (e ∈ R), ?_⟩
  intro T hTE hT hforce
  have hred : ∃ i ∈ T, i ∈ R := by
    by_contra! hn
    have hpart : T ⊆ E \ R := fun e he => Finset.mem_sdiff.mpr ⟨hTE he, hn e he⟩
    have hcard := Finset.card_le_card hpart
    rw [Finset.card_sdiff_of_subset hsub, hE, hR] at hcard
    omega
  have hblue : ∃ j ∈ T, j ∉ R := by
    by_contra! hn
    have heq : T = R := Finset.eq_of_subset_of_card_le hn (by omega)
    subst T
    exact hcR (hforce (habR (by simp)) (habR (by simp)))
  obtain ⟨i, hi, hiR⟩ := hred
  obtain ⟨j, hj, hjR⟩ := hblue
  exact ⟨i, hi, j, hj, by simp [hiR, hjR]⟩

private theorem graph_incident_triple {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V ≤ G.edgeFinset.card) :
    ∃ u v x y, G.Adj u v ∧ G.Adj u x ∧ G.Adj v y ∧ x ≠ v ∧ y ≠ u := by
  classical
  by_contra hbad
  have leaf : ∀ e : G.edgeFinset, ∃ u v : V,
      (e : Sym2 V) = s(u, v) ∧ G.Adj u v ∧ ∀ z, G.Adj u z → z = v := by
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      by_cases h : ∀ z, G.Adj u z → z = v
      · exact ⟨u, v, rfl, huv, h⟩
      · push Not at h
        obtain ⟨x, hx, hne⟩ := h
        refine ⟨v, u, Sym2.eq_swap, huv.symm, ?_⟩
        intro y hy
        by_contra hne'
        exact hbad ⟨u, v, x, y, huv, hx, hy, hne, hne'⟩
  choose f g hpair hadj hleaf using leaf
  have hinj : Function.Injective f := by
    intro a b h
    have h' : g b = g a := hleaf a _ (h ▸ hadj b)
    apply Subtype.ext
    rw [hpair a, hpair b, h, h']
  have hc : Fintype.card V ≤ Fintype.card G.edgeFinset := by
    rw [Fintype.card_coe]
    exact hcard
  have hsur := ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective _ hinj) hc⟩).2
  obtain ⟨a, _⟩ := hsur (Classical.arbitrary V)
  obtain ⟨b, hb⟩ := hsur (g a)
  have ha : f a = g b := hleaf b _ (hb ▸ (hadj a).symm)
  have hab : a = b := by
    apply Subtype.ext
    rw [hpair a, hpair b, hb, ← ha, Sym2.eq_swap]
  exact (hadj a).ne ((congrArg f hab).trans hb)

theorem color_graph_of_adjacent_edges {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hedges : G.edgeFinset.card = 2 * m - 1) {u v x y : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y) (hxv : x ≠ v) (hyu : y ≠ u) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ i ∈ inducedEdges G S, ∃ j ∈ inducedEdges G S, color i ≠ color j := by
  have hx : s(u, x) ≠ s(u, v) := by
    intro he
    have hv : v ∈ s(u, x) := he ▸ Sym2.mem_mk_right u v
    simp [huv.ne.symm, hxv.symm] at hv
  have hy : s(v, y) ≠ s(u, v) := by
    intro he
    have hu : u ∈ s(v, y) := he ▸ Sym2.mem_mk_left u v
    simp [huv.ne, hyu.symm] at hu
  obtain ⟨color, hc⟩ := color_of_forced_edge hm G.edgeFinset hedges
    (a := s(u,x)) (b := s(v,y)) (c := s(u,v))
    (by simpa using hux) (by simpa using hvy) (by simpa using huv) hx hy
  refine ⟨color, fun S hS => hc _ (Finset.filter_subset _ _) hS ?_⟩
  intro hred₁ hred₂
  have hu : u ∈ S := (Finset.mem_filter.mp hred₁).2 u (Sym2.mem_mk_left _ _)
  have hv : v ∈ S := (Finset.mem_filter.mp hred₂).2 v (Sym2.mem_mk_left _ _)
  exact Finset.mem_filter.mpr ⟨by simpa using huv, fun w hw => by
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu
    · exact hv⟩

theorem edge_count_boundary (m : ℕ) (hm : 1 ≤ m)
    (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj]
    (he : G.edgeFinset.card = 2*m-1) :
    ∃ color : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
      m ≤ (inducedEdges G S).card →
        ∃ i ∈ inducedEdges G S, ∃ j ∈ inducedEdges G S, color i ≠ color j := by
  have : NeZero (2*m-1) := ⟨by omega⟩
  obtain ⟨u,v,x,y,huv,hux,hvy,hxv,hyu⟩ := graph_incident_triple G (by simp [he])
  by_cases hm' : 2 ≤ m
  · exact color_graph_of_adjacent_edges G hm' he huv hux hvy hxv hyu
  · obtain rfl : m = 1 := by omega
    exact (huv.ne (Fin.ext (by omega))).elim

theorem color_sparse {V : Type} [Fintype V] [DecidableEq V] (m : ℕ) (hm : 1 ≤ m) (G : SimpleGraph V)
    [DecidableRel G.Adj] (he : G.edgeFinset.card ≤ 2*(m-1)) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V,
      m ≤ (inducedEdges G S).card →
        ∃ i ∈ inducedEdges G S, ∃ j ∈ inducedEdges G S, color i ≠ color j := by
  classical
  obtain ⟨R, hRE, hR⟩ := Finset.exists_subset_card_eq (s := G.edgeFinset)
    (min_le_left G.edgeFinset.card (m-1))
  refine ⟨fun e => decide (e ∈ R), ?_⟩
  intro S hS
  have hsub : inducedEdges G S ⊆ G.edgeFinset := Finset.filter_subset _ _
  have hred : ∃ i ∈ inducedEdges G S, i ∈ R := by
    by_contra! hn
    have h : inducedEdges G S ⊆ G.edgeFinset \ R :=
      fun e he => Finset.mem_sdiff.mpr ⟨hsub he, hn e he⟩
    have hc := Finset.card_le_card h
    rw [Finset.card_sdiff_of_subset hRE, hR] at hc
    omega
  have hblue : ∃ i ∈ inducedEdges G S, i ∉ R := by
    by_contra! hn
    have hc := Finset.card_le_card hn
    omega
  obtain ⟨i, hi, hiR⟩ := hred
  obtain ⟨j, hj, hjR⟩ := hblue
  exact ⟨i, hi, j, hj, by simp [hiR, hjR]⟩

/-- In an alternating trail, the indices of edges induced by a monochromatic vertex set
map injectively to consecutive blocks of four. -/
theorem trail_index_bound {V : Type*} [DecidableEq V] (v : ℕ → V) (L : ℕ) (S : Finset V)
    (p : ℕ) (hmono : ∀ i < L, v i ∈ S → v (i+1) ∈ S → i % 2 = p) :
    ((Finset.range L).filter (fun i => v i ∈ S ∧ v (i+1) ∈ S)).card ≤ (L+3)/4 := by
  have separate {i j : ℕ} (hi : i < L) (hj : j < L) (hlt : i < j)
      (hu : v i ∈ S ∧ v (i+1) ∈ S) (hv : v j ∈ S ∧ v (j+1) ∈ S) : i/4 ≠ j/4 := by
    intro he
    have pi := hmono i hi hu.1 hu.2
    have pj := hmono j hj hv.1 hv.2
    have hgap : j = i+1+1 := by omega
    have pm := hmono (i+1) (by omega) hu.2 (hgap ▸ hv.1)
    omega
  rw [← Finset.card_range ((L+3)/4)]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i/4)
  · intro i hi
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply Finset.mem_range.mpr
    change i/4 < (L+3)/4
    omega
  · intro i hi j hj he
    obtain ⟨hi, hu⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hv⟩ := Finset.mem_filter.mp hj
    replace hi := Finset.mem_range.mp hi
    replace hj := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (separate hi hj h hu hv he)
    · exact h
    · exact False.elim (separate hj hi h hv hu he.symm)

/-- Alternating colors on an edge-injective trail ensure that every monochromatic
induced set has at most `ceil (L/4)` edges. -/
theorem color_of_edge_trail {V : Type*} [Fintype V] [DecidableEq V] (v : ℕ → V) (L : ℕ)
    (E : Finset (Sym2 V))
    (hE : E = (Finset.range L).image (fun i => s(v i, v (i+1))))
    (hinj : Set.InjOn (fun i : ℕ => s(v i, v (i+1))) (Set.Iio L)) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V,
      (L+3)/4 < (E.filter (fun e => ∀ z ∈ e, z ∈ S)).card →
      ∃ a ∈ E.filter (fun e => ∀ z ∈ e, z ∈ S),
        ∃ b ∈ E.filter (fun e => ∀ z ∈ e, z ∈ S), color a ≠ color b := by
  classical
  let edge := fun i : ℕ => s(v i, v (i+1))
  let R := ((Finset.range L).filter (fun i => i%2=0)).image edge
  let color := fun e : Sym2 V => decide (e ∈ R)
  have parity {i : ℕ} (hi : i<L) : color (edge i) = decide (i%2=0) := by
    have hiff : edge i ∈ R ↔ i%2=0 := by
      constructor
      · intro h
        obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
        obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hj
        exact (hinj (Finset.mem_range.mp hj) hi he) ▸ hp
      · intro h
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,h⟩,rfl⟩
    by_cases h : i%2=0 <;> simp [color,hiff,h]
  refine ⟨color, ?_⟩
  intro S hsize
  let T := E.filter (fun e => ∀ z ∈ e, z ∈ S)
  let I := (Finset.range L).filter (fun i => v i ∈ S ∧ v (i+1) ∈ S)
  have member {i : ℕ} (hi : i < L) (ha : v i ∈ S) (hb : v (i+1) ∈ S) : edge i ∈ T := by
    refine Finset.mem_filter.mpr ⟨hE ▸ Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩, ?_⟩
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ha
    · exact hb
  have hTI : T ⊆ I.image edge := by
    intro e he
    obtain ⟨he,hs⟩ := Finset.mem_filter.mp he
    rw [hE] at he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,
      hs _ (Sym2.mem_mk_left _ _),hs _ (Sym2.mem_mk_right _ _)⟩,rfl⟩
  have hcard : T.card ≤ I.card := (Finset.card_le_card hTI).trans Finset.card_image_le
  change (L+3)/4 < T.card at hsize
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hsize)
  by_contra! hbad
  have same {i : ℕ} (hi : i<L) (hx : v i ∈ S) (hy : v (i+1) ∈ S) :
      decide (i%2=0) = color a := (parity hi).symm.trans (hbad _ (member hi hx hy) _ ha)
  have hbound : I.card ≤ (L+3)/4 := by
    cases hc : color a with
    | true =>
      apply trail_index_bound v L S 0
      intro i hi hx hy
      simpa [hc] using same hi hx hy
    | false =>
      apply trail_index_bound v L S 1
      intro i hi hx hy
      have hne : i%2 ≠ 0 := by simpa [hc] using same hi hx hy
      omega
  omega

/-- A graph admitting an Euler trail can be colored with monochromatic induced edge
count at most one quarter of the number of edges, rounded up. -/
theorem color_of_euler_trail {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (p : G.Walk u v) (hp : p.IsEulerian) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V,
      (G.edgeFinset.card+3)/4 < (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card →
      ∃ a ∈ G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S),
        ∃ b ∈ G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S), color a ≠ color b := by
  have hlen : G.edgeFinset.card = p.length := by
    rw [← hp.edgesFinset_eq]
    exact p.length_edges
  rw [hlen]
  apply color_of_edge_trail p.getVert p.length G.edgeFinset
  · ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      simpa only [Finset.mem_image, Finset.mem_range, G.mem_edgeFinset, ← hp.mem_edges_iff]
        using (p.mk_mem_edges_iff_exists (u' := x) (v' := y))
  · intro i hi j hj h
    have hi' : i < p.edges.length := by simpa only [p.length_edges,Set.mem_Iio] using hi
    have hj' : j < p.edges.length := by simpa only [p.length_edges,Set.mem_Iio] using hj
    apply (hp.isTrail.edges_nodup.getElem_inj_iff (hi := hi') (hj := hj')).mp
    simpa only [SimpleGraph.Walk.getElem_edges] using h

/-- Peeling off the vertices of degree at most one leaves a vertex with three
neighbors if the original graph has more edges than vertices. -/
private theorem three_nonleaf_neighbors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fintype.card V < G.edgeFinset.card) :
    ∃ u, 2 < ((G.neighborFinset u).filter (fun w => 2 ≤ G.degree w)).card := by
  classical
  let N := fun u => (G.neighborFinset u).filter (fun w => 2 ≤ G.degree w)
  have balance : ∑ u, (N u).card = ∑ v, if 2 ≤ G.degree v then G.degree v else 0 := by
    simp only [N, SimpleGraph.neighborFinset_eq_filter,Finset.filter_filter,Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : 2 ≤ G.degree v
    · simp only [hv,and_true,if_true]
      rw [← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro u _
      simp only [G.adj_comm]
    · simp [hv]
  by_contra! hn
  have bound (u) : (N u).card + (if 2 ≤ G.degree u then 0 else G.degree u) ≤ 2 := by
    have hs := hn u
    by_cases hu : 2 ≤ G.degree u
    · simpa [hu,N] using hs
    · have hsmall : (N u).card ≤ G.degree u := Finset.card_le_card (Finset.filter_subset _ _)
      simp only [hu,if_false]
      omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun u _ => bound u)
  rw [Finset.sum_add_distrib,balance,← Finset.sum_add_distrib] at hs
  have hdeg (v : V) : (if 2 ≤ G.degree v then G.degree v else 0) +
      (if 2 ≤ G.degree v then 0 else G.degree v) = G.degree v := by split <;> simp_all
  simp only [hdeg,G.sum_degrees_eq_twice_card_edges,Finset.sum_const,Finset.card_univ,
    Nat.nsmul_eq_mul] at hs
  omega

/-- There is an open or closed trail of four edges, given as four distinct unordered pairs. -/
theorem exists_four_edge_trail {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V < G.edgeFinset.card) :
    ∃ a b c d e, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧
      [s(a,b),s(b,c),s(c,d),s(d,e)].Nodup := by
  classical
  obtain ⟨c,hc⟩ := three_nonleaf_neighbors G h
  let N := (G.neighborFinset c).filter (fun w => 2 ≤ G.degree w)
  change 2 < N.card at hc
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hcb := (G.mem_neighborFinset c b).mp (Finset.mem_filter.mp hb).1
  have other (w : V) (hw : w ∈ N) : ∃ t, G.Adj w t ∧ t ≠ c := by
    have hs : ({c} : Finset V).card < (G.neighborFinset w).card := by
      have hd := (Finset.mem_filter.mp hw).2
      rw [Finset.card_singleton,G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨t,ht,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
    exact ⟨t,(G.mem_neighborFinset w t).mp ht,by simpa using hn⟩
  obtain ⟨a,hba,hac⟩ := other b hb
  have htwo : ({b,a} : Finset V).card < N.card := Finset.card_le_two.trans_lt hc
  obtain ⟨d,hd,hdba⟩ := Finset.exists_mem_notMem_of_card_lt_card htwo
  have hcd := (G.mem_neighborFinset c d).mp (Finset.mem_filter.mp hd).1
  obtain ⟨e,hde,hec⟩ := other d hd
  refine ⟨a,b,c,d,e,hba.symm,hcb.symm,hcd,hde,?_⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hdba
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,Sym2.eq_iff]
  grind [SimpleGraph.Adj.ne]

private theorem color_of_two_forced_edges {α : Type*} [DecidableEq α] (E : Finset α)
    {m : ℕ} (hm : 2 ≤ m) (hE : E.card = 2*m) {a b c d : α}
    (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) (hd : d ∈ E) (hn : [a,b,c,d].Nodup) :
    ∃ color : α → Bool, ∀ T ⊆ E, m ≤ T.card →
      (a ∈ T → c ∈ T → b ∈ T) → (b ∈ T → d ∈ T → c ∈ T) →
      ∃ i ∈ T, ∃ j ∈ T, color i ≠ color j := by
  let F : Finset α := {b,d}
  have hFE : F ⊆ E := by
    intro x hx
    rcases (show x = b ∨ x = d by simpa [F] using hx) with rfl | rfl
    · exact hb
    · exact hd
  have hAC : ({a,c} : Finset α) ⊆ E \ F := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false] at hn
    simp [F]; grind
  have hsmall : ({a,c} : Finset α).card ≤ m := Finset.card_le_two.trans hm
  have hlarge : m ≤ (E \ F).card := by
    rw [Finset.card_sdiff_of_subset hFE,hE]
    have hF : F.card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨R, hACR, hRE, hr⟩ := Finset.exists_subsuperset_card_eq hAC hsmall hlarge
  have hre : R ⊆ E := hRE.trans Finset.sdiff_subset
  have han : a ∈ R := hACR (by simp)
  have hcn : c ∈ R := hACR (by simp)
  have excluded {z} (hz : z ∈ F) : z ∉ R := fun he => (Finset.mem_sdiff.mp (hRE he)).2 hz
  have hbn : b ∉ R := excluded (by simp [F])
  have hdn : d ∉ R := excluded (by simp [F])
  have hcomp : (E\R).card = m := by rw [Finset.card_sdiff_of_subset hre,hE,hr]; omega
  refine ⟨fun e => decide (e ∈ R),?_⟩
  intro T hTE hT hred hblue
  have hredmem : ∃ i ∈ T, i ∈ R := by
    by_contra! h
    have hs : T ⊆ E\R := fun z hz => Finset.mem_sdiff.mpr ⟨hTE hz,h z hz⟩
    have heq : T = E\R := Finset.eq_of_subset_of_card_le hs (by omega)
    subst T
    have hc' := hblue (Finset.mem_sdiff.mpr ⟨hb,hbn⟩) (Finset.mem_sdiff.mpr ⟨hd,hdn⟩)
    exact (Finset.mem_sdiff.mp hc').2 hcn
  have hbluemem : ∃ i ∈ T, i ∉ R := by
    by_contra! h
    have heq : T = R := Finset.eq_of_subset_of_card_le h (by omega)
    subst T
    exact hbn (hred han hcn)
  obtain ⟨i,hi,hir⟩ := hredmem
  obtain ⟨j,hj,hjr⟩ := hbluemem
  exact ⟨i,hi,j,hj,by simp [hir,hjr]⟩

theorem color_graph_of_twice_threshold {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hvert : Fintype.card V < G.edgeFinset.card) (hedges : G.edgeFinset.card = 2*m) :
    ∃ color : Sym2 V → Bool, ∀ S : Finset V,
      m ≤ (G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S)).card →
      ∃ a ∈ G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S),
        ∃ b ∈ G.edgeFinset.filter (fun e => ∀ z ∈ e, z ∈ S), color a ≠ color b := by
  obtain ⟨a,b,c,d,e,hab,hbc,hcd,hde,hn⟩ := exists_four_edge_trail G hvert
  obtain ⟨color,h⟩ := color_of_two_forced_edges G.edgeFinset hm hedges
    (by simpa using hab) (by simpa using hbc) (by simpa using hcd) (by simpa using hde) hn
  refine ⟨color,fun S hs => h _ (Finset.filter_subset _ _) hs ?_ ?_⟩
  · intro h1 h3
    have hb := (Finset.mem_filter.mp h1).2 b (Sym2.mem_mk_right _ _)
    have hc := (Finset.mem_filter.mp h3).2 c (Sym2.mem_mk_left _ _)
    exact Finset.mem_filter.mpr ⟨by simpa using hbc, by simpa [Sym2.ball] using And.intro hb hc⟩
  · intro h2 h4
    have hc := (Finset.mem_filter.mp h2).2 c (Sym2.mem_mk_right _ _)
    have hd := (Finset.mem_filter.mp h4).2 d (Sym2.mem_mk_left _ _)
    exact Finset.mem_filter.mpr ⟨by simpa using hcd, by simpa [Sym2.ball] using And.intro hc hd⟩

private theorem euler_within_budget {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (he : G.edgeFinset.card ≤ 4*(m-1)) {u v : V} (p : G.Walk u v) (hp : p.IsEulerian) :
    ∃ c : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f := by
  obtain ⟨c, hc⟩ := color_of_euler_trail G p hp
  refine ⟨c, fun S hS => hc S ?_⟩
  change (G.edgeFinset.card+3)/4 < (inducedEdges G S).card
  omega

private theorem twice_threshold {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hn : Fintype.card V < G.edgeFinset.card) (he : G.edgeFinset.card = 2*m) :
    ∃ c : Sym2 V → Bool, ∀ S : Finset V, m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f :=
  color_graph_of_twice_threshold G hm hn he

/-! The remaining cases separate the graphs which fall in the edge budget for
alternating along an Euler trail from those which exceed that budget. -/

/-- Graphs in the intermediate density range without a single Euler trail. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
  2*m < G.edgeFinset.card → G.edgeFinset.card ≤ 4*(m-1) →
  (∀ u v, ∀ p : G.Walk u v, ¬ p.IsEulerian) →
  ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
    m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

/-- Graphs above the four-edges-per-block threshold for an alternating Euler trail. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin (2*m-1))) [DecidableRel G.Adj],
  4*(m-1) < G.edgeFinset.card →
  ∃ c : Sym2 (Fin (2*m-1)) → Bool, ∀ S : Finset (Fin (2*m-1)),
    m ≤ (inducedEdges G S).card →
      ∃ e ∈ inducedEdges G S, ∃ f ∈ inducedEdges G S, c e ≠ c f

theorem main : H1 → H2 → type_of% @OMA.S_mo_330734.main := by
  intro intermediate dense m hm G _
  by_cases small : G.edgeFinset.card ≤ 2*(m-1)
  · exact color_sparse m hm G small
  by_cases boundary : G.edgeFinset.card = 2*m-1
  · exact edge_count_boundary m hm G boundary
  by_cases budget : G.edgeFinset.card ≤ 4*(m-1)
  · by_cases twice : G.edgeFinset.card = 2*m
    · exact twice_threshold G (by omega) (by rw [Fintype.card_fin]; omega) twice
    by_cases h : ∃ u v, ∃ p : G.Walk u v, p.IsEulerian
    · obtain ⟨u,v,p,hp⟩ := h
      exact euler_within_budget G hm budget p hp
    · push Not at h
      exact intermediate m hm G (by omega) budget h
  · exact dense m hm G (by omega)

end OMA.R_mo_330734_R2
