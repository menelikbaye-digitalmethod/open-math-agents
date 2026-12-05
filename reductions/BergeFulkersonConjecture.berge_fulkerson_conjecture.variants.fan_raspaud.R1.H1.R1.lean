import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1.R1 of step BergeFulkersonConjecture.berge_fulkerson_conjecture.variants.fan_raspaud.R1.H1
-- Credit: @shtorin

/-!
# Fan-Raspaud for oddness at most 2, split at the two odd circuits

Let `N` be a perfect matching of a bridgeless cubic graph `G` such that `G - N` has at most two
odd components. This file proves, with no hypothesis:

* the oddness-0 case (`fan_raspaud_of_even`): every component of the 2-factor `G - N` is an even
  circuit, so `G - N` has a perfect matching `M` (Hall, via a parity 2-colouring of each circuit),
  and `(N, M, N)` has no edge common to all three;
* parity (`even_ncard_odd_components`): `G - N` has an even number of odd components, so the
  remaining case has exactly two odd circuits `C₁`, `C₂`;
* Plesník's theorem for cubic graphs (`plesnik`): a bridgeless cubic graph keeps a perfect
  matching after deleting any two edges (Tutte's theorem from Mathlib and an edge-cut count).

The two hypotheses split the oddness-2 case by whether an edge of `N` joins `C₁` and `C₂`.

* `H1`: some edge `xy ∈ N` joins `C₁` and `C₂`. Then `C₁ - x`, `C₂ - y` and the even circuits
  have perfect matchings; with `xy` they give a perfect matching `M₁` with `M₁ ∩ N = {xy}`,
  and `plesnik` gives `M₂` avoiding `xy`. The triple `(N, M₁, M₂)` works.
* `H2`: no edge of `N` joins `C₁` and `C₂`. This is the core of the theorem of E. Máčajová and
  M. Škoviera (Combinatorica 34 (2014) 61-94). An exhaustive search on bridgeless cubic graphs
  shows that `N` alone does not suffice: on 18 vertices every other perfect matching can meet `N`
  in 3 edges, so `plesnik` cannot be applied to `N` and a second matching directly.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1

open SimpleGraph

/-- Oddness 2, with an edge of `N` joining the two odd circuits. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
    ∀ N : G.Subgraph, N.IsPerfectMatching →
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 →
      (∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk y) →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

/-- Oddness 2, with no edge of `N` joining the two odd circuits. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
    ∀ N : G.Subgraph, N.IsPerfectMatching →
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 →
      ¬ (∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
        Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
        (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
          (G.deleteEdges N.edgeSet).connectedComponentMk y) →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)

variable {V : Type} [Fintype V] [DecidableEq V]


/-- A cycle has as many vertices as edges. -/
lemma IsCycle_ncard_verts {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle) :
    p.toSubgraph.verts.ncard = p.length := by
  have hset : p.toSubgraph.verts = (p.support.tail.toFinset : Set V) := by
    ext w
    simp only [Walk.verts_toSubgraph, Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · intro hw
      rw [Walk.support_eq_cons] at hw
      rcases List.mem_cons.mp hw with rfl | h
      · exact Walk.end_mem_tail_support (Walk.IsCycle.not_nil hp)
      · exact h
    · exact List.mem_of_mem_tail
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup]
  simp [Walk.length_support]

/-- An even cycle is properly 2-coloured by the parity of the position on it. -/
lemma IsCycle_coloring {G : SimpleGraph V} {u : V} {p : G.Walk u u} (hp : p.IsCycle)
    (he : Even p.length) : ∃ col : V → Bool, ∀ a b, p.toSubgraph.Adj a b → col a ≠ col b := by
  classical
  let col : V → Bool := fun v =>
    if h : ∃ i, i < p.length ∧ p.getVert i = v then decide (Odd (Nat.find h)) else false
  have hcol : ∀ i, i < p.length → col (p.getVert i) = decide (Odd i) := by
    intro i hi
    have h : ∃ j, j < p.length ∧ p.getVert j = p.getVert i := ⟨i, hi, rfl⟩
    have hfind : Nat.find h = i := by
      have hs := Nat.find_spec h
      exact hp.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
        (by simp only [Set.mem_setOf_eq]; omega) hs.2
    simp only [col, dif_pos h, hfind]
  refine ⟨col, fun a b hab => ?_⟩
  obtain ⟨i, hi, hlt⟩ := (Walk.toSubgraph_adj_iff p).mp hab
  have key : col (p.getVert i) ≠ col (p.getVert (i + 1)) := by
    rw [hcol i hlt]
    rcases Nat.lt_or_ge (i + 1) p.length with h1 | h1
    · rw [hcol (i + 1) h1]
      rcases Nat.even_or_odd i with h | h
      · simp [h, Nat.not_odd_iff_even.mpr h, h.add_one]
      · simp [h, Nat.not_even_iff_odd.mpr h, h.add_one]
    · have hi1 : i + 1 = p.length := by omega
      rw [hi1, Walk.getVert_length, ← Walk.getVert_zero p, hcol 0 (by omega)]
      have : Odd i := by
        rcases he with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      simp [this]
  rcases Sym2.eq_iff.mp hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2]; exact key
  · rw [← h1, ← h2]; exact key.symm

/-- A union of cycles whose components all have even size is properly 2-coloured. -/
lemma IsCycles_coloring {G : SimpleGraph V} [DecidableRel G.Adj] (hcyc : G.IsCycles)
    (heven : ∀ c : G.ConnectedComponent, Even c.supp.ncard) :
    ∃ col : V → Bool, ∀ a b, G.Adj a b → col a ≠ col b := by
  classical
  have hc : ∀ c : G.ConnectedComponent, ∃ col : V → Bool,
      ∀ a b, a ∈ c.supp → G.Adj a b → col a ≠ col b := by
    intro c
    by_cases h : ∃ v ∈ c.supp, (G.neighborSet v).Nonempty
    · obtain ⟨v, hv, hn⟩ := h
      obtain ⟨p, hp, hverts⟩ :=
        hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hv hn
      have hlen : Even p.length := by
        rw [← IsCycle_ncard_verts hp, hverts]; exact heven c
      obtain ⟨col, hcol⟩ := IsCycle_coloring hp hlen
      refine ⟨col, fun a b ha hab => hcol a b ?_⟩
      exact (hp.adj_toSubgraph_iff_of_isCycles hcyc (hverts ▸ ha) b).mpr hab
    · push_neg at h
      refine ⟨fun _ => false, fun a b ha hab => ?_⟩
      exact absurd ⟨b, hab⟩ (Set.not_nonempty_iff_eq_empty.mpr (h a ha))
  choose col hcol using hc
  refine ⟨fun v => col (G.connectedComponentMk v) v, fun a b hab => ?_⟩
  have hsame : G.connectedComponentMk b = G.connectedComponentMk a :=
    (ConnectedComponent.connectedComponentMk_eq_of_adj hab).symm
  simp only [hsame]
  exact hcol _ a b ((ConnectedComponent.mem_supp_iff _ _).mpr rfl) hab

/-- Hall: a properly 2-coloured 2-regular graph has a perfect matching. -/
lemma exists_isPerfectMatching_of_coloring {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 2) (col : V → Bool) (hcol : ∀ a b, G.Adj a b → col a ≠ col b) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  have hbip : G.IsBipartiteWith {v | col v = false} {v | col v = true} := by
    refine ⟨?_, fun v w h => ?_⟩
    · rw [Set.disjoint_left]; intro v h1 h2; simp_all
    · have := hcol v w h
      cases hv : col v <;> cases hw : col w <;> simp_all
  refine exists_isPerfectMatching_of_forall_ncard_le hbip fun s => ?_
  set t := ⋃ x ∈ s, G.neighborSet x
  rw [Set.ncard_eq_toFinset_card' s, Set.ncard_eq_toFinset_card' t]
  have key := Finset.card_mul_le_card_mul (r := G.Adj) (s := s.toFinset) (t := t.toFinset)
    (m := 2) (n := 2) ?_ ?_
  · omega
  · intro a ha
    rw [← hdeg a, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro b hb
    rw [mem_neighborFinset] at hb
    simp only [Finset.bipartiteAbove, Finset.mem_filter, Set.mem_toFinset]
    refine ⟨?_, hb⟩
    exact Set.mem_biUnion (Set.mem_toFinset.mp ha) hb
  · intro b _
    rw [← hdeg b, ← card_neighborFinset_eq_degree]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.bipartiteBelow, Finset.mem_filter] at ha
    rw [mem_neighborFinset]
    exact ha.2.symm

/-- Removing a perfect matching from a cubic graph leaves a 2-regular graph. -/
lemma degree_deleteEdges_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : ∀ v, G.degree v = 3) {N : G.Subgraph} (hN : N.IsPerfectMatching)
    [DecidableRel (G.deleteEdges N.edgeSet).Adj] (v : V) :
    (G.deleteEdges N.edgeSet).degree v = 2 := by
  classical
  obtain ⟨w, hw, huniq⟩ := hN.1 (hN.2 v)
  have hset : (G.deleteEdges N.edgeSet).neighborFinset v = (G.neighborFinset v).erase w := by
    ext x
    simp only [mem_neighborFinset, deleteEdges_adj, Finset.mem_erase, Subgraph.mem_edgeSet]
    constructor
    · rintro ⟨hx, hnx⟩
      exact ⟨fun h => hnx (h ▸ hw), hx⟩
    · rintro ⟨hxw, hx⟩
      exact ⟨hx, fun h => hxw (huniq x h)⟩
  rw [← card_neighborFinset_eq_degree, hset,
    Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr (N.adj_sub hw)),
    card_neighborFinset_eq_degree, hcub]

/-- The oddness-0 case of Fan-Raspaud: if `G - N` has only even components, then `G - N`
has a perfect matching `M`, and `(N, M, N)` has no edge common to all three. -/
theorem fan_raspaud_of_even {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : BergeFulkersonConjecture.IsCubic G) {N : G.Subgraph} (hN : N.IsPerfectMatching)
    (heven : ∀ c : (G.deleteEdges N.edgeSet).ConnectedComponent, Even c.supp.ncard) :
    ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet) := by
  classical
  set H := G.deleteEdges N.edgeSet
  have hdeg : ∀ v, H.degree v = 2 := degree_deleteEdges_eq_two hcub hN
  have hcyc : H.IsCycles := by
    intro v _
    rw [Set.ncard_eq_toFinset_card', ← neighborFinset_def, card_neighborFinset_eq_degree, hdeg]
  obtain ⟨col, hcol⟩ := IsCycles_coloring hcyc heven
  obtain ⟨M', hM'⟩ := exists_isPerfectMatching_of_coloring hdeg col hcol
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := M'.Adj
      adj_sub := fun h => (deleteEdges_adj.mp (M'.adj_sub h)).1
      edge_vert := fun _ => Set.mem_univ _
      symm := M'.symm }
  have hM : M.IsPerfectMatching := by
    rw [Subgraph.isPerfectMatching_iff] at hM' ⊢
    exact hM'
  refine ⟨![N, M, N], fun i => by fin_cases i <;> simpa, fun e he => ?_⟩
  obtain ⟨h0, h1, -⟩ := he
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Subgraph.mem_edgeSet] at h0 h1
    have := (deleteEdges_adj.mp (M'.adj_sub h1)).2
    exact this (Subgraph.mem_edgeSet.mpr h0)

/-- `G - N` has an even number of odd components, since `G` has an even number of vertices. -/
lemma even_ncard_odd_components {G : SimpleGraph V} {N : G.Subgraph} (hN : N.IsPerfectMatching) :
    Even {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard := by
  have h := odd_ncard_oddComponents (G := G.deleteEdges N.edgeSet)
  have hV : Even (Fintype.card V) := hN.even_card
  rw [Nat.card_eq_fintype_card] at h
  rw [← Nat.not_odd_iff_even] at hV ⊢
  exact fun ho => hV (h.mp ho)

/-- H1 reduces to its oddness-2 case: the oddness-0 case is `fan_raspaud_of_even`, and
oddness 1 is impossible by parity. -/
theorem h1_of_oddness_two
    (h2 : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      BergeFulkersonConjecture.IsCubic G → G.IsBridgeless →
      (∃ N : G.Subgraph, N.IsPerfectMatching ∧
        {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2) →
      ∃ M : Fin 3 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e, ¬ (e ∈ (M 0).edgeSet ∧ e ∈ (M 1).edgeSet ∧ e ∈ (M 2).edgeSet)) :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1.H1 := by
  intro V _ _ G _ hcub hbr ⟨N, hN, hle⟩
  have hev := even_ncard_odd_components hN
  rcases Nat.lt_or_ge
      {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard 1 with h0 | h1
  · have hempty : {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard} = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (by omega)
    refine fan_raspaud_of_even hcub hN fun c => ?_
    rw [← Nat.not_odd_iff_even]
    intro hc
    have : c ∈ ({c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard} : Set _) :=
      hc
    rw [hempty] at this
    exact this
  · have h2' : {c : (G.deleteEdges N.edgeSet).ConnectedComponent | Odd c.supp.ncard}.ncard = 2 := by
      rcases hev with ⟨k, hk⟩
      omega
    exact h2 G hcub hbr ⟨N, hN, h2'⟩

/-- In a bridgeless graph no edge cut consists of a single edge. -/
lemma exists_other_crossing {G : SimpleGraph V} (hbr : G.IsBridgeless) {S : Set V} {a b : V}
    (hab : G.Adj a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ c d, G.Adj c d ∧ c ∈ S ∧ d ∉ S ∧ s(c, d) ≠ s(a, b) := by
  have hnb : ¬ G.IsBridge s(a, b) := hbr _ (G.mem_edgeSet.mpr hab)
  rw [isBridge_iff_forall_walk_mem_edges] at hnb
  push_neg at hnb
  obtain ⟨p, hp⟩ := hnb
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart S ha hb
  refine ⟨d.fst, d.snd, d.adj, hd1, hd2, fun h => hp ?_⟩
  rw [← h]
  exact List.mem_map_of_mem hd

/-- In a cubic graph the edge cut of a vertex set `S` has the parity of `|S|`
(`3|S| = 2 e(S) + |δ(S)|`). -/
lemma cut_parity {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (S : Finset V) :
    (∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card) % 2 = S.card % 2 := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun v w => G.Adj v w ∧ v ∈ S ∧ w ∈ S
      symm := ⟨fun v w h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  have hH := H.sum_degrees_eq_twice_card_edges
  have hdegH : ∀ v, H.degree v = if v ∈ S then ((G.neighborFinset v).filter (· ∈ S)).card else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hv
    · congr 1
      ext w
      simp [H, mem_neighborFinset, hv]
    · rw [Finset.card_eq_zero]
      ext w
      simp [H, mem_neighborFinset, hv]
  have hsplit : ∀ v, ((G.neighborFinset v).filter (· ∈ S)).card +
      ((G.neighborFinset v).filter (· ∉ S)).card = 3 := by
    intro v
    rw [Finset.card_filter_add_card_filter_not, card_neighborFinset_eq_degree, hcub]
  have hin : ∑ v ∈ S, ((G.neighborFinset v).filter (· ∈ S)).card = 2 * H.edgeFinset.card := by
    rw [← hH, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun v hv => by rw [hdegH, if_pos hv]
    · intro v _ hv
      rw [hdegH, if_neg hv]
  have htot : ∑ v ∈ S, (((G.neighborFinset v).filter (· ∈ S)).card +
      ((G.neighborFinset v).filter (· ∉ S)).card) = 3 * S.card := by
    rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, hin] at htot
  omega

/-- In a bridgeless cubic graph an odd vertex set has at least three edges leaving it. -/
lemma three_le_cut {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (hbr : G.IsBridgeless) (S : Finset V) (hodd : Odd S.card) :
    3 ≤ ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card := by
  classical
  have hpar := cut_parity hcub S
  have hS : S.card % 2 = 1 := Nat.odd_iff.mp hodd
  set c := ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card with hc
  by_contra hlt
  have hc1 : c = 1 := by omega
  obtain ⟨a, haS, hpos⟩ : ∃ a ∈ S, 0 < ((G.neighborFinset a).filter (· ∉ S)).card := by
    by_contra h
    push_neg at h
    have : c = 0 := Finset.sum_eq_zero fun v hv => by have := h v hv; omega
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, mem_neighborFinset] at hb
  obtain ⟨c', d', hcd, hc'S, hd'S, hne⟩ :=
    exists_other_crossing hbr hb.1 (Finset.mem_coe.mpr haS) (by simpa using hb.2)
  have hd' : d' ∈ (G.neighborFinset c').filter (· ∉ S) := by
    rw [Finset.mem_filter, mem_neighborFinset]
    exact ⟨hcd, by simpa using hd'S⟩
  by_cases hca : c' = a
  · subst hca
    have hdb : d' ≠ b := by rintro rfl; exact hne rfl
    have h2 : 2 ≤ ((G.neighborFinset c').filter (· ∉ S)).card := by
      have hsub : ({b, d'} : Finset V) ⊆ (G.neighborFinset c').filter (· ∉ S) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · rw [Finset.mem_filter, mem_neighborFinset]; exact hb
        · rw [Finset.mem_singleton.mp hx]; exact hd'
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hdb)] at this
      exact this
    have := Finset.single_le_sum (f := fun v => ((G.neighborFinset v).filter (· ∉ S)).card)
      (fun _ _ => Nat.zero_le _) haS
    omega
  · have hpair : ({a, c'} : Finset V) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact haS
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_coe.mp hc'S
    have hle := Finset.sum_le_sum_of_subset (f := fun v => ((G.neighborFinset v).filter (· ∉ S)).card) hpair
    rw [Finset.sum_pair (Ne.symm hca)] at hle
    have : 0 < ((G.neighborFinset c').filter (· ∉ S)).card := Finset.card_pos.mpr ⟨d', hd'⟩
    omega

/-- Parity half of Tutte's condition: in a graph with an even number of vertices, deleting `u`
leaves a number of odd components of the parity of `|u|`. -/
lemma oddComponents_deleteVerts_parity {G : SimpleGraph V} (hV : Even (Fintype.card V))
    (u : Set V) :
    ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard % 2 = u.ncard % 2 := by
  classical
  have h := odd_ncard_oddComponents (G := ((⊤ : G.Subgraph).deleteVerts u).coe)
  have hcard : Nat.card ((⊤ : G.Subgraph).deleteVerts u).verts = Fintype.card V - u.ncard := by
    rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
      Set.ncard_diff (Set.subset_univ u), Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hcard] at h
  have hle : u.ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ u)
  rcases hV with ⟨k, hk⟩
  rcases Nat.even_or_odd ((⊤ : G.Subgraph).deleteVerts u).coe.oddComponents.ncard with he | ho
  · have : ¬ Odd (Fintype.card V - u.ncard) := fun hodd => (Nat.not_odd_iff_even.mpr he) (h.mpr hodd)
    rw [Nat.not_odd_iff_even] at this
    rcases he with ⟨a, ha⟩
    rcases this with ⟨b, hb⟩
    omega
  · have := h.mp ho
    rcases ho with ⟨a, ha⟩
    rcases this with ⟨b, hb⟩
    omega

/-- Double counting: the number of darts entering `u` is at most `3|u|` in a cubic graph. -/
lemma sum_card_neighbors_in_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : ∀ v, G.degree v = 3) (u : Finset V) :
    ∑ v, ((G.neighborFinset v).filter (· ∈ u)).card = 3 * u.card := by
  classical
  have : ∀ v, ((G.neighborFinset v).filter (· ∈ u)).card = ∑ w ∈ u, if G.Adj v w then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext w
    simp [mem_neighborFinset, and_comm]
  simp_rw [this]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun w _ => show (∑ v, if G.Adj v w then 1 else 0) = 3 by
    rw [Finset.sum_boole, Nat.cast_id, ← hcub w, ← card_neighborFinset_eq_degree]
    congr 1; ext v; simp [mem_neighborFinset, G.adj_comm]]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Darts whose edge lies in `E` number `2|E|` at most. -/
lemma sum_card_neighbors_edge_le {G : SimpleGraph V} [DecidableRel G.Adj] (E : Finset (Sym2 V)) :
    ∑ v, ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card ≤ 2 * E.card := by
  classical
  have hv : ∀ v, ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card ≤
      ∑ e ∈ E, if v ∈ e then 1 else 0 := by
    intro v
    rw [Finset.sum_boole, Nat.cast_id]
    refine Finset.card_le_card_of_injOn (fun w => s(v, w)) (fun w hw => ?_) ?_
    · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hw ⊢
      exact ⟨hw.2, Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ h
      exact (Sym2.congr_right.mp h)
  calc ∑ v, ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card
      ≤ ∑ v, ∑ e ∈ E, if v ∈ e then 1 else 0 := Finset.sum_le_sum fun v _ => hv v
    _ = ∑ e ∈ E, ∑ v, if v ∈ e then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _e ∈ E, 2 := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        induction e using Sym2.ind with
        | _ a b =>
          calc (Finset.univ.filter fun v => v ∈ s(a, b)).card ≤ ({a, b} : Finset V).card := by
                apply Finset.card_le_card; intro x; simp
            _ ≤ 2 := Finset.card_le_two
    _ = 2 * E.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The counting core of Plesník's theorem: pairwise disjoint odd vertex sets whose leaving
edges all go to `u` or lie in `E` number at most `|u| + 2|E|/3`. -/
lemma card_odd_sets_le {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (hbr : G.IsBridgeless) (u : Finset V) (E : Finset (Sym2 V)) (Ks : Finset (Finset V))
    (hdisj : (Ks : Set (Finset V)).PairwiseDisjoint id) (hodd : ∀ K ∈ Ks, Odd K.card)
    (hcut : ∀ K ∈ Ks, ∀ v ∈ K, ∀ w ∉ K, G.Adj v w → w ∈ u ∨ s(v, w) ∈ E) :
    3 * Ks.card ≤ 3 * u.card + 2 * E.card := by
  classical
  have hK : ∀ K ∈ Ks, ∀ v ∈ K, ((G.neighborFinset v).filter (· ∉ K)).card ≤
      ((G.neighborFinset v).filter (· ∈ u)).card +
      ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card := by
    intro K hKs v hv
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro w hw
    rw [Finset.mem_filter, mem_neighborFinset] at hw
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_neighborFinset]
    rcases hcut K hKs v hv w hw.2 hw.1 with h | h
    · exact Or.inl ⟨hw.1, h⟩
    · exact Or.inr ⟨hw.1, h⟩
  let f : V → ℕ := fun v => ((G.neighborFinset v).filter (· ∈ u)).card +
      ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card
  calc 3 * Ks.card = ∑ _K ∈ Ks, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ K ∈ Ks, ∑ v ∈ K, ((G.neighborFinset v).filter (· ∉ K)).card :=
        Finset.sum_le_sum fun K hKs => three_le_cut hcub hbr K (hodd K hKs)
    _ ≤ ∑ K ∈ Ks, ∑ v ∈ K, f v :=
        Finset.sum_le_sum fun K hKs => Finset.sum_le_sum fun v hv => hK K hKs v hv
    _ = ∑ v ∈ Ks.biUnion id, f v := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 3 * u.card + ∑ v, ((G.neighborFinset v).filter (fun w => s(v, w) ∈ E)).card := by
        simp only [f]; rw [Finset.sum_add_distrib, sum_card_neighbors_in_le hcub]
    _ ≤ 3 * u.card + 2 * E.card := by
        have := sum_card_neighbors_edge_le (G := G) E; omega

/-- **Plesník's theorem** for cubic graphs: a bridgeless cubic graph keeps a perfect matching
after deleting any two edges. -/
theorem plesnik {G : SimpleGraph V} [DecidableRel G.Adj] (hcub : ∀ v, G.degree v = 3)
    (hbr : G.IsBridgeless) (E : Finset (Sym2 V)) (hE : E.card ≤ 2) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧ ∀ e ∈ E, e ∉ M.edgeSet := by
  classical
  set G' := G.deleteEdges (E : Set (Sym2 V)) with hG'
  have hV : Even (Fintype.card V) := by
    have := G.sum_degrees_eq_twice_card_edges
    simp only [hcub, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    rcases Nat.even_or_odd (Fintype.card V) with h | h
    · exact h
    · exfalso; rcases h with ⟨k, hk⟩; omega
  obtain ⟨M', hM'⟩ : ∃ M : G'.Subgraph, M.IsPerfectMatching := by
    rw [tutte]
    intro u hviol
    unfold IsTutteViolator at hviol
    have hpar := oddComponents_deleteVerts_parity (G := G') hV u
    set W := ((⊤ : G'.Subgraph).deleteVerts u).verts
    set Gu := ((⊤ : G'.Subgraph).deleteVerts u).coe
    let toSet : Gu.ConnectedComponent → Finset V := fun c =>
      (Finset.univ.filter fun w : W => w ∈ c.supp).map (Function.Embedding.subtype _)
    have hmem : ∀ c v, v ∈ toSet c ↔ ∃ h : v ∈ W, (⟨v, h⟩ : W) ∈ c.supp := by
      intro c v
      simp [toSet]
    have hW : ∀ v, v ∈ W ↔ v ∉ u := by
      intro v; simp [W]
    have hcard : ∀ c, (toSet c).card = c.supp.ncard := by
      intro c
      simp only [toSet, Finset.card_map]
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext w; simp
    have hsame : ∀ c₁ c₂ (v : V), v ∈ toSet c₁ → v ∈ toSet c₂ → c₁ = c₂ := by
      intro c₁ c₂ v h₁ h₂
      obtain ⟨hv, h₁⟩ := (hmem c₁ v).mp h₁
      obtain ⟨hv', h₂⟩ := (hmem c₂ v).mp h₂
      rw [ConnectedComponent.mem_supp_iff] at h₁ h₂
      exact h₁.symm.trans h₂
    have hinj : Set.InjOn toSet Gu.oddComponents := by
      intro c₁ hc₁ c₂ _ h
      obtain ⟨w, hw⟩ : c₁.supp.Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        have : Odd c₁.supp.ncard := hc₁
        rw [hne, Set.ncard_empty] at this
        exact (Nat.not_odd_iff_even.mpr (by decide)) this
      have hw1 : w.1 ∈ toSet c₁ := (hmem c₁ w.1).mpr ⟨w.2, hw⟩
      exact hsame c₁ c₂ w.1 hw1 (h ▸ hw1)
    let Ks := Gu.oddComponents.toFinset.image toSet
    have hKs : Ks.card = Gu.oddComponents.ncard := by
      rw [Finset.card_image_of_injOn (by simpa using hinj), Set.ncard_eq_toFinset_card']
    have key := card_odd_sets_le hcub hbr u.toFinset E Ks ?disj ?odd ?cut
    · rw [hKs, ← Set.ncard_eq_toFinset_card'] at key
      omega
    case disj =>
      intro K₁ hK₁ K₂ hK₂ hne
      simp only [Finset.coe_image, Set.mem_image, Ks] at hK₁ hK₂
      obtain ⟨c₁, -, rfl⟩ := hK₁
      obtain ⟨c₂, -, rfl⟩ := hK₂
      rw [Function.onFun, Finset.disjoint_left]
      intro v h₁ h₂
      exact hne (by rw [hsame c₁ c₂ v h₁ h₂])
    case odd =>
      intro K hK
      simp only [Finset.mem_image, Ks, Set.mem_toFinset] at hK
      obtain ⟨c, hc, rfl⟩ := hK
      rw [hcard]; exact hc
    case cut =>
      intro K hK v hv w hw hadj
      simp only [Finset.mem_image, Ks, Set.mem_toFinset] at hK
      obtain ⟨c, -, rfl⟩ := hK
      by_contra hcon
      push_neg at hcon
      have hwu : w ∉ u := by simpa using hcon.1
      obtain ⟨hvW, hvc⟩ := (hmem c v).mp hv
      have hwW : w ∈ W := (hW w).mpr hwu
      have hadj' : Gu.Adj ⟨v, hvW⟩ ⟨w, hwW⟩ := by
        simp only [Gu, Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.top_adj]
        refine ⟨Set.mem_univ _, (hW v).mp hvW, Set.mem_univ _, hwu, ?_⟩
        rw [hG', deleteEdges_adj]
        exact ⟨hadj, by simpa using hcon.2⟩
      have : (⟨w, hwW⟩ : W) ∈ c.supp := by
        rw [ConnectedComponent.mem_supp_iff] at hvc ⊢
        rw [← hvc]
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj').symm
      exact hw ((hmem c w).mpr ⟨hwW, this⟩)
  let M : G.Subgraph :=
    { verts := Set.univ
      Adj := M'.Adj
      adj_sub := fun h => (deleteEdges_adj.mp (M'.adj_sub h)).1
      edge_vert := fun _ => Set.mem_univ _
      symm := M'.symm }
  refine ⟨M, ?_, fun e he hM => ?_⟩
  · rw [Subgraph.isPerfectMatching_iff] at hM' ⊢
    exact hM'
  · induction e using Sym2.ind with
    | _ a b =>
      have := (deleteEdges_adj.mp (M'.adj_sub (Subgraph.mem_edgeSet.mp hM))).2
      exact this he

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1.H1 := by
  intro h1 h2
  refine h1_of_oddness_two fun G _ hcub hbr ⟨N, hN, h2'⟩ => ?_
  by_cases hj : ∃ x y, N.Adj x y ∧ Odd ((G.deleteEdges N.edgeSet).connectedComponentMk x).supp.ncard ∧
      Odd ((G.deleteEdges N.edgeSet).connectedComponentMk y).supp.ncard ∧
      (G.deleteEdges N.edgeSet).connectedComponentMk x ≠
        (G.deleteEdges N.edgeSet).connectedComponentMk y
  · exact h1 G hcub hbr N hN h2' hj
  · exact h2 G hcub hbr N hN h2' hj

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_variants_fan_raspaud_R1_H1_R1
