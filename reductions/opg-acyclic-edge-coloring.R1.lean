import OMAStatements.S_opg_acyclic_edge_coloring

/-!
# Acyclic edge-colouring reduction: connected components and subcubic graphs (`Δ ≤ 3`)

Reduces Fiamčík (1978) / Alon–Sudakov–Zaks (2001) Acyclic Edge-Colouring Conjecture
(`a'(G) ≤ Δ(G) + 2`) to two connected-graph hypotheses:
- `H1`: connected finite simple graphs with `G.maxDegree = 4` admit an acyclic `6`-edge-colouring
  (Basavaraju–Chandran 2009);
- `H2`: connected finite simple graphs with `5 ≤ G.maxDegree` admit an acyclic
  `(G.maxDegree + 2)`-edge-colouring (the open frontier).

All `Δ ≤ 3` cases (including the full Fiamčík 1978 / Skulrattanakulchai 2002 theorem
`a'(G) ≤ 5` for subcubic graphs) and the reduction to connected components are proved
in full below.
-/

namespace OMA.R_opg_acyclic_edge_coloring_R1

open SimpleGraph

private def IsProper {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  ∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

private def IsAcyclic {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

private def IsAcyclicColoring {V : Type} {K : ℕ} (G : SimpleGraph V) (c : Sym2 V → Fin K) : Prop :=
  IsProper G c ∧ IsAcyclic G c

private lemma castLE_isAcyclicColoring {V : Type} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    {G : SimpleGraph V} {c : Sym2 V → Fin K₁} (hc : IsAcyclicColoring G c) :
    IsAcyclicColoring G (fun e => Fin.castLE hK (c e)) := by
  refine ⟨?_, ?_⟩
  · intro u v w huv huw hvw hEq
    exact hc.1 u v w huv huw hvw (Fin.castLE_injective hK hEq)
  · intro x p hp
    have h3 := hc.2 x p hp
    have heq : (p.edges.map (fun e => Fin.castLE hK (c e))).toFinset =
        (p.edges.map c).toFinset.image (Fin.castLE hK) := by
      ext k
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨e, he, rfl⟩; exact ⟨c e, ⟨e, he, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
    rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hK)]
    exact h3

private lemma mem_edges_cons_fst_of_nodup {V : Type} {G : SimpleGraph V} {u w v x : V}
    (huw : G.Adj u w) (q' : G.Walk w v)
    (hnodup : (Walk.cons huw q').support.Nodup) (hmem : s(u, x) ∈ (Walk.cons huw q').edges) :
    w = x := by
  simp only [Walk.support_cons, List.nodup_cons] at hnodup
  simp only [Walk.edges_cons, List.mem_cons] at hmem
  rcases hmem with h1 | h2
  · rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · rfl
    · exact absurd rfl huw.ne
  · exact absurd (Walk.fst_mem_support_of_mem_edges q' h2) hnodup.1

private lemma cycle_start_with_edge {V : Type} [DecidableEq V] {G : SimpleGraph V} {z a b : V}
    (p : G.Walk z z) (hp : p.IsCycle) (hab : s(a, b) ∈ p.edges) :
    ∃ (h : G.Adj a b) (q : G.Walk b a),
      (Walk.cons h q).IsCycle ∧
      (∀ e, e ∈ (Walk.cons h q).edges ↔ e ∈ p.edges) := by
  have ha : a ∈ p.support := Walk.fst_mem_support_of_mem_edges p hab
  let r : G.Walk a a := p.rotate a ha
  have hr_cyc : r.IsCycle := hp.rotate ha
  have hr_edges : ∀ e, e ∈ r.edges ↔ e ∈ p.edges := fun e => (Walk.rotate_edges p a ha).mem_iff
  have hab_r : s(a, b) ∈ r.edges := (hr_edges _).mpr hab
  cases hr : r with
  | nil => exact absurd hr hr_cyc.ne_nil
  | @cons _ w _ haw r' =>
    by_cases hwb : w = b
    · subst hwb
      refine ⟨haw, r', hr ▸ hr_cyc, ?_⟩
      intro e; rw [← hr]; exact hr_edges e
    · have hab_r' : s(a, b) ∈ r'.edges := by
        rw [hr, Walk.edges_cons, List.mem_cons] at hab_r
        rcases hab_r with h1 | h2
        · rw [Sym2.eq_iff] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
          · exact absurd rfl hwb
          · exact absurd rfl haw.ne
        · exact h2
      have hr'_nodup : r'.support.Nodup := by
        have hsn := hr_cyc.support_nodup
        rw [hr, Walk.support_cons, List.tail_cons] at hsn
        exact hsn
      have hrev_nodup : r'.reverse.support.Nodup := by
        rw [Walk.support_reverse]; exact List.nodup_reverse.mpr hr'_nodup
      have hab_rev : s(a, b) ∈ r'.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse]; exact hab_r'
      cases hrr' : r'.reverse with
      | nil =>
        rw [hrr'] at hab_rev
        simp at hab_rev
      | @cons _ w' _ haw' r'' =>
        rw [hrr'] at hrev_nodup hab_rev
        have hfst : w' = b := mem_edges_cons_fst_of_nodup haw' r'' hrev_nodup hab_rev
        subst hfst
        have hr_rev : r.reverse = Walk.cons haw' (r''.append (Walk.cons haw.symm Walk.nil)) := by
          rw [hr, Walk.reverse_cons, hrr', Walk.cons_append]
        have hr_rev_cyc : r.reverse.IsCycle := hr_cyc.reverse
        refine ⟨haw', r''.append (Walk.cons haw.symm Walk.nil), hr_rev ▸ hr_rev_cyc, ?_⟩
        intro e
        rw [← hr_rev, Walk.edges_reverse, List.mem_reverse]
        exact hr_edges e

private lemma bichromatic_cycle_one_side {V : Type} {K : ℕ} {G : SimpleGraph V}
    {c : Sym2 V → Fin K} (hc : IsProper G c) {a b : V} (hab : G.Adj a b) (q : G.Walk b a)
    (hcyc : (Walk.cons hab q).IsCycle)
    (hcard : ((Walk.cons hab q).edges.map c).toFinset.card < 3) :
    ∃ β : Fin K, β ≠ c s(a, b) ∧
      (∀ e ∈ (Walk.cons hab q).edges, c e = c s(a, b) ∨ c e = β) ∧
      (∃ y : V, G.Adj b y ∧ s(b, y) ∈ (Walk.cons hab q).edges ∧ s(b, y) ≠ s(a, b) ∧ c s(b, y) = β ∧
        ∃ y' : V, G.Adj y y' ∧ s(y, y') ≠ s(a, b) ∧ c s(y, y') = c s(a, b)) := by
  set α := c s(a, b)
  cases q with
  | nil => exact absurd rfl hab.ne
  | @cons _ y _ hby q' =>
    have hnodup := hcyc.edges_nodup
    simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
    have hsby_ne : s(b, y) ≠ s(a, b) := fun h => hnodup.1 (Or.inl h.symm)
    have hya : y ≠ a := fun h => hsby_ne (by subst h; exact Sym2.eq_swap)
    set β := c s(b, y)
    have hβα : β ≠ α := by
      have := hc b y a hby hab.symm hya
      rw [Sym2.eq_swap (a := b) (b := a)] at this
      exact this
    have hall : ∀ e ∈ (Walk.cons hab (Walk.cons hby q')).edges, c e = α ∨ c e = β := by
      intro e he
      set S := ((Walk.cons hab (Walk.cons hby q')).edges.map c).toFinset
      have hαS : α ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map, Walk.edges_cons]
        exact ⟨s(a, b), List.mem_cons_self .., rfl⟩
      have hβS : β ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map, Walk.edges_cons]
        exact ⟨s(b, y), List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
      have heS : c e ∈ S := by
        simp only [S, List.mem_toFinset, List.mem_map]
        exact ⟨e, he, rfl⟩
      by_contra hnot
      push Not at hnot
      have hsub : ({α, β, c e} : Finset (Fin K)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({α, β, c e} : Finset (Fin K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnot.2.symm]
        · simp [hβα.symm, hnot.1.symm]
      have := Finset.card_le_card hsub
      omega
    cases q' with
    | nil => exact absurd rfl hya
    | @cons _ y' _ hyy' q'' =>
      have hsyy'_ne_by : s(y, y') ≠ s(b, y) := by
        have := hnodup.2.1
        intro h; exact this (by rw [← h]; exact List.mem_cons_self ..)
      have hy'b : y' ≠ b := fun h => hsyy'_ne_by (by subst h; exact Sym2.eq_swap)
      have hcyy'_ne_β : c s(y, y') ≠ β := by
        have := hc y y' b hyy' hby.symm hy'b
        rw [Sym2.eq_swap (a := y) (b := b)] at this
        exact this
      have hcyy'_mem : s(y, y') ∈ (Walk.cons hab (Walk.cons hby (Walk.cons hyy' q''))).edges := by
        simp [Walk.edges_cons]
      have hcyy'_eq : c s(y, y') = α := (hall _ hcyy'_mem).resolve_right hcyy'_ne_β
      have hsyy'_ne_ab : s(y, y') ≠ s(a, b) := by
        intro h
        exact hnodup.1 (Or.inr (by rw [← h]; exact List.mem_cons_self ..))
      exact ⟨β, hβα, hall, y, hby, by simp [Walk.edges_cons], hsby_ne, rfl, y', hyy', hsyy'_ne_ab, hcyy'_eq⟩

private lemma bichromatic_cycle_step {V : Type} [DecidableEq V] {K : ℕ} {G : SimpleGraph V}
    {c : Sym2 V → Fin K} (hc : IsProper G c) {z a b : V} (p : G.Walk z z) (hp : p.IsCycle)
    (hcard : (p.edges.map c).toFinset.card < 3) (hab : s(a, b) ∈ p.edges) :
    ∃ β : Fin K, β ≠ c s(a, b) ∧
      (∃ x : V, G.Adj a x ∧ s(a, x) ≠ s(a, b) ∧ c s(a, x) = β ∧
        ∃ x' : V, G.Adj x x' ∧ s(x, x') ≠ s(a, b) ∧ c s(x, x') = c s(a, b)) ∧
      (∃ y : V, G.Adj b y ∧ s(b, y) ≠ s(a, b) ∧ c s(b, y) = β ∧
        ∃ y' : V, G.Adj y y' ∧ s(y, y') ≠ s(a, b) ∧ c s(y, y') = c s(a, b)) := by
  obtain ⟨h1, q1, hcyc1, hed1⟩ := cycle_start_with_edge p hp hab
  have hcard1 : ((Walk.cons h1 q1).edges.map c).toFinset.card < 3 := by
    convert hcard using 2
    ext k; simp only [List.mem_toFinset, List.mem_map, hed1]
  obtain ⟨β, hβα, hall1, y, hby, _, hsby, hcby, y', hyy', hsyy', hcyy'⟩ :=
    bichromatic_cycle_one_side hc h1 q1 hcyc1 hcard1
  have hba : s(b, a) ∈ p.edges := by rwa [Sym2.eq_swap]
  obtain ⟨h2, q2, hcyc2, hed2⟩ := cycle_start_with_edge p hp hba
  have hcard2 : ((Walk.cons h2 q2).edges.map c).toFinset.card < 3 := by
    convert hcard using 2
    ext k; simp only [List.mem_toFinset, List.mem_map, hed2]
  obtain ⟨β', hβ'α, _, x, hax, hsax_mem, hsax, hcax, x', hxx', hsxx', hcxx'⟩ :=
    bichromatic_cycle_one_side hc h2 q2 hcyc2 hcard2
  have hβ'_eq : β' = β := by
    have hmem : s(a, x) ∈ (Walk.cons h1 q1).edges := (hed1 _).mpr ((hed2 _).mp hsax_mem)
    have hdisj := hall1 s(a, x) hmem
    rw [hcax] at hdisj
    rw [Sym2.eq_swap (a := b) (b := a)] at hβ'α
    exact hdisj.resolve_left hβ'α
  rw [Sym2.eq_swap (a := b) (b := a)] at hsax hsxx' hcxx'
  exact ⟨β, hβα, ⟨x, hax, hsax, hβ'_eq ▸ hcax, x', hxx', hsxx', hcxx'⟩,
    ⟨y, hby, hsby, hcby, y', hyy', hsyy', hcyy'⟩⟩

/-! ### Incident color sets and edge updates -/

private def incidentColors {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin K) (u : V) : Finset (Fin K) :=
  (G.neighborFinset u).image (fun w => c s(u, w))

private lemma mem_incidentColors {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → Fin K} {u : V} {α : Fin K} :
    α ∈ incidentColors G c u ↔ ∃ w, G.Adj u w ∧ c s(u, w) = α := by
  simp [incidentColors, SimpleGraph.mem_neighborFinset]

private lemma card_incidentColors_le {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin K) (u : V) :
    (incidentColors G c u).card ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_image_le

private lemma unique_nbr_of_proper {V : Type} {K : ℕ} {G : SimpleGraph V} {c : Sym2 V → Fin K}
    (hc : IsProper G c) {u x y : V} (hux : G.Adj u x) (huy : G.Adj u y)
    (heq : c s(u, x) = c s(u, y)) : x = y := by
  by_contra hne
  exact hc u x y hux huy hne heq

private def updateEdge {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) (e : Sym2 V) (α : Fin K) : Sym2 V → Fin K :=
  fun e' => if e' = e then α else c e'

private lemma updateEdge_self {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) (e : Sym2 V) (α : Fin K) : updateEdge c e α e = α :=
  if_pos rfl

private lemma updateEdge_ne {V : Type} [DecidableEq V] {K : ℕ}
    (c : Sym2 V → Fin K) {e e' : Sym2 V} (α : Fin K) (h : e' ≠ e) : updateEdge c e α e' = c e' :=
  if_neg h

/-! ### Edge deletion degree and card helpers -/

private lemma deleteEdge_adj {V : Type} {G : SimpleGraph V} {u v a b : V} :
    (G.deleteEdges {s(u, v)}).Adj a b ↔ G.Adj a b ∧ s(a, b) ≠ s(u, v) := by
  simp [SimpleGraph.deleteEdges_adj]

private lemma deleteEdge_degree_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    (G.deleteEdges {s(u, v)}).degree w ≤ G.degree w := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  apply Finset.card_le_card
  intro x hx
  simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj] at hx ⊢
  exact hx.1

private lemma maxDegree_le_of_forall_degree_le {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (h : ∀ w : V, G.degree w ≤ d) :
    G.maxDegree ≤ d := by
  by_cases hne : (Finset.univ : Finset V).Nonempty
  · have himg : (Finset.univ.image (fun w => G.degree w)).Nonempty := hne.image _
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty himg
    have hm_mem : m ∈ Finset.univ.image (fun w => G.degree w) := Finset.mem_of_max hm
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm_mem
    rw [SimpleGraph.maxDegree, hm]
    simpa [hw] using h w
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp [SimpleGraph.maxDegree, hne]

private lemma deleteEdge_maxDegree_le {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} :
    (G.deleteEdges {s(u, v)}).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun w =>
    le_trans deleteEdge_degree_le (G.degree_le_maxDegree w)

private lemma deleteEdge_degree_fst {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree u + 1 = G.degree u := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hux, hne⟩
      exact ⟨fun h => hne (by subst h; rfl), hux⟩
    · rintro ⟨hne, hux⟩
      refine ⟨hux, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hne rfl
      · exact huv.ne rfl
  rw [hsub]
  exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G u v).mpr huv)

private lemma deleteEdge_degree_snd {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).degree v + 1 = G.degree v := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  have hsub : (G.deleteEdges {s(u, v)}).neighborFinset v = (G.neighborFinset v).erase u := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, deleteEdge_adj, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hvx, hne⟩
      exact ⟨fun h => hne (by subst h; exact Sym2.eq_swap), hvx⟩
    · rintro ⟨hne, hvx⟩
      refine ⟨hvx, fun h => ?_⟩
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
      · exact huv.ne rfl
      · exact hne rfl
  rw [hsub]
  exact Finset.card_erase_add_one ((SimpleGraph.mem_neighborFinset G v u).mpr huv.symm)

private lemma deleteEdge_edgeFinset_card_lt {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges]
  · intro e he
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff] at he ⊢
    exact he.1

/-! ### Extending a coloring across a single deleted edge -/

private lemma sym2_ne_of_adj_ne {V : Type} {a b d u v : V}
    (h1 : s(a, b) = s(u, v)) (hab_ne : a ≠ b) (hbd : b ≠ d) : s(a, d) ≠ s(u, v) := by
  intro h
  rw [← h1] at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hbd rfl
  · exact hab_ne rfl

private lemma proper_add_edge {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {c : Sym2 V → Fin K} {α : Fin K}
    (hc : IsProper (G.deleteEdges {s(u, v)}) c)
    (hu : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c u)
    (hv : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c v) :
    IsProper G (updateEdge c s(u, v) α) := by
  intro a b d hab had hbd
  by_cases h1 : s(a, b) = s(u, v)
  · have h2 : s(a, d) ≠ s(u, v) := sym2_ne_of_adj_ne h1 hab.ne hbd
    rw [updateEdge, if_pos h1, updateEdge, if_neg h2]
    intro heq
    have had' : (G.deleteEdges {s(u, v)}).Adj a d := deleteEdge_adj.mpr ⟨had, h2⟩
    rw [Sym2.eq_iff] at h1
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu (mem_incidentColors.mpr ⟨d, had', heq.symm⟩)
    · exact hv (mem_incidentColors.mpr ⟨d, had', heq.symm⟩)
  · by_cases h2 : s(a, d) = s(u, v)
    · rw [updateEdge, if_neg h1, updateEdge, if_pos h2]
      intro heq
      have hab' : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdge_adj.mpr ⟨hab, h1⟩
      rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu (mem_incidentColors.mpr ⟨b, hab', heq⟩)
      · exact hv (mem_incidentColors.mpr ⟨b, hab', heq⟩)
    · rw [updateEdge_ne _ _ h1, updateEdge_ne _ _ h2]
      exact hc a b d (deleteEdge_adj.mpr ⟨hab, h1⟩) (deleteEdge_adj.mpr ⟨had, h2⟩) hbd

private lemma acyclic_add_edge_contra {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} {c : Sym2 V → Fin K} {α : Fin K}
    (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c)
    (hu : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c u)
    (hv : α ∉ incidentColors (G.deleteEdges {s(u, v)}) c v)
    (hbad : ¬ IsAcyclic G (updateEdge c s(u, v) α)) :
    ∃ β : Fin K, β ∈ incidentColors (G.deleteEdges {s(u, v)}) c u ∧
      β ∈ incidentColors (G.deleteEdges {s(u, v)}) c v ∧ β ≠ α ∧
      (∃ x, (G.deleteEdges {s(u, v)}).Adj u x ∧ c s(u, x) = β ∧
        α ∈ incidentColors (G.deleteEdges {s(u, v)}) c x) ∧
      (∃ y, (G.deleteEdges {s(u, v)}).Adj v y ∧ c s(v, y) = β ∧
        α ∈ incidentColors (G.deleteEdges {s(u, v)}) c y) := by
  set G' := G.deleteEdges {s(u, v)}
  set c' := updateEdge c s(u, v) α
  have hprop : IsProper G c' := proper_add_edge hc.1 hu hv
  simp only [IsAcyclic] at hbad
  push Not at hbad
  obtain ⟨z, p, hp, hcard⟩ := hbad
  have huv_mem : s(u, v) ∈ p.edges := by
    by_contra hnot
    have htr : ∀ e ∈ p.edges, e ∈ G'.edgeSet := by
      intro e he
      simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨Walk.edges_subset_edgeSet p he, fun h => hnot (h ▸ he)⟩
    have hcyc' : (p.transfer G' htr).IsCycle := hp.transfer htr
    have h3 := hc.2 z (p.transfer G' htr) hcyc'
    have heq_map : (p.transfer G' htr).edges.map c = p.edges.map c' := by
      rw [Walk.edges_transfer]
      apply List.map_congr_left
      intro e he
      have hne : e ≠ s(u, v) := fun h => hnot (h ▸ he)
      exact (updateEdge_ne c α hne).symm
    rw [heq_map] at h3
    omega
  obtain ⟨β, hβα, ⟨x, hux, hsux, hcux, x', hxx', hsxx', hcxx'⟩,
      ⟨y, hvy, hsvy, hcvy, y', hyy', hsyy', hcyy'⟩⟩ :=
    bichromatic_cycle_step hprop p hp hcard huv_mem
  dsimp only [c'] at hβα hcux hcxx' hcvy hcyy'
  rw [updateEdge_self] at hβα hcxx' hcyy'
  rw [updateEdge_ne _ _ hsux] at hcux
  rw [updateEdge_ne _ _ hsxx'] at hcxx'
  rw [updateEdge_ne _ _ hsvy] at hcvy
  rw [updateEdge_ne _ _ hsyy'] at hcyy'
  have hux' : G'.Adj u x := deleteEdge_adj.mpr ⟨hux, hsux⟩
  have hxx'' : G'.Adj x x' := deleteEdge_adj.mpr ⟨hxx', hsxx'⟩
  have hvy' : G'.Adj v y := deleteEdge_adj.mpr ⟨hvy, hsvy⟩
  have hyy'' : G'.Adj y y' := deleteEdge_adj.mpr ⟨hyy', hsyy'⟩
  exact ⟨β, mem_incidentColors.mpr ⟨x, hux', hcux⟩, mem_incidentColors.mpr ⟨y, hvy', hcvy⟩, hβα,
    ⟨x, hux', hcux, mem_incidentColors.mpr ⟨x', hxx'', hcxx'⟩⟩,
    ⟨y, hvy', hcvy, mem_incidentColors.mpr ⟨y', hyy'', hcyy'⟩⟩⟩

private lemma recolor_disjoint_acyclic {V : Type} [Fintype V] [DecidableEq V] {K : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : Sym2 V → Fin K} {u x : V} {γ : Fin K}
    (hc : IsAcyclicColoring G c) (hux : G.Adj u x)
    (hγu : γ ∉ incidentColors G c u) (hγx : γ ∉ incidentColors G c x)
    (hdisj : ∀ β, β ≠ c s(u, x) → β ∈ incidentColors G c u → β ∉ incidentColors G c x) :
    IsAcyclicColoring G (updateEdge c s(u, x) γ) := by
  set c' := updateEdge c s(u, x) γ
  have hprop : IsProper G c' := by
    intro a b d hab had hbd
    dsimp only [c']
    by_cases h1 : s(a, b) = s(u, x)
    · have h2 : s(a, d) ≠ s(u, x) := sym2_ne_of_adj_ne h1 hab.ne hbd
      rw [updateEdge, if_pos h1, updateEdge, if_neg h2]
      intro heq
      rw [Sym2.eq_iff] at h1
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hγu (mem_incidentColors.mpr ⟨d, had, heq.symm⟩)
      · exact hγx (mem_incidentColors.mpr ⟨d, had, heq.symm⟩)
    · by_cases h2 : s(a, d) = s(u, x)
      · rw [updateEdge, if_neg h1, updateEdge, if_pos h2]
        intro heq
        rw [Sym2.eq_iff] at h2
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hγu (mem_incidentColors.mpr ⟨b, hab, heq⟩)
        · exact hγx (mem_incidentColors.mpr ⟨b, hab, heq⟩)
      · rw [updateEdge_ne _ _ h1, updateEdge_ne _ _ h2]
        exact hc.1 a b d hab had hbd
  refine ⟨hprop, ?_⟩
  intro z p hp
  by_contra hlt
  push Not at hlt
  by_cases hmem : s(u, x) ∈ p.edges
  · obtain ⟨β, _, ⟨a, hua, hsua, hcua, _⟩, ⟨b, hxb, hsxb, hcxb, _⟩⟩ :=
      bichromatic_cycle_step hprop p hp hlt hmem
    dsimp only [c'] at hcua hcxb
    rw [updateEdge_ne _ _ hsua] at hcua
    rw [updateEdge_ne _ _ hsxb] at hcxb
    have hβ_ne : β ≠ c s(u, x) := by
      intro heq
      have hax : a ≠ x := fun h => hsua (by subst h; rfl)
      exact hc.1 u a x hua hux hax (hcua.trans heq)
    exact hdisj β hβ_ne (mem_incidentColors.mpr ⟨a, hua, hcua⟩)
      (mem_incidentColors.mpr ⟨b, hxb, hcxb⟩)
  · have h3 := hc.2 z p hp
    have heq_map : p.edges.map c' = p.edges.map c := by
      apply List.map_congr_left
      intro e he
      have hne : e ≠ s(u, x) := fun h => hmem (h ▸ he)
      exact updateEdge_ne c γ hne
    rw [heq_map] at hlt
    omega

/-! ### Δ = 0, Δ ≤ 1, Δ ≤ 2 -/

private theorem acyclic_maxDegree_zero {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : G.maxDegree = 0) :
    ∃ c : Sym2 V → Fin 2, IsAcyclicColoring G c := by
  refine ⟨fun _ => 0, ?_, ?_⟩
  · intro u v _ huv _ _
    have h1 : 1 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
    have hle := G.degree_le_maxDegree u
    omega
  · intro x p hp
    cases p with
    | nil => exact absurd rfl hp.ne_nil
    | @cons _ v _ hxv _ =>
      have h1 : 1 ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (SimpleGraph.mem_neighborFinset G x v).mpr hxv⟩
      have hle := G.degree_le_maxDegree x
      omega

private theorem acyclic_maxDegree_le_one {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h1 : G.maxDegree ≤ 1) :
    ∃ c : Sym2 V → Fin 3, IsAcyclicColoring G c := by
  have hprop : IsProper G (fun _ => (0 : Fin 3)) := by
    intro u v w huv huw hvw
    exfalso
    have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (SimpleGraph.mem_neighborFinset G u z).mpr huv
      · exact (SimpleGraph.mem_neighborFinset G u z).mpr huw
    have h2 : 2 ≤ G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      calc 2 = ({v, w} : Finset V).card := (Finset.card_pair hvw).symm
        _ ≤ (G.neighborFinset u).card := Finset.card_le_card hsub
    have hle := G.degree_le_maxDegree u
    omega
  refine ⟨fun _ => 0, hprop, ?_⟩
  intro x p hp
  cases p with
  | nil => exact absurd rfl hp.ne_nil
  | @cons _ v _ hxv q =>
    cases q with
    | nil => exact absurd rfl hxv.ne
    | @cons _ w _ hvw q' =>
      have hnodup := hp.edges_nodup
      simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
      have hwx : w ≠ x := fun h => hnodup.1 (Or.inl (by subst h; exact Sym2.eq_swap))
      exfalso
      exact hprop v w x hvw hxv.symm hwx rfl

private theorem acyclic_maxDegree_le_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h2 : G.maxDegree ≤ 2) :
    ∃ c : Sym2 V → Fin 4, IsAcyclicColoring G c := by
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.maxDegree ≤ 2 → ∃ c : Sym2 V → Fin 4, IsAcyclicColoring G c from
    this G.edgeFinset.card G rfl h2
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hcard hmax
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro u v _ huv _ _
        have : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
      · intro x p hp
        cases p with
        | nil => exact absurd rfl hp.ne_nil
        | @cons _ v _ hxv _ =>
          have : s(x, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxv
          rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        let G' := G.deleteEdges {s(u, v)}
        have hlt : G'.edgeFinset.card < m := hcard ▸ deleteEdge_edgeFinset_card_lt huv
        have hmax' : G'.maxDegree ≤ 2 := le_trans deleteEdge_maxDegree_le hmax
        obtain ⟨c, hc⟩ := ih G'.edgeFinset.card hlt G' rfl hmax'
        have hdu : G'.degree u ≤ 1 := by
          have hd1 : G'.degree u + 1 = G.degree u := deleteEdge_degree_fst huv
          have hd2 := G.degree_le_maxDegree u
          omega
        have hdv : G'.degree v ≤ 1 := by
          have hd1 : G'.degree v + 1 = G.degree v := deleteEdge_degree_snd huv
          have hd2 := G.degree_le_maxDegree v
          omega
        set U := incidentColors G' c u
        set W := incidentColors G' c v
        have hU : U.card ≤ 1 := le_trans (card_incidentColors_le G' c u) hdu
        have hW : W.card ≤ 1 := le_trans (card_incidentColors_le G' c v) hdv
        by_cases hinter : (U ∩ W).Nonempty
        · obtain ⟨β, hβ⟩ := hinter
          have hβU : β ∈ U := (Finset.mem_inter.mp hβ).1
          have hβW : β ∈ W := (Finset.mem_inter.mp hβ).2
          have hU_eq : U = {β} := by
            have hpos := Finset.card_pos.mpr ⟨β, hβU⟩
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : U.card = 1)
            rw [ha] at hβU; rw [← Finset.mem_singleton.mp hβU] at ha; exact ha
          have hW_eq : W = {β} := by
            have hpos := Finset.card_pos.mpr ⟨β, hβW⟩
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : W.card = 1)
            rw [ha] at hβW; rw [← Finset.mem_singleton.mp hβW] at ha; exact ha
          obtain ⟨x, hux, hcux⟩ := mem_incidentColors.mp hβU
          set Cx := incidentColors G' c x
          have hCx : Cx.card ≤ 2 := le_trans (card_incidentColors_le G' c x)
            (le_trans (G'.degree_le_maxDegree x) hmax')
          have hβCx : β ∈ Cx := mem_incidentColors.mpr ⟨u, hux.symm, by rwa [Sym2.eq_swap]⟩
          have hex : ∃ α : Fin 4, α ∉ Cx := by
            by_contra hall; push Not at hall
            have : (Finset.univ : Finset (Fin 4)).card ≤ Cx.card :=
              Finset.card_le_card (fun a _ => hall a)
            simp at this; omega
          obtain ⟨α, hαCx⟩ := hex
          have hαβ : α ≠ β := fun h => hαCx (h ▸ hβCx)
          have hαU : α ∉ U := by rw [hU_eq, Finset.mem_singleton]; exact hαβ
          have hαW : α ∉ W := by rw [hW_eq, Finset.mem_singleton]; exact hαβ
          refine ⟨updateEdge c s(u, v) α, proper_add_edge hc.1 hαU hαW, ?_⟩
          by_contra hbad
          obtain ⟨β', hβ'U, _, _, ⟨x', hux', hcux', hαx'⟩, _⟩ :=
            acyclic_add_edge_contra hc hαU hαW hbad
          have hβ'_eq : β' = β := by
            change β' ∈ U at hβ'U
            rw [hU_eq, Finset.mem_singleton] at hβ'U; exact hβ'U
          have hx'_eq : x' = x := unique_nbr_of_proper hc.1 hux' hux (hcux'.trans (hβ'_eq.trans hcux.symm))
          rw [hx'_eq] at hαx'
          exact hαCx hαx'
        · rw [Finset.not_nonempty_iff_eq_empty] at hinter
          have hUW : (U ∪ W).card ≤ 2 := by
            have := Finset.card_union_le U W; omega
          have hex : ∃ α : Fin 4, α ∉ U ∪ W := by
            by_contra hall; push Not at hall
            have : (Finset.univ : Finset (Fin 4)).card ≤ (U ∪ W).card :=
              Finset.card_le_card (fun a _ => hall a)
            simp at this; omega
          obtain ⟨α, hαUW⟩ := hex
          have hαU : α ∉ U := fun h => hαUW (Finset.mem_union_left _ h)
          have hαW : α ∉ W := fun h => hαUW (Finset.mem_union_right _ h)
          refine ⟨updateEdge c s(u, v) α, proper_add_edge hc.1 hαU hαW, ?_⟩
          by_contra hbad
          obtain ⟨β, hβU, hβW, _, _, _⟩ := acyclic_add_edge_contra hc hαU hαW hbad
          have : β ∈ U ∩ W := Finset.mem_inter.mpr ⟨hβU, hβW⟩
          rw [hinter] at this
          exact Finset.notMem_empty _ this

/-! ### Δ ≤ 3: Fiamčík (1978) / Skulrattanakulchai (2002) -/

private lemma card_sdiff_univ_fin {K : ℕ} (S : Finset (Fin K)) :
    (Finset.univ \ S).card + S.card = K := by
  have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  simpa using h

private lemma extend_subcubic_inter_le_one {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hmax : G.maxDegree ≤ 3) {c : Sym2 V → Fin 5}
    (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c)
    (hinter : (incidentColors (G.deleteEdges {s(u, v)}) c u ∩
               incidentColors (G.deleteEdges {s(u, v)}) c v).card ≤ 1) :
    ∃ c' : Sym2 V → Fin 5, IsAcyclicColoring G c' := by
  set G' := G.deleteEdges {s(u, v)}
  set U := incidentColors G' c u
  set W := incidentColors G' c v
  set A : Finset (Fin 5) := Finset.univ \ (U ∪ W)
  have hdu : G'.degree u ≤ 2 := by
    have hd1 : G'.degree u + 1 = G.degree u := deleteEdge_degree_fst huv
    have hd2 := G.degree_le_maxDegree u; omega
  have hdv : G'.degree v ≤ 2 := by
    have hd1 : G'.degree v + 1 = G.degree v := deleteEdge_degree_snd huv
    have hd2 := G.degree_le_maxDegree v; omega
  have hU : U.card ≤ 2 := le_trans (card_incidentColors_le G' c u) hdu
  have hW : W.card ≤ 2 := le_trans (card_incidentColors_le G' c v) hdv
  have hA_card : A.card + (U ∪ W).card = 5 := card_sdiff_univ_fin (U ∪ W)
  have hUW_inter : (U ∪ W).card + (U ∩ W).card = U.card + W.card :=
    Finset.card_union_add_card_inter U W
  by_cases hdir : ∃ α ∈ A, IsAcyclic G (updateEdge c s(u, v) α)
  · obtain ⟨α, hαA, hα_ac⟩ := hdir
    have hαUW : α ∉ U ∪ W := (Finset.mem_sdiff.mp hαA).2
    have hαU : α ∉ U := fun h => hαUW (Finset.mem_union_left _ h)
    have hαW : α ∉ W := fun h => hαUW (Finset.mem_union_right _ h)
    exact ⟨updateEdge c s(u, v) α, proper_add_edge hc.1 hαU hαW, hα_ac⟩
  · push Not at hdir
    have hA_pos : 0 < A.card := by omega
    obtain ⟨α₀, hα₀A⟩ := Finset.card_pos.mp hA_pos
    have hα₀UW : α₀ ∉ U ∪ W := (Finset.mem_sdiff.mp hα₀A).2
    have hα₀U : α₀ ∉ U := fun h => hα₀UW (Finset.mem_union_left _ h)
    have hα₀W : α₀ ∉ W := fun h => hα₀UW (Finset.mem_union_right _ h)
    obtain ⟨β, hβU, hβW, _, ⟨x, hux, hcux, _⟩, ⟨y, hvy, hcvy, _⟩⟩ :=
      acyclic_add_edge_contra hc hα₀U hα₀W (hdir α₀ hα₀A)
    have hβ_inter : β ∈ U ∩ W := Finset.mem_inter.mpr ⟨hβU, hβW⟩
    have hinter_eq1 : (U ∩ W).card = 1 := by
      have hpos := Finset.card_pos.mpr ⟨β, hβ_inter⟩; omega
    have hinter_eq : U ∩ W = {β} := by
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hinter_eq1
      rw [hb] at hβ_inter; rw [← Finset.mem_singleton.mp hβ_inter] at hb; exact hb
    set Cx := incidentColors G' c x
    set Cy := incidentColors G' c y
    have hmax' : G'.maxDegree ≤ 3 := le_trans deleteEdge_maxDegree_le hmax
    have hCx_le : Cx.card ≤ 3 := le_trans (card_incidentColors_le G' c x)
      (le_trans (G'.degree_le_maxDegree x) hmax')
    have hCy_le : Cy.card ≤ 3 := le_trans (card_incidentColors_le G' c y)
      (le_trans (G'.degree_le_maxDegree y) hmax')
    have hβCx : β ∈ Cx := mem_incidentColors.mpr ⟨u, hux.symm, by rwa [Sym2.eq_swap]⟩
    have hβCy : β ∈ Cy := mem_incidentColors.mpr ⟨v, hvy.symm, by rwa [Sym2.eq_swap]⟩
    have hA_sub_Cx : A ⊆ Cx.erase β := by
      intro α hαA
      have hαUW : α ∉ U ∪ W := (Finset.mem_sdiff.mp hαA).2
      have hαU : α ∉ U := fun h => hαUW (Finset.mem_union_left _ h)
      have hαW : α ∉ W := fun h => hαUW (Finset.mem_union_right _ h)
      obtain ⟨β', hβ'U, hβ'W, hβ'α, ⟨x', hux', hcux', hαx'⟩, _⟩ :=
        acyclic_add_edge_contra hc hαU hαW (hdir α hαA)
      have hβ'_eq : β' = β := by
        have : β' ∈ U ∩ W := Finset.mem_inter.mpr ⟨hβ'U, hβ'W⟩
        rw [hinter_eq, Finset.mem_singleton] at this; exact this
      have hx'_eq : x' = x := unique_nbr_of_proper hc.1 hux' hux (hcux'.trans (hβ'_eq.trans hcux.symm))
      rw [hx'_eq] at hαx'
      exact Finset.mem_erase.mpr ⟨hβ'_eq ▸ hβ'α.symm, hαx'⟩
    have hA_sub_Cy : A ⊆ Cy.erase β := by
      intro α hαA
      have hαUW : α ∉ U ∪ W := (Finset.mem_sdiff.mp hαA).2
      have hαU : α ∉ U := fun h => hαUW (Finset.mem_union_left _ h)
      have hαW : α ∉ W := fun h => hαUW (Finset.mem_union_right _ h)
      obtain ⟨β', hβ'U, hβ'W, hβ'α, _, ⟨y', hvy', hcvy', hαy'⟩⟩ :=
        acyclic_add_edge_contra hc hαU hαW (hdir α hαA)
      have hβ'_eq : β' = β := by
        have : β' ∈ U ∩ W := Finset.mem_inter.mpr ⟨hβ'U, hβ'W⟩
        rw [hinter_eq, Finset.mem_singleton] at this; exact this
      have hy'_eq : y' = y := unique_nbr_of_proper hc.1 hvy' hvy (hcvy'.trans (hβ'_eq.trans hcvy.symm))
      rw [hy'_eq] at hαy'
      exact Finset.mem_erase.mpr ⟨hβ'_eq ▸ hβ'α.symm, hαy'⟩
    have hCx_er : (Cx.erase β).card ≤ 2 := by
      have := Finset.card_erase_add_one hβCx; omega
    have hCy_er : (Cy.erase β).card ≤ 2 := by
      have := Finset.card_erase_add_one hβCy; omega
    have hA_le2 : A.card ≤ 2 := le_trans (Finset.card_le_card hA_sub_Cx) hCx_er
    have hU_eq2 : U.card = 2 := by omega
    have hW_eq2 : W.card = 2 := by omega
    have hA_eq2 : A.card = 2 := by omega
    have hCx_er_eq : Cx.erase β = A :=
      (Finset.eq_of_subset_of_card_le hA_sub_Cx (by omega)).symm
    have hCy_er_eq : Cy.erase β = A :=
      (Finset.eq_of_subset_of_card_le hA_sub_Cy (by omega)).symm
    have hU_er1 : (U.erase β).card = 1 := by
      have h1 : (U.erase β).card + 1 = U.card := Finset.card_erase_add_one hβU
      omega
    obtain ⟨γ, hU_er⟩ := Finset.card_eq_one.mp hU_er1
    have hγU_er : γ ∈ U.erase β := by rw [hU_er]; exact Finset.mem_singleton_self γ
    have hγβ : γ ≠ β := (Finset.mem_erase.mp hγU_er).1
    have hγU : γ ∈ U := (Finset.mem_erase.mp hγU_er).2
    have hW_er1 : (W.erase β).card = 1 := by
      have h1 : (W.erase β).card + 1 = W.card := Finset.card_erase_add_one hβW
      omega
    obtain ⟨δ, hW_er⟩ := Finset.card_eq_one.mp hW_er1
    have hδW_er : δ ∈ W.erase β := by rw [hW_er]; exact Finset.mem_singleton_self δ
    have hδβ : δ ≠ β := (Finset.mem_erase.mp hδW_er).1
    have hδW : δ ∈ W := (Finset.mem_erase.mp hδW_er).2
    have hγδ : γ ≠ δ := by
      intro heq
      have hmem : γ ∈ U ∩ W := Finset.mem_inter.mpr ⟨hγU, heq ▸ hδW⟩
      rw [hinter_eq, Finset.mem_singleton] at hmem
      exact hγβ hmem
    have hβ_notA : β ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hβU)
    have hγ_notA : γ ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hγU)
    have hδ_notA : δ ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hδW)
    have huv_ne : u ≠ v := huv.ne
    have hux_ne : u ≠ x := hux.ne
    have hvy_ne : v ≠ y := hvy.ne
    have hvx_ne : v ≠ x := by
      intro heq
      have h1 := (deleteEdge_adj.mp hux).2
      exact h1 (by subst heq; rfl)
    have huy_ne : u ≠ y := by
      intro heq
      have h1 := (deleteEdge_adj.mp hvy).2
      exact h1 (by subst heq; exact Sym2.eq_swap)
    have hxy_ne : x ≠ y := by
      intro heq
      have hxu : G'.Adj x u := hux.symm
      have hxv : G'.Adj x v := heq ▸ hvy.symm
      have hc1 : c s(x, u) = β := by rwa [Sym2.eq_swap]
      have hc2 : c s(x, v) = β := by rw [heq, Sym2.eq_swap]; exact hcvy
      exact hc.1 x u v hxu hxv huv_ne (hc1.trans hc2.symm)
    let c' : Sym2 V → Fin 5 :=
      updateEdge (updateEdge (updateEdge c s(u, x) δ) s(v, y) γ) s(u, v) β
    have hc'_uv : c' s(u, v) = β := updateEdge_self ..
    have hux_ne_uv : s(u, x) ≠ s(u, v) := (deleteEdge_adj.mp hux).2
    have hvy_ne_uv : s(v, y) ≠ s(u, v) := (deleteEdge_adj.mp hvy).2
    have hux_ne_vy : s(u, x) ≠ s(v, y) := by
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huv_ne h1
      · exact huy_ne h1
    have hc'_ux : c' s(u, x) = δ := by
      dsimp only [c']
      rw [updateEdge_ne _ _ hux_ne_uv, updateEdge_ne _ _ hux_ne_vy, updateEdge_self]
    have hc'_vy : c' s(v, y) = γ := by
      dsimp only [c']
      rw [updateEdge_ne _ _ hvy_ne_uv, updateEdge_self]
    have hc'_other : ∀ e, e ≠ s(u, v) → e ≠ s(u, x) → e ≠ s(v, y) → c' e = c e := by
      intro e h1 h2 h3
      dsimp only [c']
      rw [updateEdge_ne _ _ h1, updateEdge_ne _ _ h3, updateEdge_ne _ _ h2]
    have hu_col : ∀ w, G.Adj u w → w ≠ v → w ≠ x → c' s(u, w) = γ := by
      intro w huw hwv hwx
      have h1 : s(u, w) ≠ s(u, v) := sym2_ne_of_adj_ne rfl huv_ne hwv.symm
      have h2 : s(u, w) ≠ s(u, x) := sym2_ne_of_adj_ne rfl hux_ne hwx.symm
      have h3 : s(u, w) ≠ s(v, y) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv_ne h'
        · exact huy_ne h'
      rw [hc'_other _ h1 h2 h3]
      have huw' : G'.Adj u w := deleteEdge_adj.mpr ⟨huw, h1⟩
      have hmem : c s(u, w) ∈ U := mem_incidentColors.mpr ⟨w, huw', rfl⟩
      have hneβ : c s(u, w) ≠ β := fun h => hwx (unique_nbr_of_proper hc.1 huw' hux (h.trans hcux.symm))
      have hmem_er : c s(u, w) ∈ U.erase β := Finset.mem_erase.mpr ⟨hneβ, hmem⟩
      rw [hU_er, Finset.mem_singleton] at hmem_er; exact hmem_er
    have hv_col : ∀ w, G.Adj v w → w ≠ u → w ≠ y → c' s(v, w) = δ := by
      intro w hvw hwu hwy
      have h1 : s(v, w) ≠ s(u, v) := by
        rw [Sym2.eq_swap (a := u) (b := v)]
        exact sym2_ne_of_adj_ne rfl huv_ne.symm hwu.symm
      have h2 : s(v, w) ≠ s(u, x) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huv_ne.symm h'
        · exact hvx_ne h'
      have h3 : s(v, w) ≠ s(v, y) := sym2_ne_of_adj_ne rfl hvy_ne hwy.symm
      rw [hc'_other _ h1 h2 h3]
      have hvw' : G'.Adj v w := deleteEdge_adj.mpr ⟨hvw, h1⟩
      have hmem : c s(v, w) ∈ W := mem_incidentColors.mpr ⟨w, hvw', rfl⟩
      have hneβ : c s(v, w) ≠ β := fun h => hwy (unique_nbr_of_proper hc.1 hvw' hvy (h.trans hcvy.symm))
      have hmem_er : c s(v, w) ∈ W.erase β := Finset.mem_erase.mpr ⟨hneβ, hmem⟩
      rw [hW_er, Finset.mem_singleton] at hmem_er; exact hmem_er
    have hx_col : ∀ w, G.Adj x w → w ≠ u → c' s(x, w) ∈ A := by
      intro w hxw hwu
      have h1 : s(x, w) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hux_ne.symm h'
        · exact hvx_ne.symm h'
      have h2 : s(x, w) ≠ s(u, x) := by
        rw [Sym2.eq_swap (a := u) (b := x)]
        exact sym2_ne_of_adj_ne rfl hux_ne.symm hwu.symm
      have h3 : s(x, w) ≠ s(v, y) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact hvx_ne.symm h'
        · exact hxy_ne h'
      rw [hc'_other _ h1 h2 h3]
      have hxw' : G'.Adj x w := deleteEdge_adj.mpr ⟨hxw, h1⟩
      have hmem : c s(x, w) ∈ Cx := mem_incidentColors.mpr ⟨w, hxw', rfl⟩
      have hneβ : c s(x, w) ≠ β := fun h =>
        hwu (unique_nbr_of_proper hc.1 hxw' hux.symm (h.trans (by rw [Sym2.eq_swap]; exact hcux.symm)))
      rw [← hCx_er_eq]
      exact Finset.mem_erase.mpr ⟨hneβ, hmem⟩
    have hy_col : ∀ w, G.Adj y w → w ≠ v → c' s(y, w) ∈ A := by
      intro w hyw hwv
      have h1 : s(y, w) ≠ s(u, v) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huy_ne.symm h'
        · exact hvy_ne.symm h'
      have h2 : s(y, w) ≠ s(u, x) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h', _⟩ | ⟨h', _⟩
        · exact huy_ne.symm h'
        · exact hxy_ne.symm h'
      have h3 : s(y, w) ≠ s(v, y) := by
        rw [Sym2.eq_swap (a := v) (b := y)]
        exact sym2_ne_of_adj_ne rfl hvy_ne.symm hwv.symm
      rw [hc'_other _ h1 h2 h3]
      have hyw' : G'.Adj y w := deleteEdge_adj.mpr ⟨hyw, h1⟩
      have hmem : c s(y, w) ∈ Cy := mem_incidentColors.mpr ⟨w, hyw', rfl⟩
      have hneβ : c s(y, w) ≠ β := fun h =>
        hwv (unique_nbr_of_proper hc.1 hyw' hvy.symm (h.trans (by rw [Sym2.eq_swap]; exact hcvy.symm)))
      rw [← hCy_er_eq]
      exact Finset.mem_erase.mpr ⟨hneβ, hmem⟩
    have hprop : IsProper G c' := by
      intro a b d hab had hbd
      by_cases hau : a = u
      · subst a
        by_cases hbv : b = v
        · subst b
          rw [hc'_uv]
          by_cases hdx : d = x
          · subst d; rw [hc'_ux]; exact hδβ.symm
          · rw [hu_col d had hbd.symm hdx]; exact hγβ.symm
        · by_cases hbx : b = x
          · subst b
            rw [hc'_ux]
            by_cases hdv : d = v
            · subst d; rw [hc'_uv]; exact hδβ
            · rw [hu_col d had hdv hbd.symm]; exact hγδ.symm
          · rw [hu_col b hab hbv hbx]
            by_cases hdv : d = v
            · subst d; rw [hc'_uv]; exact hγβ
            · by_cases hdx : d = x
              · subst d; rw [hc'_ux]; exact hγδ
              · exfalso
                have hb1 : s(u, b) ≠ s(u, v) := sym2_ne_of_adj_ne rfl huv_ne (Ne.symm hbv)
                have hd1 : s(u, d) ≠ s(u, v) := sym2_ne_of_adj_ne rfl huv_ne (Ne.symm hdv)
                have hb2 : s(u, b) ≠ s(u, x) := sym2_ne_of_adj_ne rfl hux_ne (Ne.symm hbx)
                have hd2 : s(u, d) ≠ s(u, x) := sym2_ne_of_adj_ne rfl hux_ne (Ne.symm hdx)
                have hb3 : s(u, b) ≠ s(v, y) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact huv_ne h'
                  · exact huy_ne h'
                have hd3 : s(u, d) ≠ s(v, y) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact huv_ne h'
                  · exact huy_ne h'
                have hcb : c s(u, b) = γ := by rw [← hc'_other _ hb1 hb2 hb3]; exact hu_col b hab hbv hbx
                have hcd : c s(u, d) = γ := by rw [← hc'_other _ hd1 hd2 hd3]; exact hu_col d had hdv hdx
                exact hc.1 u b d (deleteEdge_adj.mpr ⟨hab, hb1⟩) (deleteEdge_adj.mpr ⟨had, hd1⟩) hbd (hcb.trans hcd.symm)
      · by_cases hav : a = v
        · subst a
          by_cases hbu : b = u
          · subst b
            rw [Sym2.eq_swap (a := v) (b := u), hc'_uv]
            by_cases hdy : d = y
            · subst d; rw [hc'_vy]; exact hγβ.symm
            · rw [hv_col d had hbd.symm hdy]; exact hδβ.symm
          · by_cases hby : b = y
            · subst b
              rw [hc'_vy]
              by_cases hdu' : d = u
              · subst d; rw [Sym2.eq_swap (a := v) (b := u), hc'_uv]; exact hγβ
              · rw [hv_col d had hdu' hbd.symm]; exact hγδ
            · rw [hv_col b hab hbu hby]
              by_cases hdu' : d = u
              · subst d; rw [Sym2.eq_swap (a := v) (b := u), hc'_uv]; exact hδβ
              · by_cases hdy : d = y
                · subst d; rw [hc'_vy]; exact hγδ.symm
                · exfalso
                  have hb1 : s(v, b) ≠ s(u, v) := by
                    rw [Sym2.eq_swap (a := u) (b := v)]
                    exact sym2_ne_of_adj_ne rfl huv_ne.symm (Ne.symm hbu)
                  have hd1 : s(v, d) ≠ s(u, v) := by
                    rw [Sym2.eq_swap (a := u) (b := v)]
                    exact sym2_ne_of_adj_ne rfl huv_ne.symm (Ne.symm hdu')
                  have hb2 : s(v, b) ≠ s(u, x) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huv_ne.symm h'
                    · exact hvx_ne h'
                  have hd2 : s(v, d) ≠ s(u, x) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huv_ne.symm h'
                    · exact hvx_ne h'
                  have hb3 : s(v, b) ≠ s(v, y) := sym2_ne_of_adj_ne rfl hvy_ne (Ne.symm hby)
                  have hd3 : s(v, d) ≠ s(v, y) := sym2_ne_of_adj_ne rfl hvy_ne (Ne.symm hdy)
                  have hcb : c s(v, b) = δ := by rw [← hc'_other _ hb1 hb2 hb3]; exact hv_col b hab hbu hby
                  have hcd : c s(v, d) = δ := by rw [← hc'_other _ hd1 hd2 hd3]; exact hv_col d had hdu' hdy
                  exact hc.1 v b d (deleteEdge_adj.mpr ⟨hab, hb1⟩) (deleteEdge_adj.mpr ⟨had, hd1⟩) hbd (hcb.trans hcd.symm)
        · by_cases hax : a = x
          · subst a
            by_cases hbu : b = u
            · subst b
              rw [Sym2.eq_swap (a := x) (b := u), hc'_ux]
              have hmem := hx_col d had hbd.symm
              intro heq; exact hδ_notA (heq ▸ hmem)
            · by_cases hdu' : d = u
              · subst d
                rw [Sym2.eq_swap (a := x) (b := u), hc'_ux]
                have hmem := hx_col b hab hbu
                intro heq; exact hδ_notA (heq ▸ hmem)
              · have hb1 : s(x, b) ≠ s(u, v) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact hux_ne.symm h'
                  · exact hvx_ne.symm h'
                have hd1 : s(x, d) ≠ s(u, v) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact hux_ne.symm h'
                  · exact hvx_ne.symm h'
                have hb2 : s(x, b) ≠ s(u, x) := by
                  rw [Sym2.eq_swap (a := u) (b := x)]
                  exact sym2_ne_of_adj_ne rfl hux_ne.symm (Ne.symm hbu)
                have hd2 : s(x, d) ≠ s(u, x) := by
                  rw [Sym2.eq_swap (a := u) (b := x)]
                  exact sym2_ne_of_adj_ne rfl hux_ne.symm (Ne.symm hdu')
                have hb3 : s(x, b) ≠ s(v, y) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact hvx_ne.symm h'
                  · exact hxy_ne h'
                have hd3 : s(x, d) ≠ s(v, y) := fun h => by
                  rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                  · exact hvx_ne.symm h'
                  · exact hxy_ne h'
                rw [hc'_other _ hb1 hb2 hb3, hc'_other _ hd1 hd2 hd3]
                exact hc.1 x b d (deleteEdge_adj.mpr ⟨hab, hb1⟩) (deleteEdge_adj.mpr ⟨had, hd1⟩) hbd
          · by_cases hay : a = y
            · subst a
              by_cases hbv : b = v
              · subst b
                rw [Sym2.eq_swap (a := y) (b := v), hc'_vy]
                have hmem := hy_col d had hbd.symm
                intro heq; exact hγ_notA (heq ▸ hmem)
              · by_cases hdv : d = v
                · subst d
                  rw [Sym2.eq_swap (a := y) (b := v), hc'_vy]
                  have hmem := hy_col b hab hbv
                  intro heq; exact hγ_notA (heq ▸ hmem)
                · have hb1 : s(y, b) ≠ s(u, v) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huy_ne.symm h'
                    · exact hvy_ne.symm h'
                  have hd1 : s(y, d) ≠ s(u, v) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huy_ne.symm h'
                    · exact hvy_ne.symm h'
                  have hb2 : s(y, b) ≠ s(u, x) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huy_ne.symm h'
                    · exact hxy_ne.symm h'
                  have hd2 : s(y, d) ≠ s(u, x) := fun h => by
                    rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                    · exact huy_ne.symm h'
                    · exact hxy_ne.symm h'
                  have hb3 : s(y, b) ≠ s(v, y) := by
                    rw [Sym2.eq_swap (a := v) (b := y)]
                    exact sym2_ne_of_adj_ne rfl hvy_ne.symm (Ne.symm hbv)
                  have hd3 : s(y, d) ≠ s(v, y) := by
                    rw [Sym2.eq_swap (a := v) (b := y)]
                    exact sym2_ne_of_adj_ne rfl hvy_ne.symm (Ne.symm hdv)
                  rw [hc'_other _ hb1 hb2 hb3, hc'_other _ hd1 hd2 hd3]
                  exact hc.1 y b d (deleteEdge_adj.mpr ⟨hab, hb1⟩) (deleteEdge_adj.mpr ⟨had, hd1⟩) hbd
            · have hb1 : s(a, b) ≠ s(u, v) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hau h'
                · exact hav h'
              have hd1 : s(a, d) ≠ s(u, v) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hau h'
                · exact hav h'
              have hb2 : s(a, b) ≠ s(u, x) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hau h'
                · exact hax h'
              have hd2 : s(a, d) ≠ s(u, x) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hau h'
                · exact hax h'
              have hb3 : s(a, b) ≠ s(v, y) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hav h'
                · exact hay h'
              have hd3 : s(a, d) ≠ s(v, y) := fun h => by
                rw [Sym2.eq_iff] at h; rcases h with ⟨h', _⟩ | ⟨h', _⟩
                · exact hav h'
                · exact hay h'
              rw [hc'_other _ hb1 hb2 hb3, hc'_other _ hd1 hd2 hd3]
              exact hc.1 a b d (deleteEdge_adj.mpr ⟨hab, hb1⟩) (deleteEdge_adj.mpr ⟨had, hd1⟩) hbd
    refine ⟨c', hprop, ?_⟩
    intro z p hp
    by_contra hlt
    push Not at hlt
    by_cases hux_mem : s(u, x) ∈ p.edges
    · obtain ⟨ξ, _, ⟨a, hua, hsua, hcua, _⟩, ⟨b, hxb, hsxb, hcxb, _⟩⟩ :=
        bichromatic_cycle_step hprop p hp hlt hux_mem
      have hbu : b ≠ u := fun h => hsxb (by subst h; exact Sym2.eq_swap)
      have hξA : ξ ∈ A := hcxb ▸ hx_col b hxb hbu
      have hax' : a ≠ x := fun h => hsua (by subst h; rfl)
      by_cases hav' : a = v
      · subst hav'; rw [hc'_uv] at hcua; exact hβ_notA (hcua ▸ hξA)
      · rw [hu_col a hua hav' hax'] at hcua; exact hγ_notA (hcua ▸ hξA)
    · by_cases hvy_mem : s(v, y) ∈ p.edges
      · obtain ⟨ξ, _, ⟨a, hva, hsva, hcva, _⟩, ⟨b, hyb, hsyb, hcyb, _⟩⟩ :=
          bichromatic_cycle_step hprop p hp hlt hvy_mem
        have hbv : b ≠ v := fun h => hsyb (by subst h; exact Sym2.eq_swap)
        have hξA : ξ ∈ A := hcyb ▸ hy_col b hyb hbv
        have hay' : a ≠ y := fun h => hsva (by subst h; rfl)
        by_cases hau' : a = u
        · subst hau'; rw [Sym2.eq_swap, hc'_uv] at hcva; exact hβ_notA (hcva ▸ hξA)
        · rw [hv_col a hva hau' hay'] at hcva; exact hδ_notA (hcva ▸ hξA)
      · by_cases huv_mem : s(u, v) ∈ p.edges
        · obtain ⟨ξ, _, ⟨a, hua, hsua, hcua, a', haa', _, hcaa'⟩,
              ⟨b, hvb, hsvb, hcvb, b', hbb', _, hcbb'⟩⟩ :=
            bichromatic_cycle_step hprop p hp hlt huv_mem
          rw [hc'_uv] at hcaa' hcbb'
          have hav' : a ≠ v := fun h => hsua (by subst h; rfl)
          by_cases hax' : a = x
          · subst hax'
            by_cases ha'u : a' = u
            · subst ha'u; rw [Sym2.eq_swap, hc'_ux] at hcaa'; exact hδβ hcaa'
            · exact hβ_notA (hcaa' ▸ hx_col a' haa' ha'u)
          · have hξγ : ξ = γ := by rw [hu_col a hua hav' hax'] at hcua; exact hcua.symm
            have hby' : b = y := unique_nbr_of_proper hprop hvb (deleteEdge_adj.mp hvy).1
              (hcvb.trans (hξγ.trans hc'_vy.symm))
            subst hby'
            by_cases hb'v : b' = v
            · subst hb'v; rw [Sym2.eq_swap, hc'_vy] at hcbb'; exact hγβ hcbb'
            · exact hβ_notA (hcbb' ▸ hy_col b' hbb' hb'v)
        · have htr : ∀ e ∈ p.edges, e ∈ G'.edgeSet := by
            intro e he
            simp only [G', SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
            exact ⟨Walk.edges_subset_edgeSet p he, fun h => huv_mem (h ▸ he)⟩
          have h3 := hc.2 z (p.transfer G' htr) (hp.transfer htr)
          have heq_map : (p.transfer G' htr).edges.map c = p.edges.map c' := by
            rw [Walk.edges_transfer]
            apply List.map_congr_left
            intro e he
            exact (hc'_other e (fun h => huv_mem (h ▸ he)) (fun h => hux_mem (h ▸ he))
              (fun h => hvy_mem (h ▸ he))).symm
          rw [heq_map] at h3
          omega

private lemma extend_subcubic_inter_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hmax : G.maxDegree ≤ 3) {c : Sym2 V → Fin 5}
    (hc : IsAcyclicColoring (G.deleteEdges {s(u, v)}) c)
    (hinter : (incidentColors (G.deleteEdges {s(u, v)}) c u ∩
               incidentColors (G.deleteEdges {s(u, v)}) c v).card = 2) :
    ∃ c' : Sym2 V → Fin 5, IsAcyclicColoring G c' := by
  set G' := G.deleteEdges {s(u, v)}
  set U := incidentColors G' c u
  set W := incidentColors G' c v
  set A : Finset (Fin 5) := Finset.univ \ (U ∪ W)
  have hdu : G'.degree u ≤ 2 := by
    have hd1 : G'.degree u + 1 = G.degree u := deleteEdge_degree_fst huv
    have hd2 := G.degree_le_maxDegree u; omega
  have hdv : G'.degree v ≤ 2 := by
    have hd1 : G'.degree v + 1 = G.degree v := deleteEdge_degree_snd huv
    have hd2 := G.degree_le_maxDegree v; omega
  have hU : U.card ≤ 2 := le_trans (card_incidentColors_le G' c u) hdu
  have hW : W.card ≤ 2 := le_trans (card_incidentColors_le G' c v) hdv
  have hU_eq : U = U ∩ W := (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm
  have hW_eq : W = U ∩ W := (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm
  have hUW : U ∪ W = U := by rw [hW_eq, ← hU_eq, Finset.union_idempotent]
  have hU_card : U.card = 2 := by rw [hU_eq]; exact hinter
  have hA_card : A.card = 3 := by
    have h1 : A.card + (U ∪ W).card = 5 := card_sdiff_univ_fin (U ∪ W)
    rw [hUW, hU_card] at h1; omega
  by_cases hdir : ∃ α ∈ A, IsAcyclic G (updateEdge c s(u, v) α)
  · obtain ⟨α, hαA, hα_ac⟩ := hdir
    have hαUW : α ∉ U ∪ W := (Finset.mem_sdiff.mp hαA).2
    exact ⟨updateEdge c s(u, v) α, proper_add_edge hc.1 (fun h => hαUW (Finset.mem_union_left _ h))
      (fun h => hαUW (Finset.mem_union_right _ h)), hα_ac⟩
  · push Not at hdir
    obtain ⟨β₁, β₂, hβ12, hU_pair⟩ := Finset.card_eq_two.mp hU_card
    have hβ₁U : β₁ ∈ U := by rw [hU_pair]; simp
    have hβ₂U : β₂ ∈ U := by rw [hU_pair]; simp
    obtain ⟨x₁, hux₁, hcux₁⟩ := mem_incidentColors.mp hβ₁U
    obtain ⟨x₂, hux₂, hcux₂⟩ := mem_incidentColors.mp hβ₂U
    set C₁ := (incidentColors G' c x₁).erase β₁
    set C₂ := (incidentColors G' c x₂).erase β₂
    have hmax' : G'.maxDegree ≤ 3 := le_trans deleteEdge_maxDegree_le hmax
    have hβ₁C₁ : β₁ ∈ incidentColors G' c x₁ :=
      mem_incidentColors.mpr ⟨u, hux₁.symm, by rwa [Sym2.eq_swap]⟩
    have hβ₂C₂ : β₂ ∈ incidentColors G' c x₂ :=
      mem_incidentColors.mpr ⟨u, hux₂.symm, by rwa [Sym2.eq_swap]⟩
    have hC₁_le : C₁.card ≤ 2 := by
      have h1 := le_trans (card_incidentColors_le G' c x₁) (le_trans (G'.degree_le_maxDegree x₁) hmax')
      have h2 : C₁.card + 1 = (incidentColors G' c x₁).card := Finset.card_erase_add_one hβ₁C₁
      omega
    have hC₂_le : C₂.card ≤ 2 := by
      have h1 := le_trans (card_incidentColors_le G' c x₂) (le_trans (G'.degree_le_maxDegree x₂) hmax')
      have h2 : C₂.card + 1 = (incidentColors G' c x₂).card := Finset.card_erase_add_one hβ₂C₂
      omega
    have hA_sub : A ⊆ C₁ ∪ C₂ := by
      intro α hαA
      have hαUW : α ∉ U ∪ W := (Finset.mem_sdiff.mp hαA).2
      have hαU : α ∉ U := fun h => hαUW (Finset.mem_union_left _ h)
      have hαW : α ∉ W := fun h => hαUW (Finset.mem_union_right _ h)
      obtain ⟨β, hβU, _, hβα, ⟨x', hux', hcux', hαx'⟩, _⟩ :=
        acyclic_add_edge_contra hc hαU hαW (hdir α hαA)
      have hβU' : β ∈ ({β₁, β₂} : Finset (Fin 5)) := hU_pair ▸ hβU
      simp only [Finset.mem_insert, Finset.mem_singleton] at hβU'
      rcases hβU' with rfl | rfl
      · have hx' : x' = x₁ := unique_nbr_of_proper hc.1 hux' hux₁ (hcux'.trans hcux₁.symm)
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hβα.symm, hx' ▸ hαx'⟩)
      · have hx' : x' = x₂ := unique_nbr_of_proper hc.1 hux' hux₂ (hcux'.trans hcux₂.symm)
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hβα.symm, hx' ▸ hαx'⟩)
    have hrecolor : ∀ (β₀ βo : Fin 5) (x₀ : V),
        U = {β₀, βo} → β₀ ≠ βo → G'.Adj u x₀ → c s(u, x₀) = β₀ →
        (A ∩ (incidentColors G' c x₀).erase β₀).card = 2 →
        ((incidentColors G' c x₀).erase β₀).card ≤ 2 →
        ∃ c' : Sym2 V → Fin 5, IsAcyclicColoring G c' := by
      intro β₀ βo x₀ hUp hne hux₀ hcux₀ hI2 hCle2
      set Cx₀ := incidentColors G' c x₀
      have hsub_A : Cx₀.erase β₀ ⊆ A := by
        have heq : A ∩ Cx₀.erase β₀ = Cx₀.erase β₀ :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        rw [← heq]; exact Finset.inter_subset_left
      have hne_sdiff : (A \ Cx₀.erase β₀).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_eq_card hsub_A
        omega
      obtain ⟨γ, hγ⟩ := hne_sdiff
      have hγA : γ ∈ A := (Finset.mem_sdiff.mp hγ).1
      have hγ_notCer : γ ∉ Cx₀.erase β₀ := (Finset.mem_sdiff.mp hγ).2
      have hγUW : γ ∉ U ∪ W := (Finset.mem_sdiff.mp hγA).2
      have hγU : γ ∉ U := fun h => hγUW (Finset.mem_union_left _ h)
      have hγβ₀ : γ ≠ β₀ := fun h => hγU (by rw [hUp, h]; simp)
      have hγCx₀ : γ ∉ Cx₀ := fun h => hγ_notCer (Finset.mem_erase.mpr ⟨hγβ₀, h⟩)
      have hdisj : ∀ ξ, ξ ≠ c s(u, x₀) → ξ ∈ incidentColors G' c u → ξ ∉ incidentColors G' c x₀ := by
        intro ξ hξ hξU hξCx
        rw [hcux₀] at hξ
        have hξA : ξ ∈ A := hsub_A (Finset.mem_erase.mpr ⟨hξ, hξCx⟩)
        exact (Finset.mem_sdiff.mp hξA).2 (Finset.mem_union_left _ hξU)
      have hc₁ : IsAcyclicColoring G' (updateEdge c s(u, x₀) γ) :=
        recolor_disjoint_acyclic hc hux₀ hγU hγCx₀ hdisj
      have hinter₁ : (incidentColors G' (updateEdge c s(u, x₀) γ) u ∩
                      incidentColors G' (updateEdge c s(u, x₀) γ) v).card ≤ 1 := by
        have hsub1 : incidentColors G' (updateEdge c s(u, x₀) γ) u ∩
                     incidentColors G' (updateEdge c s(u, x₀) γ) v ⊆ {βo} := by
          intro ξ hξ
          obtain ⟨hξu, hξv⟩ := Finset.mem_inter.mp hξ
          obtain ⟨a, hua, hcua⟩ := mem_incidentColors.mp hξu
          obtain ⟨b, hvb, hcvb⟩ := mem_incidentColors.mp hξv
          have hsvb_ne : s(v, b) ≠ s(u, x₀) := by
            intro h; rw [Sym2.eq_iff] at h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact huv.ne.symm h1
            · subst h1; exact (deleteEdge_adj.mp hux₀).2 (by rw [Sym2.eq_swap])
          rw [updateEdge_ne _ _ hsvb_ne] at hcvb
          have hξW : ξ ∈ W := mem_incidentColors.mpr ⟨b, hvb, hcvb⟩
          have hξU : ξ ∈ U := by rw [hU_eq, ← hW_eq]; exact hξW
          by_cases hax₀ : a = x₀
          · subst hax₀; rw [updateEdge_self] at hcua
            exact absurd (hcua ▸ hξU) hγU
          · have hsua_ne : s(u, a) ≠ s(u, x₀) := sym2_ne_of_adj_ne rfl hux₀.ne (Ne.symm hax₀)
            rw [updateEdge_ne _ _ hsua_ne] at hcua
            have hξ_ne_β₀ : ξ ≠ β₀ := fun h =>
              hax₀ (unique_nbr_of_proper hc.1 hua hux₀ (hcua.trans (h.trans hcux₀.symm)))
            rw [hUp, Finset.mem_insert, Finset.mem_singleton] at hξU
            exact Finset.mem_singleton.mpr (hξU.resolve_left hξ_ne_β₀)
        calc (incidentColors G' (updateEdge c s(u, x₀) γ) u ∩
              incidentColors G' (updateEdge c s(u, x₀) γ) v).card
            ≤ ({βo} : Finset (Fin 5)).card := Finset.card_le_card hsub1
          _ = 1 := Finset.card_singleton βo
      exact extend_subcubic_inter_le_one huv hmax hc₁ hinter₁
    have hsum : (A ∩ C₁).card + (A ∩ C₂).card ≥ 3 := by
      have h1 : A ⊆ (A ∩ C₁) ∪ (A ∩ C₂) := by
        intro α hα
        rcases Finset.mem_union.mp (hA_sub hα) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hα, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hα, h⟩)
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_union_le (A ∩ C₁) (A ∩ C₂)
      omega
    have hI1_le : (A ∩ C₁).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) hC₁_le
    have hI2_le : (A ∩ C₂).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_right) hC₂_le
    by_cases hcase : (A ∩ C₁).card = 2
    · exact hrecolor β₁ β₂ x₁ hU_pair hβ12 hux₁ hcux₁ hcase hC₁_le
    · have hcase2 : (A ∩ C₂).card = 2 := by omega
      have hU_pair2 : U = {β₂, β₁} := by rw [hU_pair, Finset.pair_comm]
      exact hrecolor β₂ β₁ x₂ hU_pair2 hβ12.symm hux₂ hcux₂ hcase2 hC₂_le

private theorem acyclic_maxDegree_le_three {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h3 : G.maxDegree ≤ 3) :
    ∃ c : Sym2 V → Fin 5, IsAcyclicColoring G c := by
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → G.maxDegree ≤ 3 → ∃ c : Sym2 V → Fin 5, IsAcyclicColoring G c from
    this G.edgeFinset.card G rfl h3
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hcard hmax
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro u v _ huv _ _
        have : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr huv
        rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
      · intro x p hp
        cases p with
        | nil => exact absurd rfl hp.ne_nil
        | @cons _ v _ hxv _ =>
          have : s(x, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxv
          rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
    · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        let G' := G.deleteEdges {s(u, v)}
        have hlt : G'.edgeFinset.card < m := hcard ▸ deleteEdge_edgeFinset_card_lt huv
        have hmax' : G'.maxDegree ≤ 3 := le_trans deleteEdge_maxDegree_le hmax
        obtain ⟨c, hc⟩ := ih G'.edgeFinset.card hlt G' rfl hmax'
        have hdu : G'.degree u ≤ 2 := by
          have hd1 : G'.degree u + 1 = G.degree u := deleteEdge_degree_fst huv
          have hd2 := G.degree_le_maxDegree u; omega
        have hinter_le2 : (incidentColors G' c u ∩ incidentColors G' c v).card ≤ 2 :=
          le_trans (Finset.card_le_card Finset.inter_subset_left)
            (le_trans (card_incidentColors_le G' c u) hdu)
        by_cases h2 : (incidentColors G' c u ∩ incidentColors G' c v).card = 2
        · exact extend_subcubic_inter_two huv hmax hc h2
        · exact extend_subcubic_inter_le_one huv hmax hc
            (show (incidentColors G' c u ∩ incidentColors G' c v).card ≤ 1 by omega)

/-! ### Connected-component reduction helpers -/

private lemma induced_component_connected {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) :
    (G.induce {x : V | G.connectedComponentMk x = C}).Connected := by
  have hne : Nonempty {x : V // G.connectedComponentMk x = C} := by
    obtain ⟨x, hx⟩ := C.nonempty_supp
    exact ⟨⟨x, hx⟩⟩
  refine @SimpleGraph.Connected.mk _ _ (fun a b => ?_) hne
  have hreach : G.Reachable a.1 b.1 :=
    SimpleGraph.ConnectedComponent.exact (a.2.trans b.2.symm)
  obtain ⟨w⟩ := hreach
  have hw : ∀ z ∈ w.support, z ∈ {x : V | G.connectedComponentMk x = C} := by
    intro z hz
    have hrz : G.Reachable a.1 z := ⟨w.takeUntil z hz⟩
    exact (SimpleGraph.ConnectedComponent.sound hrz).symm.trans a.2
  exact ⟨w.induce {x : V | G.connectedComponentMk x = C} hw⟩

private lemma induced_maxDegree_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [DecidablePred (· ∈ s)] :
    (G.induce s).maxDegree ≤ G.maxDegree := by
  apply maxDegree_le_of_forall_degree_le
  intro a
  have hle : (G.induce s).degree a ≤ G.degree a.1 := by
    simp only [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ((G.induce s).neighborFinset a).image Subtype.val ⊆ G.neighborFinset a.1 := by
      intro w hw
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
      exact (SimpleGraph.mem_neighborFinset G a.1 b.1).mpr
        ((SimpleGraph.mem_neighborFinset (G.induce s) a b).mp hb)
    calc ((G.induce s).neighborFinset a).card
        = (((G.induce s).neighborFinset a).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (G.neighborFinset a.1).card := Finset.card_le_card hsub
  exact le_trans hle (G.degree_le_maxDegree a.1)

private lemma walk_induce_edges_map {V : Type} {G : SimpleGraph V} {s : Set V} {u v : V}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ s) :
    (w.induce s hw).edges.map (Sym2.map Subtype.val) = w.edges := by
  induction w with
  | nil => rfl
  | @cons a b c hab q ih =>
    simp only [Walk.induce_cons, Walk.edges_cons, List.map_cons, Sym2.map_mk]
    congr 1
    exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))

private lemma walk_induce_support_map {V : Type} {G : SimpleGraph V} {s : Set V} {u v : V}
    (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ s) :
    (w.induce s hw).support.map Subtype.val = w.support := by
  induction w with
  | nil => rfl
  | @cons a b c hab q ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.map_cons]
    congr 1
    exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))

private lemma walk_induce_isCycle {V : Type} {G : SimpleGraph V} {s : Set V} {x : V}
    (p : G.Walk x x) (hp : p.IsCycle) (hp_s : ∀ z ∈ p.support, z ∈ s) :
    (p.induce s hp_s).IsCycle := by
  refine ⟨⟨⟨?edges⟩, ?ne_nil⟩, ?supp⟩
  · have hnd : ((p.induce s hp_s).edges.map (Sym2.map Subtype.val)).Nodup := by
      rw [walk_induce_edges_map]; exact hp.edges_nodup
    exact List.Nodup.of_map _ hnd
  · intro hnil
    cases p with
    | nil => exact hp.ne_nil rfl
    | cons _ _ => simp [Walk.induce_cons] at hnil
  · have hnd : ((p.induce s hp_s).support.tail.map Subtype.val).Nodup := by
      rw [List.map_tail, walk_induce_support_map]
      exact hp.support_nodup
    exact List.Nodup.of_map _ hnd

/-! ### Hypotheses and main reduction theorem -/

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → G.maxDegree = 4 →
    ∃ c : Sym2 V → Fin 6,
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 5 ≤ G.maxDegree →
    ∃ c : Sym2 V → Fin (G.maxDegree + 2),
      (∀ u v w : V, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)) ∧
      ∀ (x : V) (p : G.Walk x x), p.IsCycle → 3 ≤ (p.edges.map c).toFinset.card

theorem main : H1 → H2 → type_of% @OMA.S_opg_acyclic_edge_coloring.main := by
  intro h1 h2 V _ G _
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq G.ConnectedComponent := Classical.decEq G.ConnectedComponent
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ c : Sym2 {x : V // G.connectedComponentMk x = C} → Fin (G.maxDegree + 2),
        IsAcyclicColoring (G.induce {x : V | G.connectedComponentMk x = C}) c := by
    intro C
    let HC := G.induce {x : V | G.connectedComponentMk x = C}
    have hconn : HC.Connected := induced_component_connected G C
    have hle : HC.maxDegree ≤ G.maxDegree := induced_maxDegree_le G _
    by_cases h0 : HC.maxDegree = 0
    · obtain ⟨c, hc⟩ := acyclic_maxDegree_zero HC h0
      exact ⟨_, castLE_isAcyclicColoring (by omega) hc⟩
    · by_cases h1d : HC.maxDegree ≤ 1
      · obtain ⟨c, hc⟩ := acyclic_maxDegree_le_one HC h1d
        exact ⟨_, castLE_isAcyclicColoring (by omega) hc⟩
      · by_cases h2d : HC.maxDegree ≤ 2
        · obtain ⟨c, hc⟩ := acyclic_maxDegree_le_two HC h2d
          exact ⟨_, castLE_isAcyclicColoring (by omega) hc⟩
        · by_cases h3d : HC.maxDegree ≤ 3
          · obtain ⟨c, hc⟩ := acyclic_maxDegree_le_three HC h3d
            exact ⟨_, castLE_isAcyclicColoring (by omega) hc⟩
          · by_cases h4d : HC.maxDegree = 4
            · obtain ⟨c, hc1, hc2⟩ := h1 _ HC hconn h4d
              exact ⟨_, castLE_isAcyclicColoring (by omega) ⟨hc1, hc2⟩⟩
            · have h5d : 5 ≤ HC.maxDegree := by omega
              obtain ⟨c, hc1, hc2⟩ := h2 _ HC hconn h5d
              exact ⟨_, castLE_isAcyclicColoring (by omega) ⟨hc1, hc2⟩⟩
  choose col hcol using hcomp
  have hcol_symm : ∀ (C₁ C₂ : G.ConnectedComponent) (h : C₁ = C₂)
      (a b : {x : V // G.connectedComponentMk x = C₁}),
      col C₁ s(a, b) = col C₂ s(⟨b.1, b.2.trans h⟩, ⟨a.1, a.2.trans h⟩) := by
    rintro C₁ _ rfl a b
    exact congrArg (col C₁) Sym2.eq_swap
  let c : Sym2 V → Fin (G.maxDegree + 2) :=
    Sym2.lift ⟨fun u v =>
      if h : G.connectedComponentMk u = G.connectedComponentMk v then
        col (G.connectedComponentMk u) s(⟨u, rfl⟩, ⟨v, h.symm⟩)
      else 0, by
      intro u v
      dsimp only
      by_cases h : G.connectedComponentMk u = G.connectedComponentMk v
      · rw [dif_pos h, dif_pos h.symm]
        exact hcol_symm _ _ h ⟨u, rfl⟩ ⟨v, h.symm⟩
      · rw [dif_neg h, dif_neg (Ne.symm h)]⟩
  have hc_same : ∀ (C : G.ConnectedComponent) (a b : {x : V // G.connectedComponentMk x = C}),
      c s(a.1, b.1) = col C s(a, b) := by
    intro C ⟨u, hu⟩ ⟨v, hv⟩
    have h : G.connectedComponentMk u = G.connectedComponentMk v := hu.trans hv.symm
    change (if h' : G.connectedComponentMk u = G.connectedComponentMk v then
      col (G.connectedComponentMk u) s(⟨u, rfl⟩, ⟨v, h'.symm⟩) else 0) = col C s(⟨u, hu⟩, ⟨v, hv⟩)
    rw [dif_pos h]
    subst hu
    rfl
  refine ⟨c, ?_, ?_⟩
  · intro u v w huv huw hvw
    let C := G.connectedComponentMk u
    have hvC : G.connectedComponentMk v = C := (SimpleGraph.ConnectedComponent.sound huv.reachable).symm
    have hwC : G.connectedComponentMk w = C := (SimpleGraph.ConnectedComponent.sound huw.reachable).symm
    rw [hc_same C ⟨u, rfl⟩ ⟨v, hvC⟩, hc_same C ⟨u, rfl⟩ ⟨w, hwC⟩]
    exact (hcol C).1 ⟨u, rfl⟩ ⟨v, hvC⟩ ⟨w, hwC⟩ huv huw (fun h => hvw (congrArg Subtype.val h))
  · intro x p hp
    let C := G.connectedComponentMk x
    have hsupp : ∀ z ∈ p.support, z ∈ {y : V | G.connectedComponentMk y = C} := by
      intro z hz
      exact (SimpleGraph.ConnectedComponent.sound ⟨p.takeUntil z hz⟩).symm
    let p' := p.induce {y : V | G.connectedComponentMk y = C} hsupp
    have hp' : p'.IsCycle := walk_induce_isCycle p hp hsupp
    have h3 := (hcol C).2 ⟨x, rfl⟩ p' hp'
    have hmap : p'.edges.map (col C) = p.edges.map c := by
      have h1 : p.edges = p'.edges.map (Sym2.map Subtype.val) := (walk_induce_edges_map p hsupp).symm
      rw [h1, List.map_map]
      apply List.map_congr_left
      intro e _
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Function.comp_apply, Sym2.map_mk]
        exact (hc_same C a b).symm
    rw [← hmap]
    exact h3

end OMA.R_opg_acyclic_edge_coloring_R1
