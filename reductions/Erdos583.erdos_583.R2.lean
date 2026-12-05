import FormalConjectures.ErdosProblems.«583»

/-!
# Reduction R2 for Erdős Problem 583 (Erdős–Gallai Path Decomposition Conjecture)

Unconditionally eliminates Lovász's 1968 hypothesis (`g = 0, 1, 2`), reduces `Erdos583.erdos_583`
to `PTree` on 2-connected blocks of order `k ≥ 5` with at least `3` even-degree vertices,
maximum degree `Δ ≥ 3`, and (for odd `k`) all degree-2 vertices lying in triangles, and splits the
remaining core cleanly into bounded-degree (`Δ ≤ 5`, `H1`) and high-degree (`Δ ≥ 6`, `H2`).
-/

namespace OMA.R_Erdos583_erdos_583_R2

section Helpers

open SimpleGraph


/- === Brick: c6_api.lean === -/

/-
# Erdős Problem 583 — Core Lean 4 Formalization API (Coworker 6)

Reusable, zero-sorry infrastructure for Gallai's Path Decomposition Conjecture (`Erdos583.erdos_583`)
and Lovász's 1968 Path-and-Cycle Decomposition Theorem:
1. Ceiling bound `⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2` and `Sym2.map` injectivity.
2. Universe/isomorphism transfer (`SimpleGraph (Fin n)` ↔ arbitrary `[Fintype V]`, and `G.induce S`).
3. Path & cycle subgraph operations: concatenation (`isPath_append_of_disjoint`),
   splitting (`path_split_at_vertex`), fresh-vertex extension & cycle closure,
   cycle opening, and edge-switching (`edge_switch_path_swap`, `edge_switch_path_cycle`).
4. Parity & endpoint lemmas for path/cycle decompositions.
-/




/- ## 1. Arithmetic & Sym2 helpers -/

private theorem ceil_div_two_eq (n : ℕ) : ⌈(n : ℚ) / 2⌉₊ = (n + 1) / 2 := by
  rcases n with _ | m
  · norm_num
  · rw [Nat.ceil_eq_iff (by omega : (m + 1 + 1) / 2 ≠ 0)]
    constructor
    · have hlt : 2 * ((m + 1 + 1) / 2 - 1) < m + 1 := by omega
      have hq : (2 : ℚ) * ((((m + 1 + 1) / 2 - 1 : ℕ) : ℚ)) < (m + 1 : ℕ) := by
        exact_mod_cast hlt
      linarith
    · have hle : m + 1 ≤ 2 * ((m + 1 + 1) / 2) := by omega
      have hq : ((m + 1 : ℕ) : ℚ) ≤ (2 : ℚ) * (((m + 1 + 1) / 2 : ℕ) : ℚ) := by
        exact_mod_cast hle
      linarith

private theorem sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

/- ## 2. Cycle subgraphs & Path/Cycle union -/

/-- A subgraph `H` of `G` is a cycle subgraph if it is the subgraph traced out by a cycle in `G`. -/
private def IsCycleSubgraph {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ H = c.toSubgraph

/-- A subgraph `H` of `G` is either a simple path or a simple cycle. -/
private def IsPathOrCycle {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : Prop :=
  Erdos583.IsPathSubgraph H ∨ IsCycleSubgraph H

/- ## 3. Universe, Isomorphism & Induced Subgraph Transfer -/

private lemma IsPathSubgraph.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : Erdos583.IsPathSubgraph H) :
    Erdos583.IsPathSubgraph (H.map f) := by
  rcases hH with ⟨u, v, p, hp, rfl⟩
  exact ⟨f u, f v, p.map f, hp.map hf, (Walk.toSubgraph_map f p).symm⟩

private lemma IsCycleSubgraph.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : IsCycleSubgraph H) :
    IsCycleSubgraph (H.map f) := by
  rcases hH with ⟨u, c, hc, rfl⟩
  exact ⟨f u, c.map f, hc.map hf, (Walk.toSubgraph_map f c).symm⟩

private lemma IsPathOrCycle.map_of_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {H : G.Subgraph}
    (hH : IsPathOrCycle H) :
    IsPathOrCycle (H.map f) :=
  hH.elim (fun h => Or.inl (IsPathSubgraph.map_of_injective f hf h))
          (fun h => Or.inr (IsCycleSubgraph.map_of_injective f hf h))

private lemma biUnion_edgeSet_image_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableEq G'.Subgraph] (f : G →g G') (D : Finset G.Subgraph) :
    (⋃ H ∈ D.image (Subgraph.map f), H.edgeSet) =
      Sym2.map f '' (⋃ H ∈ D, H.edgeSet) := by
  ext e
  simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨H, hHD, rfl⟩, he⟩
    rw [Subgraph.edgeSet_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨H, hHD, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨H, hHD, he₀⟩, rfl⟩
    refine ⟨H.map f, ⟨H, hHD, rfl⟩, ?_⟩
    rw [Subgraph.edgeSet_map]
    exact ⟨e₀, he₀, rfl⟩

private lemma subgraph_map_injective {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) :
    Function.Injective (Subgraph.map f) := by
  intro H₁ H₂ h
  ext x y
  · constructor <;> intro hx
    · have : f x ∈ (H₁.map f).verts := ⟨x, hx, rfl⟩
      rw [h] at this
      rcases this with ⟨x', hx', hxx'⟩
      rwa [← hf hxx']
    · have : f x ∈ (H₂.map f).verts := ⟨x, hx, rfl⟩
      rw [← h] at this
      rcases this with ⟨x', hx', hxx'⟩
      rwa [← hf hxx']
  · constructor <;> intro hxy
    · have : (H₁.map f).Adj (f x) (f y) := ⟨x, y, hxy, rfl, rfl⟩
      rw [h] at this
      rcases this with ⟨x', y', h', hx', hy'⟩
      rwa [← hf hx', ← hf hy']
    · have : (H₂.map f).Adj (f x) (f y) := ⟨x, y, hxy, rfl, rfl⟩
      rw [← h] at this
      rcases this with ⟨x', y', h', hx', hy'⟩
      rwa [← hf hx', ← hf hy']

private lemma edgeSet_iso_image {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') :
    Sym2.map e '' G.edgeSet = G'.edgeSet := by
  ext x
  induction x using Sym2.ind with | _ a b =>
  simp only [Set.mem_image, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨y, hy, hyab⟩
    induction y using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet] at hy
    simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hyab
    rcases hyab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact e.map_rel_iff.mpr hy
    · exact (e.map_rel_iff.mpr hy).symm
  · intro hab
    refine ⟨s(e.symm a, e.symm b), ?_, ?_⟩
    · simpa using (e.symm.map_rel_iff.mpr hab)
    · simp

private lemma isDecomposition_map_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableEq G'.Subgraph] (e : G ≃g G') {D : Finset G.Subgraph}
    (hD : IsDecomposition G D) :
    IsDecomposition G' (D.image (Subgraph.map e.toHom)) := by
  rcases hD with ⟨hdisj, hunion⟩
  constructor
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hH₁ hH₂
    rcases hH₁ with ⟨K₁, hK₁, rfl⟩
    rcases hH₂ with ⟨K₂, hK₂, rfl⟩
    have hKne : K₁ ≠ K₂ := fun h => hne (by subst h; rfl)
    have hd : Disjoint K₁.edgeSet K₂.edgeSet := hdisj hK₁ hK₂ hKne
    change Disjoint (Subgraph.map e.toHom K₁).edgeSet (Subgraph.map e.toHom K₂).edgeSet
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_map]
    exact Set.disjoint_image_of_injective (sym2_map_injective e.injective) hd
  · rw [biUnion_edgeSet_image_map, hunion]
    exact edgeSet_iso_image e

/-- Transfer `erdos_583` from `SimpleGraph (Fin n)` to arbitrary `[Fintype V]` in any universe. -/
private theorem erdos_583_of_fin
    (hFin : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ (n + 1) / 2) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  intro V _ G hG
  let eqv : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap eqv.symm
  let iso : G ≃g G' :=
    { toEquiv := eqv
      map_rel_iff' := by
        intro a b
        simp [G'] }
  have hG' : G'.Connected := hG.map iso.toHom iso.surjective
  obtain ⟨D', hP', hDec', hCard'⟩ := hFin (Fintype.card V) G' hG'
  refine ⟨D'.image (Subgraph.map iso.symm.toHom), ?_, ?_, ?_⟩
  · intro H hH
    rcases Finset.mem_image.mp hH with ⟨H', hH', rfl⟩
    exact IsPathSubgraph.map_of_injective iso.symm.toHom iso.symm.injective (hP' H' hH')
  · exact isDecomposition_map_iso iso.symm hDec'
  · rw [ceil_div_two_eq]
    exact le_trans Finset.card_image_le hCard'

/-- Canonical injective homomorphism from an induced subgraph `G.induce S` into `G`. -/
private def indHom {V : Type*} (G : SimpleGraph V) (S : Set V) : G.induce S →g G where
  toFun := Subtype.val
  map_rel' h := h

private lemma indHom_injective {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Function.Injective (indHom G S) := Subtype.val_injective

private lemma IsPathSubgraph.map_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    {H : (G.induce S).Subgraph} (hH : Erdos583.IsPathSubgraph H) :
    Erdos583.IsPathSubgraph (H.map (indHom G S)) :=
  IsPathSubgraph.map_of_injective (indHom G S) (indHom_injective G S) hH

private lemma IsCycleSubgraph.map_induce {V : Type*} (G : SimpleGraph V) (S : Set V)
    {H : (G.induce S).Subgraph} (hH : IsCycleSubgraph H) :
    IsCycleSubgraph (H.map (indHom G S)) :=
  IsCycleSubgraph.map_of_injective (indHom G S) (indHom_injective G S) hH

/- ## 4. Core Path & Cycle Manipulation Primitives -/

/-- Concatenating two simple paths that share only their joining vertex yields a simple path. -/
private theorem isPath_append_of_disjoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  intro a ha b hb hab
  exact hd ha (hab ▸ hb)

/-- Extending a simple path by a single edge to a fresh vertex yields a simple path. -/
private theorem isPath_concat_of_notMem {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [Walk.concat_eq_append]
  apply isPath_append_of_disjoint hp (Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]))
  intro x hxp hxq
  simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hxq
  subst hxq
  exact hw hxp

/-- Splitting a simple path at any vertex `v ∈ p.support` produces two edge-disjoint simple paths
whose edge sets partition `p.toSubgraph.edgeSet`. -/
private theorem path_split_at_vertex {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u w) (hp : p.IsPath) (hv : v ∈ p.support) :
    (p.takeUntil v hv).IsPath ∧
    (p.dropUntil v hv).IsPath ∧
    Disjoint (p.takeUntil v hv).toSubgraph.edgeSet (p.dropUntil v hv).toSubgraph.edgeSet ∧
    (p.takeUntil v hv).toSubgraph.edgeSet ∪ (p.dropUntil v hv).toSubgraph.edgeSet =
      p.toSubgraph.edgeSet := by
  refine ⟨hp.takeUntil hv, hp.dropUntil hv, ?_, ?_⟩
  · have hnodup : p.edges.Nodup := hp.isTrail.edges_nodup
    rw [← p.take_spec hv, Walk.edges_append, List.nodup_append] at hnodup
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [Walk.mem_edges_toSubgraph] at he1 he2
    exact hnodup.2.2 e he1 e he2 rfl
  · ext e
    simp only [Set.mem_union, Walk.mem_edges_toSubgraph]
    conv_rhs => rw [← p.take_spec hv, Walk.edges_append, List.mem_append]

/-- Extending a simple path `p : G.Walk u v` by an edge `h : G.Adj v z` to a vertex `z ∉ p.support`
produces a simple path whose edge set is `insert s(v, z) p.toSubgraph.edgeSet`. -/
private theorem extend_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (h : G.Adj v z) (hz : z ∉ p.support) :
    (p.concat h).IsPath ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet = insert s(v, z) p.toSubgraph.edgeSet := by
  refine ⟨isPath_concat_of_notMem hp h hz, ?_, ?_⟩
  · intro hmem
    rw [Walk.mem_edges_toSubgraph] at hmem
    exact hz (Walk.snd_mem_support_of_mem_edges p hmem)
  · ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_concat, List.concat_eq_append,
      List.mem_append, List.mem_singleton, Set.mem_insert_iff]
    tauto

/-- Closing a non-trivial simple path `p : G.Walk u v` (`u ≠ v`) through a fresh vertex
`z ∉ p.support` adjacent to both `u` and `v` produces a simple cycle covering
`insert s(z, u) (insert s(v, z) p.toSubgraph.edgeSet)`. -/
private theorem close_path_by_fresh_vertex {V : Type*} {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hp : p.IsPath) (huv : u ≠ v) (hz : z ∉ p.support)
    (hu : G.Adj z u) (hv : G.Adj v z) :
    (Walk.cons hu (p.concat hv)).IsCycle ∧
    s(z, u) ∉ p.toSubgraph.edgeSet ∧
    s(v, z) ∉ p.toSubgraph.edgeSet ∧
    s(z, u) ≠ s(v, z) ∧
    (Walk.cons hu (p.concat hv)).toSubgraph.edgeSet =
      insert s(z, u) (insert s(v, z) p.toSubgraph.edgeSet) := by
  have hne_edge : s(z, u) ≠ s(v, z) := by
    intro h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact hv.ne rfl
    · exact huv rfl
  have hzu_not : s(z, u) ∉ p.toSubgraph.edgeSet := by
    intro hm
    rw [Walk.mem_edges_toSubgraph] at hm
    exact hz (Walk.fst_mem_support_of_mem_edges p hm)
  have hvz_not : s(v, z) ∉ p.toSubgraph.edgeSet := by
    intro hm
    rw [Walk.mem_edges_toSubgraph] at hm
    exact hz (Walk.snd_mem_support_of_mem_edges p hm)
  have hcat_path : (p.concat hv).IsPath := isPath_concat_of_notMem hp hv hz
  have hcyc : (Walk.cons hu (p.concat hv)).IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hcat_path, ?_⟩
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
    rintro (hm | heq)
    · exact hzu_not ((Walk.mem_edges_toSubgraph p).mpr hm)
    · exact hne_edge heq
  refine ⟨hcyc, hzu_not, hvz_not, hne_edge, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_concat,
    List.mem_cons, List.concat_eq_append, List.mem_append, Set.mem_insert_iff]
  tauto

/-- Opening a cycle `c : G.Walk u u` at its first edge yields a non-trivial simple path
plus that first edge, edge-disjointly partitioning `c.toSubgraph.edgeSet`. -/
private theorem cycle_open_at_first_edge {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) :
    ∃ (v : V) (_h : G.Adj u v) (p : G.Walk v u),
      p.IsPath ∧ ¬p.Nil ∧
      s(u, v) ∉ p.toSubgraph.edgeSet ∧
      c.toSubgraph.edgeSet = insert s(u, v) p.toSubgraph.edgeSet := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h p =>
    rename_i v
    have hiff := (Walk.cons_isCycle_iff p h).mp hc
    refine ⟨v, h, p, hiff.1, Walk.not_nil_of_isCycle_cons hc, ?_, ?_⟩
    · rw [Walk.mem_edges_toSubgraph]; exact hiff.2
    · ext e
      simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]

/-- Merging two edge-disjoint simple paths sharing only their joining vertex produces one
simple path with the exact union of their edge sets. -/
private theorem path_merge_at_common_endpoint {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} {q : G.Walk v w}
    (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support.tail) :
    (p.append q).IsPath ∧
    (p.append q).toSubgraph.edgeSet = p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  refine ⟨isPath_append_of_disjoint hp hq hd, ?_⟩
  ext e
  simp only [Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append, Set.mem_union]

/-- Edge-switching (tail-swapping) between two edge-disjoint simple paths `p` and `q`
meeting at a vertex `x` when the crossed halves are internally vertex-disjoint. -/
private theorem edge_switch_path_swap {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u₁ v₁ u₂ v₂ x : V}
    (p : G.Walk u₁ v₁) (q : G.Walk u₂ v₂)
    (hp : p.IsPath) (hq : q.IsPath)
    (hed : Disjoint p.toSubgraph.edgeSet q.toSubgraph.edgeSet)
    (hxp : x ∈ p.support) (hxq : x ∈ q.support)
    (hd₁ : (p.takeUntil x hxp).support.Disjoint (q.dropUntil x hxq).support.tail)
    (hd₂ : (q.takeUntil x hxq).support.Disjoint (p.dropUntil x hxp).support.tail) :
    let p' := (p.takeUntil x hxp).append (q.dropUntil x hxq)
    let q' := (q.takeUntil x hxq).append (p.dropUntil x hxp)
    p'.IsPath ∧ q'.IsPath ∧
    Disjoint p'.toSubgraph.edgeSet q'.toSubgraph.edgeSet ∧
    p'.toSubgraph.edgeSet ∪ q'.toSubgraph.edgeSet =
      p.toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet := by
  have ⟨hp1, hp2, hpdisj, hpunion⟩ := path_split_at_vertex p hp hxp
  have ⟨hq1, hq2, hqdisj, hqunion⟩ := path_split_at_vertex q hq hxq
  have hp' := path_merge_at_common_endpoint hp1 hq2 hd₁
  have hq' := path_merge_at_common_endpoint hq1 hp2 hd₂
  refine ⟨hp'.1, hq'.1, ?_, ?_⟩
  · rw [hp'.2, hq'.2]
    have h1 : Disjoint (p.takeUntil x hxp).toSubgraph.edgeSet (q.takeUntil x hxq).toSubgraph.edgeSet :=
      hed.mono (by rw [← hpunion]; exact Set.subset_union_left)
               (by rw [← hqunion]; exact Set.subset_union_left)
    have h2 : Disjoint (q.dropUntil x hxq).toSubgraph.edgeSet (p.dropUntil x hxp).toSubgraph.edgeSet :=
      hed.symm.mono (by rw [← hqunion]; exact Set.subset_union_right)
                    (by rw [← hpunion]; exact Set.subset_union_right)
    exact Disjoint.union_left
      (Disjoint.union_right h1 hpdisj)
      (Disjoint.union_right hqdisj.symm h2)
  · rw [hp'.2, hq'.2, ← hpunion, ← hqunion]
    ext e; simp only [Set.mem_union]; tauto

/-- Switching an edge from a cycle `c : G.Walk v v` onto an edge-disjoint path `p : G.Walk u v`
when the first neighbor `w` of `v` along `c` is not on `p`: moves `s(v, w)` from `c` onto `p`,
turning `p` and `c` into two edge-disjoint simple paths `(p.concat h)` and `q` covering the
exact same edges. -/
private theorem edge_switch_path_cycle {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.IsPath)
    (h : G.Adj v w) (q : G.Walk w v) (hc : (Walk.cons h q).IsCycle)
    (hed : Disjoint p.toSubgraph.edgeSet (Walk.cons h q).toSubgraph.edgeSet)
    (hw : w ∉ p.support) :
    (p.concat h).IsPath ∧ q.IsPath ∧
    Disjoint (p.concat h).toSubgraph.edgeSet q.toSubgraph.edgeSet ∧
    (p.concat h).toSubgraph.edgeSet ∪ q.toSubgraph.edgeSet =
      p.toSubgraph.edgeSet ∪ (Walk.cons h q).toSubgraph.edgeSet := by
  have hiff := (Walk.cons_isCycle_iff q h).mp hc
  have hq : q.IsPath := hiff.1
  have hvw_not_q : s(v, w) ∉ q.toSubgraph.edgeSet := by
    rw [Walk.mem_edges_toSubgraph]; exact hiff.2
  have hext := extend_path_by_fresh_vertex p hp h hw
  have hc_edges : (Walk.cons h q).toSubgraph.edgeSet = insert s(v, w) q.toSubgraph.edgeSet := by
    ext e
    simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
  refine ⟨hext.1, hq, ?_, ?_⟩
  · rw [hext.2.2, Set.disjoint_insert_left]
    refine ⟨hvw_not_q, ?_⟩
    exact hed.mono_right (by rw [hc_edges]; exact Set.subset_insert _ _)
  · rw [hext.2.2, hc_edges]
    ext e; simp only [Set.mem_union, Set.mem_insert_iff]; tauto

/- ## 5. Degree & Parity Lemmas for Path/Cycle Decompositions -/

/-- The finite set of edges of subgraph `H` incident to vertex `v`. -/
private noncomputable def incEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ H.edgeSet ∧ v ∈ e)

/-- The finite set of edges of `G` incident to vertex `v`. -/
private noncomputable def graphIncEdges {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) : Finset (Sym2 V) := by
  classical
  exact Finset.univ.filter (fun e => e ∈ G.edgeSet ∧ v ∈ e)

private lemma card_incEdges_eq_ncard_neighborSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) (v : V) :
    (incEdges H v).card = (H.neighborSet v).ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have hEq : (incEdges H v : Set (Sym2 V)) = (fun w => s(v, w)) '' H.neighborSet v := by
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [incEdges, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      Subgraph.mem_edgeSet, Sym2.mem_iff, Set.mem_image, Subgraph.mem_neighborSet]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hvw, hsw⟩
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsw
      rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hvw, Or.inl rfl⟩
      · exact ⟨hvw.symm, Or.inr rfl⟩
  rw [hEq, Set.ncard_image_of_injective]
  intro w₁ w₂ h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
  rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

private lemma card_graphIncEdges_eq_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (graphIncEdges G v).card = G.degree v := by
  classical
  rw [← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_).symm
  · intro w hw
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet]
    exact ⟨(mem_neighborFinset G v w).mp hw, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ h
    simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [graphIncEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_edgeSet, Sym2.mem_iff] at he
    rcases he with ⟨hab, hve⟩
    rcases hve with rfl | rfl
    · exact ⟨b, (mem_neighborFinset G v b).mpr hab, rfl⟩
    · exact ⟨a, (mem_neighborFinset G v a).mpr hab.symm, Sym2.eq_swap⟩

/-- In any decomposition `D` of `G`, the degree of `v` in `G` equals the sum of its incident
edge counts across all `H ∈ D`. -/
private lemma degree_eq_sum_incEdges_of_decomposition {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hD : IsDecomposition G D) (v : V) :
    G.degree v = ∑ H ∈ D, (incEdges H v).card := by
  classical
  rw [← card_graphIncEdges_eq_degree G v]
  have hbi : graphIncEdges G v = D.biUnion (fun H => incEdges H v) := by
    ext e
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    have hmem : e ∈ G.edgeSet ↔ ∃ H ∈ D, e ∈ H.edgeSet := by
      rw [← hD.2]
      simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨heG, hve⟩
      rcases hmem.mp heG with ⟨H, hHD, heH⟩
      exact ⟨H, hHD, heH, hve⟩
    · rintro ⟨H, hHD, heH, hve⟩
      exact ⟨hmem.mpr ⟨H, hHD, heH⟩, hve⟩
  rw [hbi, Finset.card_biUnion]
  intro H₁ hH₁ H₂ hH₂ hne
  change Disjoint (incEdges H₁ v) (incEdges H₂ v)
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  simp only [incEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
  exact Set.disjoint_left.mp (hD.1 hH₁ hH₂ hne) he₁.1 he₂.1

/-- Every vertex has even degree (0 or 2) in a simple cycle subgraph. -/
private lemma even_incEdges_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (v : V) :
    Even (incEdges c.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ c.support
  · let c' := c.rotate v hv
    have hc' : c'.IsCycle := hc.rotate hv
    have hsub : c'.toSubgraph = c.toSubgraph := Walk.toSubgraph_rotate c hv
    rw [← hsub, hc'.neighborSet_toSubgraph_endpoint]
    have hne : c'.snd ≠ c'.penultimate := hc'.snd_ne_penultimate
    rw [Set.ncard_pair hne]
    exact ⟨1, rfl⟩
  · have hemp : c.toSubgraph.neighborSet v = ∅ := by
      ext w
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

/-- In a simple path `p : G.Walk u w`, any vertex `v ≠ u` and `v ≠ w` has even degree (0 or 2)
in `p.toSubgraph`. -/
private lemma even_incEdges_of_isPath_of_ne_endpoints {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u w : V} {p : G.Walk u w} (hp : p.IsPath) {v : V} (hvu : v ≠ u) (hvw : v ≠ w) :
    Even (incEdges p.toSubgraph v).card := by
  classical
  rw [card_incEdges_eq_ncard_neighborSet]
  by_cases hv : v ∈ p.support
  · rw [Walk.mem_support_iff_exists_getVert] at hv
    rcases hv with ⟨i, rfl, hi⟩
    have hi0 : i ≠ 0 := by
      intro h0; subst h0; simp at hvu
    have hil : i ≠ p.length := by
      intro hl; subst hl; simp at hvw
    have hi_lt : i < p.length := lt_of_le_of_ne hi hil
    rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hi_lt]
    exact ⟨1, rfl⟩
  · have hemp : p.toSubgraph.neighborSet v = ∅ := by
      ext x
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      exact hv (Walk.mem_support_of_adj_toSubgraph hadj)
    rw [hemp, Set.ncard_empty]
    exact ⟨0, rfl⟩

/-- In a path-and-cycle decomposition `D` of `G`, every odd-degree vertex `v` of `G` must be
an endpoint of some non-trivial path `p` with `p.toSubgraph ∈ D`. -/
private theorem exists_path_endpoint_of_odd_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H) (hD : IsDecomposition G D)
    {v : V} (hodd : Odd (G.degree v)) :
    ∃ H ∈ D, ∃ (w : V) (p : G.Walk v w), p.IsPath ∧ v ≠ w ∧ H = p.toSubgraph := by
  by_contra hnone
  push Not at hnone
  have heven_all : ∀ H ∈ D, Even (incEdges H v).card := by
    intro H hHD
    rcases hPC H hHD with ⟨a, b, p, hp, rfl⟩ | ⟨u, c, hc, rfl⟩
    · by_cases hab : a = b
      · subst hab
        have hnil : p = Walk.nil := by
          cases p with
          | nil => rfl
          | cons h p' =>
            exfalso
            exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
        subst hnil
        rw [card_incEdges_eq_ncard_neighborSet]
        have hemp : (Walk.nil : G.Walk a a).toSubgraph.neighborSet v = ∅ := by
          ext x; simp
        rw [hemp, Set.ncard_empty]; exact ⟨0, rfl⟩
      · have hva : v ≠ a := by
          intro h; subst h
          exact hnone p.toSubgraph hHD b p hp hab rfl
        have hvb : v ≠ b := by
          intro h; subst h
          exact hnone p.toSubgraph hHD a p.reverse hp.reverse (Ne.symm hab)
            (Walk.toSubgraph_reverse p).symm
        exact even_incEdges_of_isPath_of_ne_endpoints hp hva hvb
    · exact even_incEdges_of_isCycle hc v
  have hdeg_even : Even (G.degree v) := by
    rw [degree_eq_sum_incEdges_of_decomposition hD v]
    exact Finset.sum_induction (fun H => (incEdges H v).card) Even
      (fun _ _ ha hb => ha.add hb) ⟨0, rfl⟩ heven_all
  exact Nat.not_even_iff_odd.mpr hodd hdeg_even

/- === Brick: c6_lovasz.lean === -/

/-
# Erdős Problem 583 — Lovász's 1968 Path-and-Cycle Decomposition Theorem (Coworker 6)

Contains:
1. Canonical `pathEndpoints H := {v | (incEdges H v).card = 1}` characterization for paths & cycles.
2. Unconditional reduction from Lovász's `⌊n/2⌋` path-and-cycle theorem to:
   - All-odd-degree graphs (`n/2` simple paths, 0 cycles — closes `R1.H1`!), and
   - Graphs with at most 1 even-degree vertex (`⌊n/2⌋` simple paths, 0 cycles!).
3. Zero-cost vertex absorption lemma (`absorb_vertex_of_all_even_neighbors`):
   any vertex `v` whose neighbors all have even degree in `G` is absorbed into any
   path-and-cycle decomposition of `G - v` with ZERO additional paths/cycles!
   (In particular, immediately reduces every Eulerian graph on `n` vertices to `n - 1`!)
4. Full proof of Lovász's 1968 Theorem (`lovasz_1968`).
-/




/- ## 1. Canonical Endpoint Set of a Subgraph -/

/-- The set of degree-1 vertices of a subgraph `H` (its canonical endpoints if `H` is a path). -/
private noncomputable def degOneVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (H : G.Subgraph) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (incEdges H v).card = 1)

private lemma card_incEdges_startpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph u).card = 1 := by
  rw [card_incEdges_eq_ncard_neighborSet]
  have hnil : ¬p.Nil := fun h => huv (Walk.Nil.eq h)
  rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]

private lemma card_incEdges_endpoint_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    (incEdges p.toSubgraph v).card = 1 := by
  rw [← Walk.toSubgraph_reverse p]
  exact card_incEdges_startpoint_of_isPath hp.reverse (Ne.symm huv)

private lemma degOneVerts_of_isPath_ne {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (huv : u ≠ v) :
    degOneVerts p.toSubgraph = {u, v} := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    have heven := even_incEdges_of_isPath_of_ne_endpoints hp hne.1 hne.2
    rw [hx] at heven
    exact (by decide : ¬Even (1 : ℕ)) heven
  · rintro (rfl | rfl)
    · exact card_incEdges_startpoint_of_isPath hp huv
    · exact card_incEdges_endpoint_of_isPath hp huv

private lemma degOneVerts_of_isPath_nil {V : Type*} [Fintype V] {G : SimpleGraph V} {u : V} :
    degOneVerts (Walk.nil : G.Walk u u).toSubgraph = ∅ := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rw [card_incEdges_eq_ncard_neighborSet]
  have hemp : (Walk.nil : G.Walk u u).toSubgraph.neighborSet x = ∅ := by ext y; simp
  rw [hemp, Set.ncard_empty]
  omega

private lemma degOneVerts_of_isCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    degOneVerts c.toSubgraph = ∅ := by
  ext x
  simp only [degOneVerts, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro hx
  have heven := even_incEdges_of_isCycle hc x
  rw [hx] at heven
  exact (by decide : ¬Even (1 : ℕ)) heven

private lemma card_degOneVerts_le_two_of_isPath {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hH : Erdos583.IsPathSubgraph H) :
    (degOneVerts H).card ≤ 2 := by
  classical
  rcases hH with ⟨u, v, p, hp, rfl⟩
  by_cases huv : u = v
  · subst huv
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
    subst hnil
    rw [degOneVerts_of_isPath_nil]
    simp
  · rw [degOneVerts_of_isPath_ne hp huv]
    exact Finset.card_le_two

private lemma not_isPathSubgraph_of_isCycleSubgraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {H : G.Subgraph} (hc : IsCycleSubgraph H) : ¬ Erdos583.IsPathSubgraph H := by
  classical
  rcases hc with ⟨u, c, hc, rfl⟩
  rintro ⟨a, b, p, hp, hEq⟩
  by_cases hab : a = b
  · subst hab
    have hnil : p = Walk.nil := by
      cases p with
      | nil => rfl
      | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
    subst hnil
    obtain ⟨v, _, _, _, _, _, hedge⟩ := cycle_open_at_first_edge c hc
    have hmem : s(u, v) ∈ c.toSubgraph.edgeSet := by rw [hedge]; exact Set.mem_insert _ _
    rw [hEq] at hmem
    simp at hmem
  · have h1 : degOneVerts c.toSubgraph = ∅ := degOneVerts_of_isCycle hc
    have h2 : degOneVerts p.toSubgraph = {a, b} := degOneVerts_of_isPath_ne hp hab
    rw [hEq, h2] at h1
    exact Finset.insert_ne_empty a {b} h1

private lemma mem_degOneVerts_of_odd_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H) (hD : IsDecomposition G D)
    {v : V} (hodd : Odd (G.degree v)) :
    ∃ H ∈ D, v ∈ degOneVerts H := by
  classical
  obtain ⟨H, hHD, w, p, hp, hvw, rfl⟩ := exists_path_endpoint_of_odd_degree hPC hD hodd
  refine ⟨p.toSubgraph, hHD, ?_⟩
  rw [degOneVerts_of_isPath_ne hp hvw]
  simp

/- ## 2. Lovász Corollary: At Most One Even-Degree Vertex ⇒ Pure Path Decomposition! -/

/-- The finite set of odd-degree vertices of `G`. -/
private def oddVerts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v => Odd (G.degree v))

/-- Handshaking parity: the number of odd-degree vertices is always even. -/
private lemma even_card_oddVerts {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Even (oddVerts G).card := by
  have hsum : Even (∑ v : V, G.degree v) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact ⟨G.edgeFinset.card, by ring⟩
  have hmod : (∑ v : V, G.degree v) % 2 = (oddVerts G).card % 2 := by
    have h1 : ∀ v : V, G.degree v % 2 = if Odd (G.degree v) then 1 else 0 := by
      intro v
      by_cases h : Odd (G.degree v)
      · simp [h, Nat.odd_iff.mp h]
      · simp [h, Nat.not_odd_iff_even.mp h |> Nat.even_iff.mp]
    have hsum_mod : (∑ v : V, G.degree v) % 2 = (∑ v : V, G.degree v % 2) % 2 := by
      rw [Finset.sum_nat_mod]
    rw [hsum_mod]
    simp_rw [h1]
    rw [Finset.sum_boole]
    simp [oddVerts]
  rw [Nat.even_iff] at hsum ⊢
  omega

/-- If `D` is a path-and-cycle decomposition of `G` with `D.card ≤ n / 2` and `G` has at most
one even-degree vertex (in particular, if every vertex has odd degree!), then EVERY member of `D`
is a simple path (0 cycles!). -/
private theorem all_paths_of_lovasz_decomp {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd_many : Fintype.card V - 1 ≤ (oddVerts G).card)
    {D : Finset G.Subgraph}
    (hPC : ∀ H ∈ D, IsPathOrCycle H)
    (hD : IsDecomposition G D)
    (hCard : D.card ≤ Fintype.card V / 2) :
    ∀ H ∈ D, Erdos583.IsPathSubgraph H := by
  classical
  let D_path := D.filter (fun H => Erdos583.IsPathSubgraph H)
  have hsub : oddVerts G ⊆ D_path.biUnion degOneVerts := by
    intro v hv
    simp only [oddVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨H, hHD, hvH⟩ := mem_degOneVerts_of_odd_degree hPC hD hv
    refine Finset.mem_biUnion.mpr ⟨H, ?_, hvH⟩
    simp only [D_path, Finset.mem_filter]
    refine ⟨hHD, ?_⟩
    rcases hPC H hHD with hp | hc
    · exact hp
    · exfalso
      rcases hc with ⟨u, c, hc, rfl⟩
      rw [degOneVerts_of_isCycle hc] at hvH
      exact Finset.notMem_empty v hvH
  have hcard_le : (oddVerts G).card ≤ 2 * D_path.card := by
    calc (oddVerts G).card
        ≤ (D_path.biUnion degOneVerts).card := Finset.card_le_card hsub
      _ ≤ ∑ H ∈ D_path, (degOneVerts H).card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ D_path, 2 := by
          refine Finset.sum_le_sum fun H hH => ?_
          exact card_degOneVerts_le_two_of_isPath (Finset.mem_filter.mp hH).2
      _ = 2 * D_path.card := by simp [mul_comm]
  have heven_u : Even (oddVerts G).card := even_card_oddVerts G
  have hu_ge : 2 * (Fintype.card V / 2) ≤ (oddVerts G).card := by
    rcases heven_u with ⟨k, hk⟩
    omega
  have hDpath_ge : D.card ≤ D_path.card := by omega
  have hEq : D_path = D := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ D) hDpath_ge
  intro H hHD
  rw [← hEq] at hHD
  exact (Finset.mem_filter.mp hHD).2

/- ## 3. Zero-Cost Vertex Absorption (All-Even-Neighbors Lemma) -/

/-- Auxiliary graph `G - v` induced on `{x : V // x ≠ v}`. -/
private abbrev delVert {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph {x : V // x ≠ v} :=
  G.induce {x : V | x ≠ v}

private lemma degree_delVert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : {u : V // u ≠ v}) :
    (delVert G v).degree x + (if G.Adj x.val v then 1 else 0) = G.degree x.val := by
  classical
  have hbij : ((delVert G v).neighborFinset x).card =
      ((G.neighborFinset x.val).erase v).card := by
    refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
    · intro y hy
      rw [mem_neighborFinset] at hy
      exact Finset.mem_erase.mpr ⟨y.property, (mem_neighborFinset G x.val y.val).mpr hy⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hwv, hxw⟩
      exact ⟨⟨w, hwv⟩, (mem_neighborFinset (delVert G v) x ⟨w, hwv⟩).mpr
        ((mem_neighborFinset G x.val w).mp hxw), rfl⟩
  rw [← (delVert G v).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, hbij]
  by_cases hadj : G.Adj x.val v
  · simp only [hadj, ↓reduceIte]
    exact Finset.card_erase_add_one ((mem_neighborFinset G x.val v).mpr hadj)
  · simp only [hadj, ↓reduceIte, add_zero]
    rw [Finset.erase_eq_of_notMem]
    simpa [mem_neighborFinset] using hadj

/- === Brick: c5_block_reduction.lean === -/

/-
# Erdős Problem 583 — Complete Cut-Vertex & Block-Cut Tree Reduction (Coworker 5)

Proves:
- **Theorem A (`pDagger_cutVertex`):** Exact closure of the strengthened endpoint-deficit invariant
  `PDagger G y` (`2 * p ≤ n + 1 ∧ 2 * p + 1 ≤ n + e_y`) under single cut-vertex gluing,
  resolving the `#501745` endpoint-starvation obstruction with zero parity splits and zero slack loss.
- **Theorem B (`pDagger_of_pTree_twoConnected` / `erdos_583_of_pTree_twoConnected`):**
  Complete reduction of `Erdos583.erdos_583` (Gallai's Path Decomposition Conjecture) over
  arbitrary block-cut trees to the demand-matching block invariant `PTree B` on 2-connected graphs
  `B` (`|V(B)| ≥ 3`).
- **`pTree_of_card_two`:** Unconditional proof of `PTree` for `K₂`, so Theorem B immediately
  implies Gallai's Conjecture for all trees (and any graph whose 2-connected blocks satisfy `PTree`).
-/




/- ## 1. Non-trivial Simple Path Pieces & Endpoint Bookkeeping -/

/-- A non-trivial simple path in `G` with explicit distinct endpoints `fst ≠ snd`. -/
private structure PathPiece {V : Type*} (G : SimpleGraph V) where
  fst : V
  snd : V
  walk : G.Walk fst snd
  isPath : walk.IsPath
  ne_ends : fst ≠ snd

/-- Reverse the orientation of a `PathPiece`. -/
private def PathPiece.reverse {V : Type*} {G : SimpleGraph V} (P : PathPiece G) : PathPiece G where
  fst := P.snd
  snd := P.fst
  walk := P.walk.reverse
  isPath := P.isPath.reverse
  ne_ends := P.ne_ends.symm

@[simp]
private lemma PathPiece.reverse_edgeSet {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
  simp [PathPiece.reverse, Walk.toSubgraph_reverse]

@[simp]
private lemma PathPiece.reverse_support {V : Type*} {G : SimpleGraph V} (P : PathPiece G) :
    P.reverse.walk.support = P.walk.support.reverse := by
  simp [PathPiece.reverse, Walk.support_reverse]

/-- Map a `PathPiece` along an injective graph homomorphism. -/
private def PathPiece.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) : PathPiece G' where
  fst := f P.fst
  snd := f P.snd
  walk := P.walk.map f
  isPath := P.isPath.map hf
  ne_ends := hf.ne P.ne_ends

private lemma PathPiece.map_edgeSet {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.toSubgraph.edgeSet = Sym2.map f '' P.walk.toSubgraph.edgeSet := by
  change (P.walk.map f).toSubgraph.edgeSet = _
  rw [Walk.toSubgraph_map, Subgraph.edgeSet_map]

private lemma PathPiece.map_support {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (P : PathPiece G) :
    (P.map f hf).walk.support = P.walk.support.map f := by
  simp [PathPiece.map, Walk.support_map]

/-- Number of paths in `L` having `v` as one of their two endpoints. -/
private def endCount {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) : ℕ :=
  L.countP (fun P => decide (v = P.fst ∨ v = P.snd))

@[simp]
private lemma endCount_nil {V : Type*} [DecidableEq V] {G : SimpleGraph V} (v : V) :
    endCount ([] : List (PathPiece G)) v = 0 := rfl

private lemma endCount_cons {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (P : PathPiece G) (L : List (PathPiece G)) (v : V) :
    endCount (P :: L) v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L v := by
  by_cases h : v = P.fst ∨ v = P.snd <;> simp [endCount, h, Nat.add_comm]

private lemma endCount_append {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) (v : V) :
    endCount (L₁ ++ L₂) v = endCount L₁ v + endCount L₂ v := by
  simp [endCount, List.countP_append]

private lemma endCount_le_length {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (v : V) :
    endCount L v ≤ L.length := by
  exact List.countP_le_length

/-- Handshaking lemma for path lists: the sum of endpoint counts over all vertices equals `2 * |L|`. -/
private lemma sum_endCount_eq_two_mul_length {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) :
    (∑ v : V, endCount L v) = 2 * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [endCount_cons, Finset.sum_add_distrib, ih, List.length_cons]
    have hP : (∑ v : V, if v = P.fst ∨ v = P.snd then (1 : ℕ) else 0) = 2 := by
      have hset : (Finset.univ.filter (fun v : V => v = P.fst ∨ v = P.snd)) = {P.fst, P.snd} := by
        ext v; simp
      rw [← Finset.card_filter, hset, Finset.card_pair P.ne_ends]
    omega

private lemma endCount_map_apply {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) (v : V) :
    endCount (L.map (PathPiece.map f hf)) (f v) = endCount L v := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih]
    have hiff : (f v = f P.fst ∨ f v = f P.snd) ↔ (v = P.fst ∨ v = P.snd) := by
      simp [hf.eq_iff]
    simp [hiff]

private lemma endCount_map_of_notMem_range {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) {w : W}
    (hw : w ∉ Set.range f) :
    endCount (L.map (PathPiece.map f hf)) w = 0 := by
  induction L with
  | nil => rfl
  | cons P L ih =>
    simp only [List.map_cons, endCount_cons, PathPiece.map, ih, add_zero]
    have h1 : w ≠ f P.fst := fun h => hw ⟨P.fst, h.symm⟩
    have h2 : w ≠ f P.snd := fun h => hw ⟨P.snd, h.symm⟩
    simp [h1, h2]

/-- Edge union of a list of path pieces. -/
private def edgeUnion {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Set (Sym2 V) :=
  ⋃ P ∈ L, P.walk.toSubgraph.edgeSet

@[simp]
private lemma edgeUnion_nil {V : Type*} {G : SimpleGraph V} :
    edgeUnion ([] : List (PathPiece G)) = ∅ := by
  simp [edgeUnion]

private lemma edgeUnion_cons {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (L : List (PathPiece G)) :
    edgeUnion (P :: L) = P.walk.toSubgraph.edgeSet ∪ edgeUnion L := by
  ext e; simp [edgeUnion]

private lemma edgeUnion_append {V : Type*} {G : SimpleGraph V} (L₁ L₂ : List (PathPiece G)) :
    edgeUnion (L₁ ++ L₂) = edgeUnion L₁ ∪ edgeUnion L₂ := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_append, Set.mem_union]
  constructor
  · rintro ⟨P, h1 | h2, he⟩
    · exact Or.inl ⟨P, h1, he⟩
    · exact Or.inr ⟨P, h2, he⟩
  · rintro (⟨P, h1, he⟩ | ⟨P, h2, he⟩)
    · exact ⟨P, Or.inl h1, he⟩
    · exact ⟨P, Or.inr h2, he⟩

/-- Pairwise edge-disjointness of a list of path pieces. -/
private def PairwiseEdgeDisj {V : Type*} {G : SimpleGraph V} (L : List (PathPiece G)) : Prop :=
  L.Pairwise (fun P Q => Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)

/-- A list of non-trivial simple paths that edge-disjointly partitions `E(G)`. -/
private def IsPathListDecomp {V : Type*} (G : SimpleGraph V) (L : List (PathPiece G)) : Prop :=
  PairwiseEdgeDisj L ∧ edgeUnion L = G.edgeSet

/-- Convert a `PathPiece` decomposition list `L` into a `Finset G.Subgraph` decomposition
of cardinality `≤ L.length`. -/
private lemma IsPathListDecomp.toFinset_decomp {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ L.length := by
  classical
  let D : Finset G.Subgraph := (L.map (fun P => P.walk.toSubgraph)).toFinset
  refine ⟨D, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro H hH
    simp only [D, List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨P, _, rfl⟩
    exact ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  · intro H₁ hH₁ H₂ hH₂ hne
    simp only [D, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
    rcases hH₁ with ⟨P₁, hP₁, rfl⟩
    rcases hH₂ with ⟨P₂, hP₂, rfl⟩
    have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
    rcases List.mem_iff_getElem.mp hP₁ with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp hP₂ with ⟨j, hj, rfl⟩
    have hij : i ≠ j := fun h => hPne (by subst h; rfl)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hL.1 i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hL.1 j i hj hi hgt).symm
  · rw [← hL.2]
    ext e
    simp only [D, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
    constructor
    · rintro ⟨H, ⟨P, hPL, rfl⟩, he⟩
      exact ⟨P, hPL, he⟩
    · rintro ⟨P, hPL, he⟩
      exact ⟨P.walk.toSubgraph, ⟨P, hPL, rfl⟩, he⟩
  · calc D.card ≤ (L.map (fun P => P.walk.toSubgraph)).length := List.toFinset_card_le _
      _ = L.length := List.length_map _

private lemma PairwiseEdgeDisj.map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) {L : List (PathPiece G)}
    (hL : PairwiseEdgeDisj L) :
    PairwiseEdgeDisj (L.map (PathPiece.map f hf)) := by
  rw [PairwiseEdgeDisj, List.pairwise_map]
  refine hL.imp ?_
  intro P Q hd
  rw [PathPiece.map_edgeSet, PathPiece.map_edgeSet]
  exact Set.disjoint_image_of_injective (sym2_map_injective hf) hd

private lemma edgeUnion_map {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G →g G') (hf : Function.Injective f) (L : List (PathPiece G)) :
    edgeUnion (L.map (PathPiece.map f hf)) = Sym2.map f '' edgeUnion L := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, List.mem_map, Set.mem_image, exists_prop]
  constructor
  · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩
    rw [PathPiece.map_edgeSet] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    exact ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
  · rintro ⟨e₀, ⟨P, hPL, he₀⟩, rfl⟩
    refine ⟨P.map f hf, ⟨P, hPL, rfl⟩, ?_⟩
    rw [PathPiece.map_edgeSet]
    exact ⟨e₀, he₀, rfl⟩

/- ## 2. Exact Cut-Vertex Path Merging (`exists_merge_at`) -/

/-- Helper: extract a path piece satisfying `p` from a list, preserving `PairwiseEdgeDisj`,
`edgeUnion`, support containment, length, and `endCount`. -/
private lemma extract_piece {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (p : PathPiece G → Bool)
    (hpos : 0 < L.countP p) :
    ∃ (P : PathPiece G) (L' : List (PathPiece G)),
      p P = true ∧
      (∀ Q ∈ L', Q ∈ L) ∧
      P ∈ L ∧
      (PairwiseEdgeDisj L → PairwiseEdgeDisj L' ∧
        Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L')) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      L.length = L'.length + 1 ∧
      ∀ v : V, endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v := by
  induction L with
  | nil => simp at hpos
  | cons A L ih =>
    by_cases hA : p A = true
    · refine ⟨A, L, hA, fun Q hQ => List.mem_cons_of_mem A hQ, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        refine ⟨hpd.2, ?_⟩
        rw [Set.disjoint_left]
        intro e heA heL
        simp only [edgeUnion, Set.mem_iUnion] at heL
        rcases heL with ⟨Q, hQL, heQ⟩
        exact Set.disjoint_left.mp (hpd.1 Q hQL) heA heQ
      · exact edgeUnion_cons A L
      · simp
      · intro v; exact endCount_cons A L v
    · have hAfalse : p A = false := Bool.eq_false_iff.mpr hA
      have hpos' : 0 < L.countP p := by
        rw [List.countP_cons, hAfalse] at hpos
        simpa using hpos
      obtain ⟨P, L', hpP, hsub, hPL, hpd_fn, hunion, hlen, hend⟩ := ih hpos'
      refine ⟨P, A :: L', hpP, ?_, List.mem_cons_of_mem A hPL, ?_, ?_, ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem A (hsub Q hQ')
      · intro hpd
        rw [PairwiseEdgeDisj, List.pairwise_cons] at hpd
        obtain ⟨hpdL', hdisjPL'⟩ := hpd_fn hpd.2
        refine ⟨?_, ?_⟩
        · rw [PairwiseEdgeDisj, List.pairwise_cons]
          exact ⟨fun Q hQ => hpd.1 Q (hsub Q hQ), hpdL'⟩
        · rw [edgeUnion_cons]
          exact Disjoint.union_right (hpd.1 P hPL).symm hdisjPL'
      · rw [edgeUnion_cons, edgeUnion_cons, hunion]
        ext e; simp only [Set.mem_union]; tauto
      · simp [hlen]
      · intro v
        rw [endCount_cons, endCount_cons, hend v]
        omega

private lemma orient_snd {V : Type*} {G : SimpleGraph V} (P : PathPiece G) (x : V)
    (hx : x = P.fst ∨ x = P.snd) :
    ∃ P' : PathPiece G,
      P'.snd = x ∧
      P'.walk.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet ∧
      (∀ v, v ∈ P'.walk.support ↔ v ∈ P.walk.support) ∧
      (∀ v, (v = P'.fst ∨ v = P'.snd) ↔ (v = P.fst ∨ v = P.snd)) := by
  rcases hx with rfl | rfl
  · exact ⟨P.reverse, rfl, P.reverse_edgeSet, fun v => by simp, fun v => by simp [PathPiece.reverse, or_comm]⟩
  · exact ⟨P, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

private lemma orient_fst {V : Type*} {G : SimpleGraph V} (Q : PathPiece G) (x : V)
    (hx : x = Q.fst ∨ x = Q.snd) :
    ∃ Q' : PathPiece G,
      Q'.fst = x ∧
      Q'.walk.toSubgraph.edgeSet = Q.walk.toSubgraph.edgeSet ∧
      (∀ v, v ∈ Q'.walk.support ↔ v ∈ Q.walk.support) ∧
      (∀ v, (v = Q'.fst ∨ v = Q'.snd) ↔ (v = Q.fst ∨ v = Q.snd)) := by
  rcases hx with rfl | rfl
  · exact ⟨Q, rfl, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · exact ⟨Q.reverse, rfl, Q.reverse_edgeSet, fun v => by simp, fun v => by simp [PathPiece.reverse, or_comm]⟩

private lemma walk_start_notMem_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.IsPath) : u ∉ w.support.tail := by
  cases w with
  | nil => simp
  | cons hadj rest =>
    have hnd := hw.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    simpa [Walk.support_cons] using hnd.1

/-- Merge `m` pairs of `x`-endpoint paths between two edge-disjoint path collections `L₁`
(supported in `S₁`) and `L₂` (supported in `S₂`) where `S₁ ∩ S₂ ⊆ {x}`. -/
private theorem exists_merge_at {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (x : V) (S₁ S₂ : Set V) (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x)
    (L₁ L₂ : List (PathPiece G))
    (hpd₁ : PairwiseEdgeDisj L₁) (hpd₂ : PairwiseEdgeDisj L₂)
    (hdisj₁₂ : Disjoint (edgeUnion L₁) (edgeUnion L₂))
    (hsupp₁ : ∀ P ∈ L₁, ∀ v ∈ P.walk.support, v ∈ S₁)
    (hsupp₂ : ∀ Q ∈ L₂, ∀ v ∈ Q.walk.support, v ∈ S₂)
    (m : ℕ) (hm₁ : m ≤ endCount L₁ x) (hm₂ : m ≤ endCount L₂ x) :
    ∃ L : List (PathPiece G),
      PairwiseEdgeDisj L ∧
      edgeUnion L = edgeUnion L₁ ∪ edgeUnion L₂ ∧
      (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ S₁ ∪ S₂) ∧
      L.length + m = L₁.length + L₂.length ∧
      endCount L x + 2 * m = endCount L₁ x + endCount L₂ x ∧
      (∀ v, v ≠ x → endCount L v = endCount L₁ v + endCount L₂ v) := by
  induction m generalizing L₁ L₂ with
  | zero =>
    refine ⟨L₁ ++ L₂, ?_, edgeUnion_append L₁ L₂, ?_, by simp, by simp [endCount_append], ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_append]
      refine ⟨hpd₁, hpd₂, ?_⟩
      intro P hP Q hQ
      refine hdisj₁₂.mono ?_ ?_
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨P, hP, he⟩
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
    · intro P hP v hv
      rcases List.mem_append.mp hP with h1 | h2
      · exact Or.inl (hsupp₁ P h1 v hv)
      · exact Or.inr (hsupp₂ P h2 v hv)
    · intro v _; exact endCount_append L₁ L₂ v
  | succ m ih =>
    have hpos₁ : 0 < L₁.countP (fun P => decide (x = P.fst ∨ x = P.snd)) := by
      change 0 < endCount L₁ x; omega
    have hpos₂ : 0 < L₂.countP (fun P => decide (x = P.fst ∨ x = P.snd)) := by
      change 0 < endCount L₂ x; omega
    obtain ⟨P, L₁', hpP, hsub₁, hPL₁, hpd₁_fn, hunion₁, hlen₁, hend₁⟩ :=
      extract_piece L₁ _ hpos₁
    obtain ⟨Q, L₂', hpQ, hsub₂, hQL₂, hpd₂_fn, hunion₂, hlen₂, hend₂⟩ :=
      extract_piece L₂ _ hpos₂
    obtain ⟨hpd₁', hdisjPL₁'⟩ := hpd₁_fn hpd₁
    obtain ⟨hpd₂', hdisjQL₂'⟩ := hpd₂_fn hpd₂
    have hPx : x = P.fst ∨ x = P.snd := by simpa using hpP
    have hQx : x = Q.fst ∨ x = Q.snd := by simpa using hpQ
    obtain ⟨P', hP'_snd, hP'_edge, hP'_supp_iff, hP'_ends⟩ := orient_snd P x hPx
    obtain ⟨Q', hQ'_fst, hQ'_edge, hQ'_supp_iff, hQ'_ends⟩ := orient_fst Q x hQx
    have hP'_supp : ∀ v ∈ P'.walk.support, v ∈ S₁ :=
      fun v hv => hsupp₁ P hPL₁ v ((hP'_supp_iff v).mp hv)
    have hQ'_supp : ∀ v ∈ Q'.walk.support, v ∈ S₂ :=
      fun v hv => hsupp₂ Q hQL₂ v ((hQ'_supp_iff v).mp hv)
    -- Build merged path PQ from P'.fst to Q'.snd via x
    let wP : G.Walk P'.fst x := P'.walk.copy rfl hP'_snd
    let wQ : G.Walk x Q'.snd := Q'.walk.copy hQ'_fst rfl
    have hwP_path : wP.IsPath := by simpa [wP] using P'.isPath
    have hwQ_path : wQ.IsPath := by simpa [wQ] using Q'.isPath
    have hwP_supp : wP.support = P'.walk.support := Walk.support_copy _ _ _
    have hwQ_supp : wQ.support = Q'.walk.support := Walk.support_copy _ _ _
    have hdisj_supp : wP.support.Disjoint wQ.support.tail := by
      intro v hvP hvQ
      rw [hwP_supp] at hvP
      have hvQ_mem : v ∈ wQ.support := List.mem_of_mem_tail hvQ
      rw [hwQ_supp] at hvQ_mem
      have hvx : v = x := hinter v (hP'_supp v hvP) (hQ'_supp v hvQ_mem)
      rw [hvx] at hvQ
      exact walk_start_notMem_support_tail wQ hwQ_path hvQ
    have hPQ_ne : P'.fst ≠ Q'.snd := by
      intro heq
      have h1 : P'.fst ∈ S₁ := hP'_supp P'.fst (Walk.start_mem_support P'.walk)
      have h2 : Q'.snd ∈ S₂ := hQ'_supp Q'.snd (Walk.end_mem_support Q'.walk)
      have hfx : P'.fst = x := hinter P'.fst h1 (heq ▸ h2)
      exact P'.ne_ends (hfx.trans hP'_snd.symm)
    let PQ : PathPiece G :=
      { fst := P'.fst
        snd := Q'.snd
        walk := wP.append wQ
        isPath := isPath_append_of_disjoint hwP_path hwQ_path hdisj_supp
        ne_ends := hPQ_ne }
    have hPQ_edge : PQ.walk.toSubgraph.edgeSet =
        P.walk.toSubgraph.edgeSet ∪ Q.walk.toSubgraph.edgeSet := by
      have hm := (path_merge_at_common_endpoint hwP_path hwQ_path hdisj_supp).2
      change (wP.append wQ).toSubgraph.edgeSet = _
      rw [hm]
      have heP : wP.toSubgraph.edgeSet = P'.walk.toSubgraph.edgeSet := by
        ext e; simp [wP]
      have heQ : wQ.toSubgraph.edgeSet = Q'.walk.toSubgraph.edgeSet := by
        ext e; simp [wQ]
      rw [heP, heQ, hP'_edge, hQ'_edge]
    have hPQ_supp : ∀ v ∈ PQ.walk.support, v ∈ S₁ ∪ S₂ := by
      intro v hv
      change v ∈ (wP.append wQ).support at hv
      rw [Walk.support_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · rw [hwP_supp] at h1; exact Or.inl (hP'_supp v h1)
      · have h2' : v ∈ wQ.support := List.mem_of_mem_tail h2
        rw [hwQ_supp] at h2'; exact Or.inr (hQ'_supp v h2')
    have hdisj₁₂' : Disjoint (edgeUnion L₁') (edgeUnion L₂') := by
      refine hdisj₁₂.mono ?_ ?_
      · rw [hunion₁]; exact Set.subset_union_right
      · rw [hunion₂]; exact Set.subset_union_right
    have hm₁' : m ≤ endCount L₁' x := by
      have := hend₁ x; simp [hPx] at this; omega
    have hm₂' : m ≤ endCount L₂' x := by
      have := hend₂ x; simp [hQx] at this; omega
    obtain ⟨Lrest, hpd_r, hunion_r, hsupp_r, hlen_r, hendx_r, hendv_r⟩ :=
      ih L₁' L₂' hpd₁' hpd₂' hdisj₁₂'
        (fun A hA => hsupp₁ A (hsub₁ A hA))
        (fun B hB => hsupp₂ B (hsub₂ B hB))
        hm₁' hm₂'
    refine ⟨PQ :: Lrest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_cons]
      refine ⟨?_, hpd_r⟩
      intro R hR
      rw [hPQ_edge]
      have hRsub : R.walk.toSubgraph.edgeSet ⊆ edgeUnion L₁' ∪ edgeUnion L₂' := by
        rw [← hunion_r]; intro e he; exact Set.mem_iUnion₂.mpr ⟨R, hR, he⟩
      have hPdisj : Disjoint P.walk.toSubgraph.edgeSet (edgeUnion L₁' ∪ edgeUnion L₂') :=
        Disjoint.union_right hdisjPL₁' (hdisj₁₂.mono
          (by rw [hunion₁]; exact Set.subset_union_left)
          (by rw [hunion₂]; exact Set.subset_union_right))
      have hQdisj : Disjoint Q.walk.toSubgraph.edgeSet (edgeUnion L₁' ∪ edgeUnion L₂') :=
        Disjoint.union_right (hdisj₁₂.symm.mono
          (by rw [hunion₂]; exact Set.subset_union_left)
          (by rw [hunion₁]; exact Set.subset_union_right)) hdisjQL₂'
      exact (Disjoint.union_left hPdisj hQdisj).mono_right hRsub
    · rw [edgeUnion_cons, hPQ_edge, hunion_r, hunion₁, hunion₂]
      ext e; simp only [Set.mem_union]; tauto
    · intro R hR v hv
      rcases List.mem_cons.mp hR with rfl | hR'
      · exact hPQ_supp v hv
      · exact hsupp_r R hR' v hv
    · simp only [List.length_cons]
      omega
    · rw [endCount_cons]
      have hPQ_notx : ¬ (x = PQ.fst ∨ x = PQ.snd) := by
        rintro (h1 | h2)
        · exact P'.ne_ends (h1.symm.trans hP'_snd.symm)
        · exact Q'.ne_ends (hQ'_fst.trans h2)
      simp only [hPQ_notx, ↓reduceIte, zero_add]
      have h1 := hend₁ x; simp [hPx] at h1
      have h2 := hend₂ x; simp [hQx] at h2
      omega
    · intro v hvx
      rw [endCount_cons, hendv_r v hvx, hend₁ v, hend₂ v]
      have h1 : (v = P.fst ∨ v = P.snd) ↔ v = P'.fst := by
        rw [← hP'_ends v, hP'_snd]
        exact ⟨fun h => h.resolve_right hvx, Or.inl⟩
      have h2 : (v = Q.fst ∨ v = Q.snd) ↔ v = Q'.snd := by
        rw [← hQ'_ends v, hQ'_fst]
        exact ⟨fun h => h.resolve_left hvx, Or.inr⟩
      have hne_PQ : P'.fst ≠ Q'.snd := hPQ_ne
      change (if v = P'.fst ∨ v = Q'.snd then 1 else 0) + _ = _
      simp only [h1, h2]
      by_cases hv1 : v = P'.fst <;> by_cases hv2 : v = Q'.snd
      · exact absurd (hv1.symm.trans hv2) hne_PQ
      · simp [hv1, hne_PQ]; omega
      · simp [hv2, hne_PQ.symm]; omega
      · simp [hv1, hv2]

/- ## 3. Core Invariants: `PDagger`, `PTree`, `IsTwoConnected` & Theorem A -/

/-- The cut-vertex-closed strengthened invariant `P†(G, y)`:
`G` admits a path decomposition `L` with `2 * |L| ≤ n + 1` and `2 * |L| + 1 ≤ n + e_y`. -/
private def PDagger {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (y : V) : Prop :=
  ∃ L : List (PathPiece G),
    IsPathListDecomp G L ∧
    2 * L.length ≤ Fintype.card V + 1 ∧
    2 * L.length + 1 ≤ Fintype.card V + endCount L y

/-- The block-cut-tree demand-matching invariant `P_tree(B)`:
for every root `y ∈ V(B)` and demand vector `t : V(B) → {0, 1, 2}`, there is a path
decomposition `L` of `B` with `∑_{v ≠ y} |e_v - t_v| + 1 ≤ |V(B)|` and
`e_y + ∑_{v ≠ y} |e_v - t_v| ≤ |V(B)| + 1`. -/
private def PTree {W : Type*} [Fintype W] [DecidableEq W] (B : SimpleGraph W) : Prop :=
  ∀ (y : W) (t : W → ℕ), (∀ v, v ≠ y → t v ≤ 2) →
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card W ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card W + 1

/-- Standard 2-connectivity: `|V| ≥ 3`, connected, and deleting any vertex preserves connectivity. -/
private def IsTwoConnected {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  3 ≤ Fintype.card V ∧ G.Connected ∧
  ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected

/-- `PDagger G y` immediately implies Gallai's bound `erdos_583` for `G`. -/
private theorem erdos_583_of_pDagger {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {y : V} (h : PDagger G y) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  rcases h with ⟨L, hdec, hlen, _⟩
  obtain ⟨D, hP, hD, hcard⟩ := hdec.toFinset_decomp
  refine ⟨D, hP, hD, ?_⟩
  rw [ceil_div_two_eq]
  omega

/-- `PTree B` implies `PDagger B y` (simply set `t ≡ 0`). -/
private theorem pDagger_of_pTree {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} (h : PTree B) (y : W) :
    PDagger B y := by
  obtain ⟨L, hdec, hsum, htot⟩ := h y (fun _ => 0) (fun _ _ => Nat.zero_le 2)
  have hdist : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) 0) =
      ∑ v ∈ Finset.univ.erase y, endCount L v := by
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [Nat.dist]
  have hhand : endCount L y + ∑ v ∈ Finset.univ.erase y, endCount L v = 2 * L.length := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    exact sum_endCount_eq_two_mul_length L
  rw [hdist] at hsum htot
  refine ⟨L, hdec, ?_, ?_⟩ <;> omega

@[simp]
private lemma indHom_apply {V : Type*} (G : SimpleGraph V) (S : Set V) (u : S) :
    indHom G S u = u.1 := rfl

private lemma image_indHom_edgeSet_iff {V : Type*} (G : SimpleGraph V) (S : Set V) (a b : V) :
    s(a, b) ∈ Sym2.map (indHom G S) '' (G.induce S).edgeSet ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  constructor
  · rintro ⟨e, he, heq⟩
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.induce_adj] at he
    simp only [Sym2.map_mk, indHom_apply, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨he, u.2, v.2⟩
    · exact ⟨he.symm, v.2, u.2⟩
  · rintro ⟨hab, ha, hb⟩
    exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩

/-- **Theorem A (Single Cut-Vertex Closure of `PDagger`):**
If `G` splits at cut-vertex `y` into two induced subgraphs on `S₁, S₂` with `S₁ ∩ S₂ = {y}`,
`S₁ ∪ S₂ = univ`, and `E(G) = E(G[S₁]) ∪ E(G[S₂])`, then
`PDagger (G.induce S₁) ⟨y, _⟩ ∧ PDagger (G.induce S₂) ⟨y, _⟩ → PDagger G y`. -/
private theorem pDagger_cutVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (y : V) (S₁ S₂ : Set V) [Fintype S₁] [Fintype S₂]
    (hy₁ : y ∈ S₁) (hy₂ : y ∈ S₂)
    (hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = y)
    (hcover : ∀ v, v ∈ S₁ ∨ v ∈ S₂)
    (hedges : ∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂))
    (h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩)
    (h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩) :
    PDagger G y := by
  rcases h₁ with ⟨L₁, hdec₁, hlen₁, hdef₁⟩
  rcases h₂ with ⟨L₂, hdec₂, hlen₂, hdef₂⟩
  -- Lift L₁ and L₂ into G via indHom
  let M₁ := L₁.map (PathPiece.map (indHom G S₁) (indHom_injective G S₁))
  let M₂ := L₂.map (PathPiece.map (indHom G S₂) (indHom_injective G S₂))
  have hpd₁ : PairwiseEdgeDisj M₁ := hdec₁.1.map _ _
  have hpd₂ : PairwiseEdgeDisj M₂ := hdec₂.1.map _ _
  have hsupp₁ : ∀ P ∈ M₁, ∀ v ∈ P.walk.support, v ∈ S₁ := by
    intro P hP v hv
    rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hsupp₂ : ∀ Q ∈ M₂, ∀ v ∈ Q.walk.support, v ∈ S₂ := by
    intro Q hQ v hv
    rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
    rw [PathPiece.map_support, List.mem_map] at hv
    rcases hv with ⟨u, _, rfl⟩
    exact u.2
  have hdisj₁₂ : Disjoint (edgeUnion M₁) (edgeUnion M₂) := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2, Set.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with | _ a b =>
    rw [image_indHom_edgeSet_iff] at he₁ he₂
    exact he₁.1.ne ((hinter a he₁.2.1 he₂.2.1).trans (hinter b he₁.2.2 he₂.2.2).symm)
  have hunion : edgeUnion M₁ ∪ edgeUnion M₂ = G.edgeSet := by
    rw [edgeUnion_map, edgeUnion_map, hdec₁.2, hdec₂.2]
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_union, image_indHom_edgeSet_iff, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1),
      fun hab => (hedges a b hab).elim (fun h1 => Or.inl ⟨hab, h1⟩) (fun h2 => Or.inr ⟨hab, h2⟩)⟩
  have he₁ : endCount M₁ y = endCount L₁ ⟨y, hy₁⟩ :=
    endCount_map_apply (indHom G S₁) (indHom_injective G S₁) L₁ ⟨y, hy₁⟩
  have he₂ : endCount M₂ y = endCount L₂ ⟨y, hy₂⟩ :=
    endCount_map_apply (indHom G S₂) (indHom_injective G S₂) L₂ ⟨y, hy₂⟩
  -- Merge m = min e₁ e₂ pairs at y!
  let m := min (endCount M₁ y) (endCount M₂ y)
  obtain ⟨L, hpdL, hunionL, _, hlenL, hendxL, _⟩ :=
    exists_merge_at y S₁ S₂ hinter M₁ M₂ hpd₁ hpd₂ hdisj₁₂ hsupp₁ hsupp₂ m
      (min_le_left _ _) (min_le_right _ _)
  -- Vertex cardinality arithmetic: |S₁| + |S₂| = |V| + 1
  have hcard_sum : Fintype.card S₁ + Fintype.card S₂ = Fintype.card V + 1 := by
    classical
    have h1 : Fintype.card S₁ = (Finset.univ.filter (· ∈ S₁)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₁)) (by simp)]
    have h2 : Fintype.card S₂ = (Finset.univ.filter (· ∈ S₂)).card := by
      rw [Fintype.card_of_subtype (Finset.univ.filter (· ∈ S₂)) (by simp)]
    rw [h1, h2, ← Finset.card_union_add_card_inter]
    have hu : Finset.univ.filter (· ∈ S₁) ∪ Finset.univ.filter (· ∈ S₂) = Finset.univ := by
      ext v; simp [hcover v]
    have hi : Finset.univ.filter (· ∈ S₁) ∩ Finset.univ.filter (· ∈ S₂) = {y} := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨hv1, hv2⟩ => hinter v hv1 hv2, fun h => h ▸ ⟨hy₁, hy₂⟩⟩
    rw [hu, hi, Finset.card_univ, Finset.card_singleton]
  have hM₁_len : M₁.length = L₁.length := List.length_map _
  have hM₂_len : M₂.length = L₂.length := List.length_map _
  refine ⟨L, ⟨hpdL, hunionL.trans hunion⟩, ?_, ?_⟩ <;> omega

/- ## 4. Base Cases (`|V| = 1`, `K₂`) & Isomorphism Transfer of `PTree` -/

private lemma pDagger_of_card_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hcard : Fintype.card V = 1) (y : V) :
    PDagger G y := by
  refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, by simp, by simp [hcard]⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion_nil, Set.mem_empty_iff_false, SimpleGraph.mem_edgeSet, false_iff]
  intro hab
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  exact hab.ne (Subsingleton.elim a b)

/-- Unconditional proof of `PTree` for `K₂` (any connected graph on 2 vertices). -/
private theorem pTree_of_card_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hcard : Fintype.card W = 2) (hB : B.Connected) :
    PTree B := by
  intro y t ht
  have herase_card : (Finset.univ.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp herase_card
  have hzy : z ≠ y := by
    have hz_mem : z ∈ Finset.univ.erase y := by rw [hz_eq]; exact Finset.mem_singleton_self z
    exact (Finset.mem_erase.mp hz_mem).1
  have hall : ∀ v : W, v = y ∨ v = z := by
    intro v
    by_cases hvy : v = y
    · exact Or.inl hvy
    · right
      have hv_mem : v ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hvy, Finset.mem_univ v⟩
      rw [hz_eq, Finset.mem_singleton] at hv_mem
      exact hv_mem
  have hadj : B.Adj y z := by
    obtain ⟨w⟩ := hB y z
    cases w with
    | nil => exact absurd rfl hzy.symm
    | cons h rest =>
      rename_i u
      rcases hall u with rfl | rfl
      · exact absurd rfl h.ne
      · exact h
  let P : PathPiece B :=
    { fst := y
      snd := z
      walk := Walk.cons hadj Walk.nil
      isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hzy.symm])
      ne_ends := hzy.symm }
  refine ⟨[P], ⟨List.pairwise_singleton _ _, ?_⟩, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, Walk.mem_edges_toSubgraph,
      SimpleGraph.mem_edgeSet, P, Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    constructor
    · intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    · intro hab
      rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
      · exact absurd rfl hab.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab.ne
  · rw [hz_eq, Finset.sum_singleton]
    have hez : endCount [P] z = 1 := by simp [endCount_cons, P]
    have htz : t z ≤ 2 := ht z hzy
    rw [hez, hcard]
    unfold Nat.dist
    omega
  · rw [hz_eq, Finset.sum_singleton]
    have hey : endCount [P] y = 1 := by simp [endCount_cons, P]
    have hez : endCount [P] z = 1 := by simp [endCount_cons, P]
    have htz : t z ≤ 2 := ht z hzy
    rw [hey, hez, hcard]
    unfold Nat.dist
    omega

/-- Transfer `PTree` backwards across a graph isomorphism `e : B ≃g B'`. -/
private lemma pTree_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {B : SimpleGraph V} {B' : SimpleGraph W} (e : B ≃g B') (hB' : PTree B') :
    PTree B := by
  intro y t ht
  let t' : W → ℕ := fun w => t (e.symm w)
  have ht' : ∀ w, w ≠ e y → t' w ≤ 2 := by
    intro w hw
    apply ht (e.symm w)
    intro heq
    apply hw
    have := congrArg e heq
    simpa using this
  obtain ⟨L', hdec', hsum', htot'⟩ := hB' (e y) t' ht'
  let L := L'.map (PathPiece.map e.symm.toHom e.symm.injective)
  have hend_eq : ∀ v : V, endCount L v = endCount L' (e v) := by
    intro v
    have h := endCount_map_apply e.symm.toHom e.symm.injective L' (e v)
    simpa [L] using h
  have hsum_eq : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
      ∑ w ∈ Finset.univ.erase (e y), Nat.dist (endCount L' w) (t' w) := by
    refine Finset.sum_bij (fun v _ => e v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
      exact e.injective.ne hv
    · intro v₁ _ v₂ _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      intro h
      exact hw (by simpa using congrArg e h)
    · intro v _
      simp [hend_eq v, t']
  have hcard : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine ⟨L, ⟨hdec'.1.map _ _, ?_⟩, ?_, ?_⟩
  · rw [edgeUnion_map, hdec'.2]
    exact edgeSet_iso_image e.symm
  · rw [hsum_eq, hcard]; exact hsum'
  · rw [hend_eq y, hsum_eq, hcard]; exact htot'

/- ## 5. Walk Lifting, Cut-Vertex Splits, and Block Convexity -/

/-- Lift a walk in `G` whose entire support lies in `S` to a walk in `G.induce S`. -/
private def liftWalk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : V} (w : G.Walk u v) (hw : ∀ z ∈ w.support, z ∈ S),
      (G.induce S).Walk ⟨u, hw u (Walk.start_mem_support w)⟩
        ⟨v, hw v (Walk.end_mem_support w)⟩
  | _, _, .nil, _ => .nil
  | _, _, @Walk.cons _ _ a b _ h rest, hw =>
    have hb : b ∈ S := hw b (by simp [Walk.support_cons])
    have hadj : (G.induce S).Adj ⟨a, hw a (Walk.start_mem_support (.cons h rest))⟩ ⟨b, hb⟩ := h
    .cons hadj (liftWalk rest (fun z hz => hw z (by simp [Walk.support_cons, hz])))

/-- If `G` is connected and `U ⊆ {y}ᶜ` is closed under adjacency away from `y`, then
`G.induce (insert y U)` is connected. -/
private lemma connected_induce_insert_of_closed {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (y : V) (U : Set V) (hyU : y ∉ U)
    (hclosed : ∀ u ∈ U, ∀ v, G.Adj u v → v ≠ y → v ∈ U) :
    (G.induce (insert y U)).Connected := by
  have hy_mem : y ∈ insert y U := Set.mem_insert y U
  have hreach_y : ∀ u (hu : u ∈ U),
      (G.induce (insert y U)).Reachable ⟨u, Set.mem_insert_of_mem y hu⟩ ⟨y, hy_mem⟩ := by
    intro u hu
    obtain ⟨w⟩ := hG u y
    have hwalk : ∀ {a b : V} (p : G.Walk a b), b = y → ∀ (ha : a ∈ U),
        (G.induce (insert y U)).Reachable ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ := by
      intro a b p
      induction p with
      | nil => intro hby ha; exact absurd (hby ▸ ha) hyU
      | @cons a c b h rest ih =>
        intro hby ha
        by_cases hcy : c = y
        · have hay : G.Adj a y := hcy ▸ h
          exact Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨y, hy_mem⟩ from hay)
        · have hcU : c ∈ U := hclosed a ha c h hcy
          exact (Adj.reachable (show (G.induce (insert y U)).Adj
            ⟨a, Set.mem_insert_of_mem y ha⟩ ⟨c, Set.mem_insert_of_mem y hcU⟩ from h)).trans
            (ih hby hcU)
    exact hwalk w rfl hu
  have : Nonempty (insert y U : Set V) := ⟨⟨y, hy_mem⟩⟩
  refine ⟨fun a b => ?_⟩
  have hto_y : ∀ x : (insert y U : Set V), (G.induce (insert y U)).Reachable x ⟨y, hy_mem⟩ := by
    rintro ⟨x, hx⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxU
    · exact Reachable.refl _
    · exact hreach_y x hxU
  exact (hto_y a).trans (hto_y b).symm

/-- Splitting a connected graph on `≥ 3` vertices at a cut-vertex `y`. -/
private lemma exists_cutVertex_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (y : V) (hcut : ¬ (G.induce ({y}ᶜ : Set V)).Connected) :
    ∃ (S₁ S₂ : Set V),
      y ∈ S₁ ∧ y ∈ S₂ ∧
      (∀ v, v ∈ S₁ → v ∈ S₂ → v = y) ∧
      (∀ v, v ∈ S₁ ∨ v ∈ S₂) ∧
      (∀ u v, G.Adj u v → (u ∈ S₁ ∧ v ∈ S₁) ∨ (u ∈ S₂ ∧ v ∈ S₂)) ∧
      (G.induce S₁).Connected ∧
      (G.induce S₂).Connected ∧
      (∀ [Fintype S₁], Fintype.card S₁ < Fintype.card V) ∧
      (∀ [Fintype S₂], Fintype.card S₂ < Fintype.card V) := by
  classical
  have hne_compl : ({y}ᶜ : Set V).Nonempty := by
    have : 1 < Fintype.card V := by omega
    obtain ⟨u, hu⟩ := Fintype.exists_ne_of_one_lt_card this y
    exact ⟨u, hu⟩
  obtain ⟨u₀, hu₀⟩ := hne_compl
  have hu₀_ne : u₀ ≠ y := hu₀
  let C : Set V := {v : V | ∃ hv : v ≠ y, (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ ⟨v, hv⟩}
  have hu₀C : u₀ ∈ C := ⟨hu₀_ne, Reachable.refl _⟩
  have hnot_all : ∃ w : V, w ≠ y ∧ w ∉ C := by
    by_contra hall
    push Not at hall
    apply hcut
    have : Nonempty ({y}ᶜ : Set V) := ⟨⟨u₀, hu₀⟩⟩
    refine ⟨fun a b => ?_⟩
    have ha : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ a := by
      rcases hall a.1 a.2 with ⟨_, h⟩; exact h
    have hb : (G.induce ({y}ᶜ : Set V)).Reachable ⟨u₀, hu₀⟩ b := by
      rcases hall b.1 b.2 with ⟨_, h⟩; exact h
    exact ha.symm.trans hb
  obtain ⟨w₀, hw₀_ne, hw₀_notC⟩ := hnot_all
  let U₂ : Set V := {v : V | v ≠ y ∧ v ∉ C}
  let S₁ : Set V := insert y C
  let S₂ : Set V := insert y U₂
  have hyC : y ∉ C := fun ⟨h, _⟩ => h rfl
  have hyU₂ : y ∉ U₂ := fun ⟨h, _⟩ => h rfl
  have hC_closed : ∀ u ∈ C, ∀ v, G.Adj u v → v ≠ y → v ∈ C := by
    rintro u ⟨hu, hru⟩ v huv hvy
    exact ⟨hvy, hru.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hvy⟩ from huv))⟩
  have hU₂_closed : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ≠ y → v ∈ U₂ := by
    rintro u ⟨hu, huC⟩ v huv hvy
    refine ⟨hvy, fun hvC => huC ?_⟩
    rcases hvC with ⟨_, hrv⟩
    exact ⟨hu, hrv.trans (Adj.reachable (show (G.induce ({y}ᶜ : Set V)).Adj ⟨v, hvy⟩ ⟨u, hu⟩ from huv.symm))⟩
  refine ⟨S₁, S₂, Set.mem_insert y C, Set.mem_insert y U₂, ?_, ?_, ?_,
    connected_induce_insert_of_closed hG y C hyC hC_closed,
    connected_induce_insert_of_closed hG y U₂ hyU₂ hU₂_closed, ?_, ?_⟩
  · intro v hv₁ hv₂
    rcases Set.mem_insert_iff.mp hv₁ with rfl | hvC
    · rfl
    · rcases Set.mem_insert_iff.mp hv₂ with rfl | ⟨_, hvnotC⟩
      · rfl
      · exact absurd hvC hvnotC
  · intro v
    by_cases hvy : v = y
    · exact Or.inl (hvy ▸ Set.mem_insert y C)
    · by_cases hvC : v ∈ C
      · exact Or.inl (Set.mem_insert_of_mem y hvC)
      · exact Or.inr (Set.mem_insert_of_mem y ⟨hvy, hvC⟩)
  · intro u v huv
    by_cases huy : u = y
    · rw [huy]
      by_cases hvC : v ∈ C
      · exact Or.inl ⟨Set.mem_insert y C, Set.mem_insert_of_mem y hvC⟩
      · exact Or.inr ⟨Set.mem_insert y U₂, Set.mem_insert_of_mem y ⟨(huy ▸ huv).ne.symm, hvC⟩⟩
    · by_cases hvy : v = y
      · rw [hvy]
        by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert y C⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩, Set.mem_insert y U₂⟩
      · by_cases huC : u ∈ C
        · exact Or.inl ⟨Set.mem_insert_of_mem y huC, Set.mem_insert_of_mem y (hC_closed u huC v huv hvy)⟩
        · exact Or.inr ⟨Set.mem_insert_of_mem y ⟨huy, huC⟩,
            Set.mem_insert_of_mem y (hU₂_closed u ⟨huy, huC⟩ v huv hvy)⟩
  · intro _
    have hnot : w₀ ∉ S₁ := by
      rintro (rfl | h)
      · exact hw₀_ne rfl
      · exact hw₀_notC h
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)
  · intro _
    have hnot : u₀ ∉ S₂ := by
      rintro (rfl | ⟨_, h⟩)
      · exact hu₀_ne rfl
      · exact h hu₀C
    exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hnot)

/-- The vertex set of the unique block containing a non-cut-vertex `y`:
vertices `v` that stay on the `y`-side of every cut-vertex `c` of `G`. -/
private def blockSet {V : Type*} (G : SimpleGraph V) (y : V) : Set V :=
  {v : V | ∀ c : V, ¬ (G.induce ({c}ᶜ : Set V)).Connected →
    ∀ (hvc : v ≠ c) (hyc : y ≠ c),
      (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨y, hyc⟩}

private lemma mem_blockSet_self {V : Type*} (G : SimpleGraph V) (y : V) : y ∈ blockSet G y :=
  fun _ _ _ _ => Reachable.refl _

private lemma mem_blockSet_of_adj {V : Type*} {G : SimpleGraph V} {y w : V} (h : G.Adj y w) :
    w ∈ blockSet G y :=
  fun _ _ _ _ => Adj.reachable h.symm

private lemma two_le_card_blockSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 2 ≤ Fintype.card V) (y : V) [Fintype (blockSet G y)] :
    2 ≤ Fintype.card (blockSet G y) := by
  have h1 : 1 < Fintype.card V := by omega
  obtain ⟨u, huy⟩ := Fintype.exists_ne_of_one_lt_card h1 y
  obtain ⟨w⟩ := hG y u
  cases w with
  | nil => exact absurd rfl huy
  | @cons _ v _ hadj _ =>
    have hyB : y ∈ blockSet G y := mem_blockSet_self G y
    have hvB : v ∈ blockSet G y := mem_blockSet_of_adj hadj
    have hne : (⟨y, hyB⟩ : blockSet G y) ≠ ⟨v, hvB⟩ := by
      intro h; exact hadj.ne (congrArg Subtype.val h)
    exact Fintype.one_lt_card_iff.mpr ⟨⟨y, hyB⟩, ⟨v, hvB⟩, hne⟩

/-- **Key Convexity Lemma:** Every simple path in `G` with both endpoints in `blockSet G y`
lies entirely inside `blockSet G y`. -/
private lemma mem_blockSet_of_mem_path_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y u w : V}
    {p : G.Walk u w} (hp : p.IsPath) (hu : u ∈ blockSet G y) (hw : w ∈ blockSet G y)
    {v : V} (hv : v ∈ p.support) :
    v ∈ blockSet G y := by
  intro c hcut hvc hyc
  let p₁ := p.takeUntil v hv
  let p₂ := p.dropUntil v hv
  have hdisj : c ∉ p₁.support ∨ c ∉ p₂.support := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hc₁, hc₂⟩
    have hc₂_tail : c ∈ p₂.support.tail := by
      cases hp2 : p₂ with
      | nil =>
        rw [hp2, Walk.support_nil, List.mem_singleton] at hc₂
        exact absurd hc₂.symm hvc
      | cons h rest =>
        rw [hp2, Walk.support_cons, List.mem_cons] at hc₂
        rcases hc₂ with rfl | hrest
        · exact absurd rfl hvc
        · simpa [hp2, Walk.support_cons] using hrest
    have hnd : p.support.Nodup := hp.support_nodup
    rw [← p.take_spec hv, Walk.support_append, List.nodup_append] at hnd
    exact hnd.2.2 c hc₁ c hc₂_tail rfl
  rcases hdisj with hc₁ | hc₂
  · have hsub : ∀ z ∈ p₁.reverse.support, z ∈ ({c}ᶜ : Set V) := by
      intro z hz hzc
      rw [Walk.support_reverse, List.mem_reverse] at hz
      exact hc₁ (hzc ▸ hz)
    have huc : u ≠ c := hsub u (by simp [p₁])
    have hreach : (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨u, huc⟩ :=
      ⟨liftWalk p₁.reverse hsub⟩
    exact hreach.trans (hu c hcut huc hyc)
  · have hsub : ∀ z ∈ p₂.support, z ∈ ({c}ᶜ : Set V) := by
      intro z hz hzc
      exact hc₂ (hzc ▸ hz)
    have hwc : w ≠ c := hsub w (Walk.end_mem_support p₂)
    have hreach : (G.induce ({c}ᶜ : Set V)).Reachable ⟨v, hvc⟩ ⟨w, hwc⟩ :=
      ⟨liftWalk p₂ hsub⟩
    exact hreach.trans (hw c hcut hwc hyc)

private lemma connected_induce_blockSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V) :
    (G.induce (blockSet G y)).Connected := by
  have hyB : y ∈ blockSet G y := mem_blockSet_self G y
  have hto_y : ∀ a : blockSet G y, (G.induce (blockSet G y)).Reachable a ⟨y, hyB⟩ := by
    rintro ⟨u, hu⟩
    obtain ⟨w⟩ := hG u y
    let p := w.toPath
    have hsupp : ∀ z ∈ p.1.support, z ∈ blockSet G y :=
      fun z hz => mem_blockSet_of_mem_path_support p.2 hu hyB hz
    exact ⟨liftWalk p.1 hsupp⟩
  have : Nonempty (blockSet G y) := ⟨⟨y, hyB⟩⟩
  exact ⟨fun a b => (hto_y a).trans (hto_y b).symm⟩

/-- When `y` is not a cut-vertex and `|blockSet G y| ≥ 3`, `G.induce (blockSet G y)` is 2-connected! -/
private lemma isTwoConnected_induce_blockSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V)
    (hy_not_cut : (G.induce ({y}ᶜ : Set V)).Connected)
    [Fintype (blockSet G y)] (hcard : 3 ≤ Fintype.card (blockSet G y)) :
    IsTwoConnected (G.induce (blockSet G y)) := by
  refine ⟨hcard, connected_induce_blockSet hG y, ?_⟩
  intro a
  have : Nonempty ({b : blockSet G y // b ∈ ({a}ᶜ : Set (blockSet G y))}) := by
    have : 1 < Fintype.card (blockSet G y) := by omega
    obtain ⟨b, hba⟩ := Fintype.exists_ne_of_one_lt_card this a
    exact ⟨⟨b, hba⟩⟩
  refine ⟨fun u v => ?_⟩
  have hne_u : u.1.1 ≠ a.1 := fun h => u.2 (Subtype.ext h)
  have hne_v : v.1.1 ≠ a.1 := fun h => v.2 (Subtype.ext h)
  have hreach_Ga : (G.induce ({a.1}ᶜ : Set V)).Reachable ⟨u.1.1, hne_u⟩ ⟨v.1.1, hne_v⟩ := by
    by_cases ha_conn : (G.induce ({a.1}ᶜ : Set V)).Connected
    · exact ha_conn ⟨u.1.1, hne_u⟩ ⟨v.1.1, hne_v⟩
    · have hya : y ≠ a.1 := fun h => ha_conn (h ▸ hy_not_cut)
      exact (u.1.2 a.1 ha_conn hne_u hya).trans (v.1.2 a.1 ha_conn hne_v hya).symm
  obtain ⟨w⟩ := hreach_Ga
  let p := w.toPath
  let q := p.1.map (indHom G ({a.1}ᶜ : Set V))
  have hq_path : q.IsPath := p.2.map (indHom_injective G ({a.1}ᶜ : Set V))
  have hq_supp_B : ∀ z ∈ q.support, z ∈ blockSet G y :=
    fun z hz => mem_blockSet_of_mem_path_support hq_path u.1.2 v.1.2 hz
  -- Lift p.1 into (G.induce (blockSet G y)).induce ({a}ᶜ)
  have hsupp_all : ∀ z : ({a.1}ᶜ : Set V), z ∈ p.1.support → z.1 ∈ blockSet G y := by
    intro z hz
    have hmem : indHom G ({a.1}ᶜ : Set V) z ∈ q.support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hz
    exact hq_supp_B z.1 hmem
  have hwalk_build :
      ∀ {s t : ({a.1}ᶜ : Set V)} (walk : (G.induce ({a.1}ᶜ : Set V)).Walk s t)
        (hs : ∀ z ∈ walk.support, z.1 ∈ blockSet G y),
        ((G.induce (blockSet G y)).induce ({a}ᶜ : Set (blockSet G y))).Reachable
          ⟨⟨s.1, hs s (Walk.start_mem_support walk)⟩, fun h => s.2 (congrArg Subtype.val h)⟩
          ⟨⟨t.1, hs t (Walk.end_mem_support walk)⟩, fun h => t.2 (congrArg Subtype.val h)⟩ := by
    intro s t walk
    induction walk with
    | nil => intro _; exact Reachable.refl _
    | @cons s₁ s₂ t₁ hadj rest ih =>
      intro hs
      have hrest : ∀ z ∈ rest.support, z.1 ∈ blockSet G y :=
        fun z hz => hs z (by simp [Walk.support_cons, hz])
      have hadj' : ((G.induce (blockSet G y)).induce ({a}ᶜ : Set (blockSet G y))).Adj
          ⟨⟨s₁.1, hs s₁ (Walk.start_mem_support (.cons hadj rest))⟩,
            fun h => s₁.2 (congrArg Subtype.val h)⟩
          ⟨⟨s₂.1, hrest s₂ (Walk.start_mem_support rest)⟩,
            fun h => s₂.2 (congrArg Subtype.val h)⟩ := hadj
      exact (Adj.reachable hadj').trans (ih hrest)
  exact hwalk_build p.1 hsupp_all

/- ## 6. Unique-Attachment Partition of `V \ blockSet G y` & Theorem B -/

/-- For `x ∈ blockSet G y`, the attached child subgraph `attachSet G y x` consists of `x`
together with all components of `G - blockSet G y` adjacent to `x`. -/
private def attachSet {V : Type*} (G : SimpleGraph V) (y x : V) : Set V :=
  insert x {w : V | ∃ (hw : w ∉ blockSet G y) (u : V) (hu : u ∉ blockSet G y),
    G.Adj u x ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u, hu⟩}

private lemma mem_attachSet_self {V : Type*} (G : SimpleGraph V) (y x : V) : x ∈ attachSet G y x :=
  Set.mem_insert x _

private lemma attachSet_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y x₁ x₂ w : V}
    (hx₁ : x₁ ∈ blockSet G y) (hx₂ : x₂ ∈ blockSet G y) (hw : w ∉ blockSet G y)
    (hw₁ : w ∈ attachSet G y x₁) (hw₂ : w ∈ attachSet G y x₂) :
    x₁ = x₂ := by
  by_contra hne
  have h1 : ∃ (u₁ : V) (hu₁ : u₁ ∉ blockSet G y),
      G.Adj u₁ x₁ ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u₁, hu₁⟩ := by
    rcases Set.mem_insert_iff.mp hw₁ with rfl | ⟨_, u₁, hu₁, hadj₁, hr₁⟩
    · exact absurd hx₁ hw
    · exact ⟨u₁, hu₁, hadj₁, hr₁⟩
  have h2 : ∃ (u₂ : V) (hu₂ : u₂ ∉ blockSet G y),
      G.Adj u₂ x₂ ∧ (G.induce (blockSet G y)ᶜ).Reachable ⟨w, hw⟩ ⟨u₂, hu₂⟩ := by
    rcases Set.mem_insert_iff.mp hw₂ with rfl | ⟨_, u₂, hu₂, hadj₂, hr₂⟩
    · exact absurd hx₂ hw
    · exact ⟨u₂, hu₂, hadj₂, hr₂⟩
  rcases h1 with ⟨u₁, hu₁, hadj₁, hr₁⟩
  rcases h2 with ⟨u₂, hu₂, hadj₂, hr₂⟩
  obtain ⟨q₀⟩ := hr₁.symm.trans hr₂
  let q := q₀.toPath
  let qG := q.1.map (indHom G (blockSet G y)ᶜ)
  have hqG_path : qG.IsPath := q.2.map (indHom_injective G (blockSet G y)ᶜ)
  have hqG_out : ∀ z ∈ qG.support, z ∉ blockSet G y := by
    intro z hz
    rw [Walk.support_map, List.mem_map] at hz
    rcases hz with ⟨a, _, rfl⟩
    exact a.2
  have hx₂_not : x₂ ∉ qG.support := fun h => hqG_out x₂ h hx₂
  have hadj₂' : G.Adj (indHom G (blockSet G y)ᶜ ⟨u₂, hu₂⟩) x₂ := hadj₂
  have hcat_path : (qG.concat hadj₂').IsPath := isPath_concat_of_notMem hqG_path hadj₂' hx₂_not
  have hx₁_not : x₁ ∉ (qG.concat hadj₂').support := by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton]
    rintro (h | h)
    · exact hqG_out x₁ h hx₁
    · exact hne h
  have hadj₁' : G.Adj x₁ (indHom G (blockSet G y)ᶜ ⟨u₁, hu₁⟩) := hadj₁.symm
  have hp_path : (Walk.cons hadj₁' (qG.concat hadj₂')).IsPath :=
    Walk.IsPath.cons hcat_path hx₁_not
  have hu₁_supp : u₁ ∈ (Walk.cons hadj₁' (qG.concat hadj₂')).support :=
    List.mem_cons_of_mem x₁ (Walk.start_mem_support (qG.concat hadj₂'))
  exact hu₁ (mem_blockSet_of_mem_path_support hp_path hx₁ hx₂ hu₁_supp)

private lemma attachSet_y_eq_singleton {V : Type*} {G : SimpleGraph V} (y : V) :
    attachSet G y y = {y} := by
  ext w
  simp only [attachSet, Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨_, u, hu, hadj, _⟩)
    · rfl
    · exact absurd (mem_blockSet_of_adj hadj.symm) hu
  · intro h; exact Or.inl h

private lemma exists_attachSet_of_notMem {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (y : V) {w : V} (hw : w ∉ blockSet G y) :
    ∃ x ∈ blockSet G y, x ≠ y ∧ w ∈ attachSet G y x := by
  obtain ⟨p⟩ := hG w y
  have hwalk : ∀ {a b : V} (walk : G.Walk a b), b = y → a ∉ blockSet G y →
      ∃ x ∈ blockSet G y, x ≠ y ∧ a ∈ attachSet G y x := by
    intro a b walk
    induction walk with
    | nil => intro hby ha; exact absurd (hby ▸ mem_blockSet_self G y) ha
    | @cons a c b hadj rest ih =>
      intro hby ha
      by_cases hc : c ∈ blockSet G y
      · refine ⟨c, hc, ?_, Set.mem_insert_of_mem c ⟨ha, a, ha, hadj, Reachable.refl _⟩⟩
        intro hcy; subst hcy
        exact ha (mem_blockSet_of_adj hadj.symm)
      · obtain ⟨x, hxB, hxy, hcx⟩ := ih hby hc
        rcases Set.mem_insert_iff.mp hcx with rfl | ⟨_, u, hu, hadju, hru⟩
        · exact absurd hxB hc
        · have hadj_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨a, ha⟩ ⟨c, hc⟩ := hadj
          exact ⟨x, hxB, hxy,
            Set.mem_insert_of_mem x ⟨ha, u, hu, hadju, (Adj.reachable hadj_out).trans hru⟩⟩
  exact hwalk p rfl hw

private lemma connected_induce_attachSet {V : Type*} {G : SimpleGraph V} (y x : V) :
    (G.induce (attachSet G y x)).Connected := by
  have hxA : x ∈ attachSet G y x := mem_attachSet_self G y x
  have hto_x : ∀ a : attachSet G y x, (G.induce (attachSet G y x)).Reachable a ⟨x, hxA⟩ := by
    rintro ⟨w, hw⟩
    rcases Set.mem_insert_iff.mp hw with rfl | ⟨hwB, u, huB, hadj, hr⟩
    · exact Reachable.refl _
    · obtain ⟨q⟩ := hr
      have hwalk : ∀ {s t : ((blockSet G y)ᶜ : Set V)}
          (walk : (G.induce ((blockSet G y)ᶜ : Set V)).Walk s t)
          (ht : t = ⟨u, huB⟩),
          (G.induce (attachSet G y x)).Reachable
            ⟨s.1, Set.mem_insert_of_mem x ⟨s.2, u, huB, hadj, ht ▸ ⟨walk⟩⟩⟩ ⟨x, hxA⟩ := by
        intro s t walk
        induction walk with
        | @nil s₀ =>
          intro ht
          have hsu : G.Adj s₀.1 x := by rw [ht]; exact hadj
          exact Adj.reachable (show (G.induce (attachSet G y x)).Adj _ ⟨x, hxA⟩ from hsu)
        | @cons s₁ s₂ t₁ hstep rest ih =>
          intro ht
          have hadj' : (G.induce (attachSet G y x)).Adj
              ⟨s₁.1, Set.mem_insert_of_mem x ⟨s₁.2, u, huB, hadj, ht ▸ ⟨Walk.cons hstep rest⟩⟩⟩
              ⟨s₂.1, Set.mem_insert_of_mem x ⟨s₂.2, u, huB, hadj, ht ▸ ⟨rest⟩⟩⟩ := hstep
          exact (Adj.reachable hadj').trans (ih ht)
      exact hwalk q rfl
  have : Nonempty (attachSet G y x) := ⟨⟨x, hxA⟩⟩
  exact ⟨fun a b => (hto_x a).trans (hto_x b).symm⟩

private lemma attachSet_disjoint_of_ne {V : Type*} [DecidableEq V] {G : SimpleGraph V} {y x₁ x₂ : V}
    (hx₁ : x₁ ∈ blockSet G y) (hx₂ : x₂ ∈ blockSet G y) (hne : x₁ ≠ x₂) :
    Disjoint (attachSet G y x₁) (attachSet G y x₂) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  by_cases hwB : w ∈ blockSet G y
  · rcases Set.mem_insert_iff.mp hw₁ with rfl | ⟨hnot, _⟩
    · rcases Set.mem_insert_iff.mp hw₂ with h | ⟨hnot, _⟩
      · exact hne h
      · exact hnot hwB
    · exact hnot hwB
  · exact hne (attachSet_unique hx₁ hx₂ hwB hw₁ hw₂)

private lemma attachSet_inter_blockSet {V : Type*} {G : SimpleGraph V} {y x : V}
    (hx : x ∈ blockSet G y) :
    ∀ v, v ∈ blockSet G y → v ∈ attachSet G y x → v = x := by
  intro v hvB hvA
  rcases Set.mem_insert_iff.mp hvA with rfl | ⟨hvNotB, _⟩
  · rfl
  · exact absurd hvB hvNotB

private lemma adj_mem_blockSet_or_attachSet {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V) {a b : V} (hab : G.Adj a b) :
    (a ∈ blockSet G y ∧ b ∈ blockSet G y) ∨
    ∃ x ∈ blockSet G y, x ≠ y ∧ a ∈ attachSet G y x ∧ b ∈ attachSet G y x := by
  by_cases ha : a ∈ blockSet G y
  · by_cases hb : b ∈ blockSet G y
    · exact Or.inl ⟨ha, hb⟩
    · right
      refine ⟨a, ha, ?_, mem_attachSet_self G y a,
        Set.mem_insert_of_mem a ⟨hb, b, hb, hab.symm, Reachable.refl _⟩⟩
      intro hay; subst hay; exact hb (mem_blockSet_of_adj hab)
  · by_cases hb : b ∈ blockSet G y
    · right
      refine ⟨b, hb, ?_,
        Set.mem_insert_of_mem b ⟨ha, a, ha, hab, Reachable.refl _⟩, mem_attachSet_self G y b⟩
      intro hby; subst hby; exact ha (mem_blockSet_of_adj hab.symm)
    · right
      obtain ⟨x, hxB, hxy, hax⟩ := exists_attachSet_of_notMem hG y ha
      rcases Set.mem_insert_iff.mp hax with rfl | ⟨_, u, hu, hadj, hr⟩
      · exact absurd hxB ha
      · have hba_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨b, hb⟩ ⟨a, ha⟩ := hab.symm
        exact ⟨x, hxB, hxy, hax,
          Set.mem_insert_of_mem x ⟨hb, u, hu, hadj, (Adj.reachable hba_out).trans hr⟩⟩

private lemma card_attachSet_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {y x : V}
    (hxy : x ≠ y) [Fintype (attachSet G y x)] :
    Fintype.card (attachSet G y x) < Fintype.card V := by
  have hy_not : y ∉ attachSet G y x := by
    rintro (h | ⟨hyNotB, _⟩)
    · exact hxy h.symm
    · exact hyNotB (mem_blockSet_self G y)
  exact Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (by simpa using hy_not)

private lemma nat_add_eq_dist_add_two_min (a b : ℕ) : a + b = Nat.dist a b + 2 * min a b := by
  unfold Nat.dist; omega

/-- **Theorem B (Complete Block-Cut Tree Reduction to 2-Connected Blocks):**
Assuming `PTree B` holds for every 2-connected graph `B : SimpleGraph (Fin k)` (`k ≥ 3`),
`PDagger G y` holds for EVERY finite connected graph `G` and EVERY root `y ∈ V(G)`! -/
private theorem pDagger_of_pTree_twoConnected.{u}
    (hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B) :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected → ∀ y : V, PDagger G y := by
  -- Strong induction on n = Fintype.card V
  have hMain : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → ∀ y : V, PDagger G y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G hcard hG y
      by_cases h1 : n ≤ 1
      · have hn1 : Fintype.card V = 1 := by
          have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
          omega
        exact pDagger_of_card_one G hn1 y
      by_cases h2 : n = 2
      · have hn2 : Fintype.card V = 2 := by omega
        exact pDagger_of_pTree (pTree_of_card_two G hn2 hG) y
      have hge3 : 3 ≤ Fintype.card V := by omega
      -- Case 1: y is a cut-vertex of G -> Theorem A!
      by_cases hy_conn : (G.induce ({y}ᶜ : Set V)).Connected
      · -- Case 2: y is NOT a cut-vertex! Extract the unique block B = G[blockSet G y].
        classical
        let Bset : Set V := blockSet G y
        have hyB : y ∈ Bset := mem_blockSet_self G y
        have hB_conn : (G.induce Bset).Connected := connected_induce_blockSet hG y
        have hB_ge2 : 2 ≤ Fintype.card Bset := two_le_card_blockSet hG (by omega) y
        -- B satisfies PTree! (either |B| = 2 -> K₂, or |B| ≥ 3 -> 2-connected -> hTwoConn)
        have hB_PTree : PTree (G.induce Bset) := by
          by_cases hB2 : Fintype.card Bset = 2
          · exact pTree_of_card_two (G.induce Bset) hB2 hB_conn
          · have hB3 : 3 ≤ Fintype.card Bset := by omega
            have h2c : IsTwoConnected (G.induce Bset) :=
              isTwoConnected_induce_blockSet hG y hy_conn hB3
            let eqv : Bset ≃ Fin (Fintype.card Bset) := Fintype.equivFin Bset
            let Bfin : SimpleGraph (Fin (Fintype.card Bset)) := (G.induce Bset).comap eqv.symm
            let iso : G.induce Bset ≃g Bfin :=
              { toEquiv := eqv
                map_rel_iff' := by intro a b; simp [Bfin] }
            have h2c_fin : IsTwoConnected Bfin := by
              refine ⟨by rw [Fintype.card_fin]; exact h2c.1,
                h2c.2.1.map iso.toHom iso.surjective, ?_⟩
              intro v
              have hconn := h2c.2.2 (iso.symm v)
              let iso_del : (G.induce Bset).induce ({iso.symm v}ᶜ : Set Bset) →g
                  Bfin.induce ({v}ᶜ : Set (Fin (Fintype.card Bset))) :=
                { toFun := fun a => ⟨iso a.1, fun h => a.2 (by simpa using congrArg iso.symm h)⟩
                  map_rel' := fun h => iso.map_rel_iff.mpr h }
              have hsurj : Function.Surjective iso_del := by
                intro b
                refine ⟨⟨iso.symm b.1, fun h => b.2 (by simpa using congrArg iso h)⟩, ?_⟩
                exact Subtype.ext (iso.apply_symm_apply b.1)
              exact hconn.map iso_del hsurj
            exact pTree_of_iso iso (hTwoConn (Fintype.card Bset) Bfin h2c_fin)
        -- For every x ∈ Bset \ {y}, apply strong IH to G[attachSet G y x]!
        have hchild : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            PDagger (G.induce (attachSet G y x.1)) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hne : x.1 ≠ y := fun h => hxy (Subtype.ext h)
          have hlt : Fintype.card (attachSet G y x.1) < n := by
            rw [← hcard]; exact card_attachSet_lt hne
          exact ih (Fintype.card (attachSet G y x.1)) hlt (G.induce (attachSet G y x.1)) rfl
            (connected_induce_attachSet y x.1) ⟨x.1, mem_attachSet_self G y x.1⟩
        -- Choose decomposition L_x for each x ≠ y and define demand t(x) ∈ {0, 1, 2}!
        let L_of : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            List (PathPiece (G.induce (attachSet G y x.1))) :=
          fun x hxy => (hchild x hxy).choose
        have hL_spec : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            IsPathListDecomp (G.induce (attachSet G y x.1)) (L_of x hxy) ∧
            2 * (L_of x hxy).length ≤ Fintype.card (attachSet G y x.1) + 1 ∧
            2 * (L_of x hxy).length + 1 ≤
              Fintype.card (attachSet G y x.1) +
              endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
          fun x hxy => (hchild x hxy).choose_spec
        let t : Bset → ℕ := fun x =>
          if hxy : x = ⟨y, hyB⟩ then 0
          else
            let len := (L_of x hxy).length
            let sz := Fintype.card (attachSet G y x.1)
            if 2 * len + 1 ≤ sz then 0
            else if 2 * len = sz then 1
            else 2
        have ht_le2 : ∀ x : Bset, x ≠ ⟨y, hyB⟩ → t x ≤ 2 := by
          intro x hxy
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        have ht_len : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            2 * (L_of x hxy).length + 1 ≤ Fintype.card (attachSet G y x.1) + t x := by
          intro x hxy
          have hspec := (hL_spec x hxy).2.1
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        have ht_end : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            t x ≤ endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hspec1 := (hL_spec x hxy).2.1
          have hspec2 := (hL_spec x hxy).2.2
          dsimp only [t]
          rw [dif_neg hxy]
          split_ifs <;> omega
        -- Apply PTree to B with root ⟨y, hyB⟩ and demand t!
        obtain ⟨L_B, hdecB, hsumB, htotB⟩ := hB_PTree ⟨y, hyB⟩ t ht_le2
        -- Lift L_B to G
        let M_B := L_B.map (PathPiece.map (indHom G Bset) (indHom_injective G Bset))
        -- Lift each child L_of x hxy to G
        let M_of : ∀ (x : Bset), x ≠ ⟨y, hyB⟩ → List (PathPiece G) :=
          fun x hxy =>
            (L_of x hxy).map
              (PathPiece.map (indHom G (attachSet G y x.1)) (indHom_injective G (attachSet G y x.1)))
        -- Iteratively merge M_B with M_of x for all x ∈ F ⊆ Finset.univ.erase ⟨y, hyB⟩!
        have hmerge_iter : ∀ F : Finset Bset, ⟨y, hyB⟩ ∉ F →
            ∃ L : List (PathPiece G),
              PairwiseEdgeDisj L ∧
              edgeUnion L =
                Sym2.map (indHom G Bset) '' (G.induce Bset).edgeSet ∪
                ⋃ x ∈ F, Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet ∧
              (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ Bset ∪ ⋃ x ∈ F, attachSet G y x.1) ∧
              (∀ z : Bset, z ∉ F → endCount L z.1 = endCount L_B z) ∧
              2 * L.length + (∑ x ∈ F, 2 * min (endCount L_B x) (t x)) ≤
                2 * L_B.length +
                ∑ x ∈ F, ((Fintype.card (attachSet G y x.1) - 1) + t x) := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro _
            refine ⟨M_B, hdecB.1.map _ _, ?_, ?_, ?_, ?_⟩
            · rw [edgeUnion_map, hdecB.2]; simp
            · intro P hP v hv
              rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩
              exact Or.inl u.2
            · intro z _
              exact endCount_map_apply (indHom G Bset) (indHom_injective G Bset) L_B z
            · simp [M_B]
          | @insert x F hxF ih =>
            intro hy_not
            have hxy : x ≠ ⟨y, hyB⟩ := fun h => hy_not (h ▸ Finset.mem_insert_self x F)
            have hy_notF : ⟨y, hyB⟩ ∉ F := fun h => hy_not (Finset.mem_insert_of_mem h)
            obtain ⟨L₀, hpd₀, hunion₀, hsupp₀, hend₀, hlen₀⟩ := ih hy_notF
            let Mx := M_of x hxy
            have hpdx : PairwiseEdgeDisj Mx := (hL_spec x hxy).1.1.map _ _
            have hunionx : edgeUnion Mx =
                Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet := by
              rw [edgeUnion_map, (hL_spec x hxy).1.2]
            have hsuppx : ∀ Q ∈ Mx, ∀ v ∈ Q.walk.support, v ∈ attachSet G y x.1 := by
              intro Q hQ v hv
              rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩
              exact u.2
            let S₁ : Set V := Bset ∪ ⋃ z ∈ F, attachSet G y z.1
            let S₂ : Set V := attachSet G y x.1
            have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x.1 := by
              intro v hv₁ hv₂
              rcases hv₁ with hvB | hvF
              · exact attachSet_inter_blockSet x.2 v hvB hv₂
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact absurd hv₂ (Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hvz)
            have hdisj : Disjoint (edgeUnion L₀) (edgeUnion Mx) := by
              rw [hunion₀, hunionx, Set.disjoint_left]
              intro e he₁ he₂
              induction e using Sym2.ind with | _ a b =>
              rw [image_indHom_edgeSet_iff] at he₂
              rcases he₁ with heB | heF
              · rw [image_indHom_edgeSet_iff] at heB
                have ha : a = x.1 := attachSet_inter_blockSet x.2 a heB.2.1 he₂.2.1
                have hb : b = x.1 := attachSet_inter_blockSet x.2 b heB.2.2 he₂.2.2
                exact he₂.1.ne (ha.trans hb.symm)
              · simp only [Set.mem_iUnion, exists_prop] at heF
                rcases heF with ⟨z, hzF, hez⟩
                rw [image_indHom_edgeSet_iff] at hez
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hez.2.1 he₂.2.1
            have heL₀_x : endCount L₀ x.1 = endCount L_B x := hend₀ x hxF
            have heMx_x : endCount Mx x.1 =
                endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
              endCount_map_apply (indHom G (attachSet G y x.1))
                (indHom_injective G (attachSet G y x.1)) (L_of x hxy)
                ⟨x.1, mem_attachSet_self G y x.1⟩
            let m := min (endCount L_B x) (t x)
            have hm₁ : m ≤ endCount L₀ x.1 := by rw [heL₀_x]; exact min_le_left _ _
            have hm₂ : m ≤ endCount Mx x.1 := by
              rw [heMx_x]; exact le_trans (min_le_right _ _) (ht_end x hxy)
            obtain ⟨L₁, hpd₁, hunion₁, hsupp₁, hlen₁, _, hendv₁⟩ :=
              exists_merge_at x.1 S₁ S₂ hinter L₀ Mx hpd₀ hpdx hdisj hsupp₀ hsuppx m hm₁ hm₂
            refine ⟨L₁, hpd₁, ?_, ?_, ?_, ?_⟩
            · rw [hunion₁, hunion₀, hunionx]
              ext e
              simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
              constructor
              · rintro ((hB | ⟨z, hzF, hz⟩) | hx_e)
                · exact Or.inl hB
                · exact Or.inr ⟨z, Or.inr hzF, hz⟩
                · exact Or.inr ⟨x, Or.inl rfl, hx_e⟩
              · rintro (hB | ⟨z, rfl | hzF, hz⟩)
                · exact Or.inl (Or.inl hB)
                · exact Or.inr hz
                · exact Or.inl (Or.inr ⟨z, hzF, hz⟩)
            · intro P hP v hv
              have hv12 := hsupp₁ P hP v hv
              rcases hv12 with (hvB | hvF) | hvx
              · exact Or.inl hvB
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hzF, hvz⟩)
              · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self x F, hvx⟩)
            · intro z hz_not
              have hzx : z.1 ≠ x.1 := fun h => hz_not (Subtype.ext h ▸ Finset.mem_insert_self x F)
              have hz_notF : z ∉ F := fun h => hz_not (Finset.mem_insert_of_mem h)
              rw [hendv₁ z.1 hzx, hend₀ z hz_notF]
              have hz_not_range : z.1 ∉ Set.range (indHom G (attachSet G y x.1)) := by
                rintro ⟨u, hu⟩
                have hzx' : z.1 = x.1 := attachSet_inter_blockSet x.2 z.1 z.2 (hu ▸ u.2)
                exact hzx hzx'
              have h0 : endCount Mx z.1 = 0 :=
                endCount_map_of_notMem_range _ _ _ hz_not_range
              omega
            · rw [Finset.sum_insert hxF, Finset.sum_insert hxF]
              have hMx_len : Mx.length = (L_of x hxy).length := List.length_map _
              have hsz_pos : 1 ≤ Fintype.card (attachSet G y x.1) :=
                Fintype.card_pos_iff.mpr ⟨⟨x.1, mem_attachSet_self G y x.1⟩⟩
              have htx_len := ht_len x hxy
              omega
        -- Instantiate F = Finset.univ.erase ⟨y, hyB⟩!
        let F_all : Finset Bset := Finset.univ.erase ⟨y, hyB⟩
        have hy_not_Fall : ⟨y, hyB⟩ ∉ F_all := Finset.notMem_erase _ _
        obtain ⟨L, hpdL, hunionL, _, hendL, hlenL⟩ := hmerge_iter F_all hy_not_Fall
        -- Show edgeUnion L = G.edgeSet
        have hunion_G : edgeUnion L = G.edgeSet := by
          rw [hunionL]
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop, image_indHom_edgeSet_iff,
            SimpleGraph.mem_edgeSet]
          constructor
          · rintro (hB | ⟨x, _, hx⟩)
            · exact hB.1
            · exact hx.1
          · intro hab
            rcases adj_mem_blockSet_or_attachSet hG y hab with hB | ⟨x, hxB, hxy, ha, hb⟩
            · exact Or.inl ⟨hab, hB⟩
            · refine Or.inr ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hab, ha, hb⟩
        -- Vertex partition identity: |Bset| + ∑_{x ∈ F_all} (|attachSet x| - 1) = |V|
        have hcard_part :
            Fintype.card Bset + ∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1) =
              Fintype.card V := by
          let Bfin : Finset V := Finset.univ.filter (· ∈ Bset)
          let Afin : Bset → Finset V := fun x =>
            Finset.univ.filter (fun v => v ∈ attachSet G y x.1 ∧ v ≠ x.1)
          have hBcard : Fintype.card Bset = Bfin.card :=
            Fintype.card_of_subtype Bfin (by simp [Bfin])
          have hAcard : ∀ x : Bset, Fintype.card (attachSet G y x.1) - 1 = (Afin x).card := by
            intro x
            have h1 : Fintype.card (attachSet G y x.1) =
                (Finset.univ.filter (· ∈ attachSet G y x.1)).card :=
              Fintype.card_of_subtype _ (by simp)
            have h2 : Afin x = (Finset.univ.filter (· ∈ attachSet G y x.1)).erase x.1 := by
              ext v; simp [Afin, and_comm]
            have hmem : x.1 ∈ Finset.univ.filter (· ∈ attachSet G y x.1) := by
              simp [mem_attachSet_self]
            rw [h1, h2, Finset.card_erase_of_mem hmem]
          rw [hBcard, Finset.sum_congr rfl (fun x _ => hAcard x)]
          have hdisj_biU : (F_all : Set Bset).PairwiseDisjoint Afin := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v hv₁ hv₂
            simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
            have hne' : x₁.1 ≠ x₂.1 := fun h => hne (Subtype.ext h)
            exact Set.disjoint_left.mp (attachSet_disjoint_of_ne x₁.2 x₂.2 hne') hv₁.1 hv₂.1
          rw [← Finset.card_biUnion hdisj_biU]
          have hdisj_BA : Disjoint Bfin (F_all.biUnion Afin) := by
            rw [Finset.disjoint_left]
            intro v hvB hvA
            simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
            simp only [Finset.mem_biUnion, Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
            rcases hvA with ⟨x, _, hvAx, hvne⟩
            exact hvne (attachSet_inter_blockSet x.2 v hvB hvAx)
          rw [← Finset.card_union_of_disjoint hdisj_BA]
          have huniv : Bfin ∪ F_all.biUnion Afin = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Bfin, Finset.mem_biUnion, Afin, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases hvB : v ∈ Bset
            · exact Or.inl hvB
            · right
              obtain ⟨x, hxB, hxy, hvx⟩ := exists_attachSet_of_notMem hG y hvB
              refine ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hvx, fun h => hvB (h ▸ hxB)⟩
          rw [huniv, Finset.card_univ]
        -- Final arithmetic: handshaking on L_B + dist identity!
        have hhand_B : endCount L_B ⟨y, hyB⟩ + ∑ x ∈ F_all, endCount L_B x = 2 * L_B.length := by
          dsimp only [F_all]
          rw [Finset.add_sum_erase Finset.univ (fun x : Bset => endCount L_B x)
            (Finset.mem_univ (⟨y, hyB⟩ : Bset))]
          exact sum_endCount_eq_two_mul_length L_B
        have hdist_sum :
            (∑ x ∈ F_all, endCount L_B x) + (∑ x ∈ F_all, t x) =
              (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) +
              (∑ x ∈ F_all, 2 * min (endCount L_B x) (t x)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => nat_add_eq_dist_add_two_min (endCount L_B x) (t x)
        have hsum_split :
            (∑ x ∈ F_all, ((Fintype.card (attachSet G y x.1) - 1) + t x)) =
              (∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1)) + ∑ x ∈ F_all, t x :=
          Finset.sum_add_distrib
        have hey_L : endCount L y = endCount L_B ⟨y, hyB⟩ := hendL ⟨y, hyB⟩ hy_not_Fall
        change (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) + 1 ≤ Fintype.card Bset at hsumB
        change endCount L_B ⟨y, hyB⟩ + (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) ≤
          Fintype.card Bset + 1 at htotB
        refine ⟨L, ⟨hpdL, hunion_G⟩, ?_, ?_⟩
        · omega
        · omega
      · -- Case 1: y IS a cut-vertex of G!
        obtain ⟨S₁, S₂, hy₁, hy₂, hinter, hcover, hedges, hconn₁, hconn₂, hlt₁, hlt₂⟩ :=
          exists_cutVertex_split G hG hge3 y hy_conn
        classical
        have h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩ :=
          ih (Fintype.card S₁) (hcard ▸ hlt₁) (G.induce S₁) rfl hconn₁ ⟨y, hy₁⟩
        have h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩ :=
          ih (Fintype.card S₂) (hcard ▸ hlt₂) (G.induce S₂) rfl hconn₂ ⟨y, hy₂⟩
        exact pDagger_cutVertex G y S₁ S₂ hy₁ hy₂ hinter hcover hedges h₁ h₂
  intro V _ _ G hG y
  exact hMain (Fintype.card V) G rfl hG y

/-- **Complete Reduction of `Erdos583.erdos_583` to `PTree` on 2-Connected Graphs (`|V| ≥ 3`).** -/
private theorem erdos_583_of_pTree_twoConnected
    (hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B) :
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), G.Connected →
      ∃ D : Finset G.Subgraph,
        (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
        IsDecomposition G D ∧
        D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  intro V _ G hG
  classical
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_pTree_twoConnected hTwoConn G hG y)

/- === Brick: c5_block_ext.lean === -/

/-
# Erdős Problem 583 — Localized Block-Cut Tree Closure & Reduction to `|V| ≥ 4, n_even ≥ 2` Blocks (Coworker 5)

Builds cleanly on `C5BlockReduction`, `C6Api`, and `C6LovaszBase` with zero `sorry` and standard axioms:
1. **Localized Per-Graph Block-Cut Tree Closure (`pDagger_of_pTree_blocks_local` &
   `erdos_583_of_pTree_blocks_local`):** For a fixed connected graph `G`, if every maximal
   2-connected induced subgraph `G[S]` (`|S| ≥ 3`) satisfies `PTree`, then `∀ y, PDagger G y`
   and `G` satisfies Erdős 583.
2. **Unconditional Tree Corollary (`pDagger_of_isAcyclic` & `erdos_583_of_isAcyclic`):**
   Every finite connected acyclic graph has no 2-connected block of size `≥ 3`, hence satisfies
   `PDagger` and Erdős 583 unconditionally.
3. **`PTree` for All-Odd & At-Most-One-Even 2-Connected Blocks (`pTree_of_all_odd_decomp` &
   `pTree_of_at_most_one_even_decomp`) + `K₃` (`pTree_of_card_three`):**
   Any 2-connected block with `≤ 1` even-degree vertex and a Lovász `⌊n/2⌋` path-and-cycle
   decomposition satisfies `PTree` (via internal path splitting at the unique even vertex when
   `y ≠ w` and `t w = 2`).
4. **Combined Reduction (`erdos_583_of_pTree_twoConnected_two_even`):**
   Conditional on Lovász's 1968 theorem, reduces ALL of `Erdos583.erdos_583` to `PTree B`
   ONLY for 2-connected graphs `B : SimpleGraph (Fin k)` with `k ≥ 4` and at least `2`
   even-degree vertices!
-/




/- ## 1. Maximal 2-Connected Blocks (`IsTwoConnBlock`) & Localized Closure -/

/-- A subset `S : Finset V` is a maximal 2-connected block of `G` if `G[S]` is 2-connected
(`|S| ≥ 3`, connected, no cut-vertex) and no strictly larger `T ⊇ S` induces a 2-connected graph. -/
private def IsTwoConnBlock {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  IsTwoConnected (G.induce (S : Set V)) ∧
  ∀ T : Finset V, S ⊆ T → IsTwoConnected (G.induce (T : Set V)) → T = S

/-- Canonical graph isomorphism between `G[S]` and `(G[U])[S_sub]` when `S = S_sub.map Subtype.val`. -/
private def induceSubIso {V : Type*} (G : SimpleGraph V) (U : Set V) (S_sub : Finset U) :
    G.induce ((S_sub.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) ≃g
      (G.induce U).induce (S_sub : Set U) where
  toFun a :=
    ⟨⟨a.1, by
      have ha := a.2
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha
      rcases ha with ⟨u, _, heq⟩
      exact heq ▸ u.2⟩, by
      have ha := a.2
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe] at ha
      rcases ha with ⟨u, hu, heq⟩
      have hu' : (⟨a.1, heq ▸ u.2⟩ : U) = u := Subtype.ext heq.symm
      rw [Finset.mem_coe, hu']; exact hu⟩
  invFun b :=
    ⟨b.1.1, by
      simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Set.mem_image, Finset.mem_coe]
      exact ⟨b.1, b.2, rfl⟩⟩
  left_inv a := by ext; rfl
  right_inv b := by ext; rfl
  map_rel_iff' := by intro a b; rfl

private lemma isTwoConnected_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (hG : IsTwoConnected G) :
    IsTwoConnected G' := by
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact hG.1,
    hG.2.1.map e.toHom e.surjective, ?_⟩
  intro w
  have hconn := hG.2.2 (e.symm w)
  let f : G.induce ({e.symm w}ᶜ : Set V) →g G'.induce ({w}ᶜ : Set W) :=
    { toFun := fun a => ⟨e a.1, fun h => a.2 (by simpa using congrArg e.symm h)⟩
      map_rel' := fun h => e.map_rel_iff.mpr h }
  have hsurj : Function.Surjective f := by
    intro b
    refine ⟨⟨e.symm b.1, fun h => b.2 (by simpa using congrArg e h)⟩, ?_⟩
    exact Subtype.ext (e.apply_symm_apply b.1)
  exact hconn.map f hsurj

/-- No walk in `G` avoiding `z` can escape a set `U` whose only boundary vertex is `z`. -/
private lemma mem_of_walk_avoid_bdry {V : Type*} {G : SimpleGraph V} {U : Set V} {z : V}
    (hbdry : ∀ u ∈ U, u ≠ z → ∀ v, G.Adj u v → v ∈ U)
    {a b : V} (w : G.Walk a b) (ha : a ∈ U) (hz : z ∉ w.support) :
    b ∈ U := by
  induction w with
  | nil => exact ha
  | @cons u v _ hadj rest ih =>
    have huz : u ≠ z := fun h => hz (by simp [Walk.support_cons, h])
    have hvU : v ∈ U := hbdry u ha huz v hadj
    have hz_rest : z ∉ rest.support := fun h => hz (by simp [Walk.support_cons, h])
    exact ih hvU hz_rest

/-- If `U` is a cut-separated subset of `G` with single boundary vertex `z ∈ U`, then every
maximal 2-connected block of `G[U]` maps to a maximal 2-connected block of `G`. -/
private lemma isTwoConnBlock_of_sub {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Set V} {z : V}
    (hzU : z ∈ U) (hbdry : ∀ u ∈ U, u ≠ z → ∀ v, G.Adj u v → v ∈ U)
    {S_sub : Finset U} (hblk : IsTwoConnBlock (G.induce U) S_sub) :
    IsTwoConnBlock G (S_sub.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let S : Finset V := S_sub.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS_2c : IsTwoConnected (G.induce (S : Set V)) :=
    isTwoConnected_of_iso (induceSubIso G U S_sub).symm hblk.1
  refine ⟨hS_2c, ?_⟩
  intro T hST hT_2c
  -- Step 1: Every w ∈ T must lie in U!
  have hT_sub_U : ∀ w ∈ T, w ∈ U := by
    intro w hwT
    by_cases hwz : w = z
    · exact hwz ▸ hzU
    have hcardS_eq : Fintype.card (S : Set V) = S.card :=
      Fintype.card_of_subtype S (fun _ => Iff.rfl)
    have h1 : 1 < Fintype.card (S : Set V) := by have := hS_2c.1; omega
    have ha_ex : ∃ a : V, a ∈ S ∧ a ≠ z := by
      obtain ⟨a₁, a₂, hne⟩ := Fintype.one_lt_card_iff.mp h1
      by_cases h1z : a₁.1 = z
      · exact ⟨a₂.1, a₂.2, fun h2z => hne (Subtype.ext (h1z.trans h2z.symm))⟩
      · exact ⟨a₁.1, a₁.2, h1z⟩
    rcases ha_ex with ⟨a, haS, haz⟩
    have haT : a ∈ T := hST haS
    have haU : a ∈ U := by
      simp only [S, Finset.mem_map, Function.Embedding.coeFn_mk] at haS
      rcases haS with ⟨u, _, rfl⟩
      exact u.2
    -- Find a walk in G from a to w avoiding z!
    by_cases hzT : z ∈ T
    · have hconn_del := hT_2c.2.2 ⟨z, hzT⟩
      have ha_ne : (⟨a, haT⟩ : (T : Set V)) ≠ ⟨z, hzT⟩ := fun h => haz (congrArg Subtype.val h)
      have hw_ne : (⟨w, hwT⟩ : (T : Set V)) ≠ ⟨z, hzT⟩ := fun h => hwz (congrArg Subtype.val h)
      obtain ⟨p⟩ := hconn_del ⟨⟨a, haT⟩, ha_ne⟩ ⟨⟨w, hwT⟩, hw_ne⟩
      let f : (G.induce (T : Set V)).induce ({(⟨z, hzT⟩ : (T : Set V))}ᶜ : Set (T : Set V)) →g G :=
        { toFun := fun x => x.1.1
          map_rel' := fun h => h }
      let pG := p.map f
      have hz_not : z ∉ pG.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, _, hxz⟩
        exact x.2 (Subtype.ext hxz)
      exact mem_of_walk_avoid_bdry hbdry pG haU hz_not
    · obtain ⟨p⟩ := hT_2c.2.1 ⟨a, haT⟩ ⟨w, hwT⟩
      let pG := p.map (indHom G (T : Set V))
      have hz_not : z ∉ pG.support := by
        intro hmem
        rw [Walk.support_map, List.mem_map] at hmem
        rcases hmem with ⟨x, _, hxz⟩
        exact hzT (hxz ▸ x.2)
      exact mem_of_walk_avoid_bdry hbdry pG haU hz_not
  -- Step 2: Lift T to T_sub : Finset U and apply maximality of S_sub!
  let embT : {x // x ∈ T} ↪ U :=
    ⟨fun x => ⟨x.1, hT_sub_U x.1 x.2⟩,
      fun x y h => Subtype.ext (congrArg (Subtype.val : U → V) h)⟩
  let T_sub : Finset U := T.attach.map embT
  have hT_eq_map : T_sub.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
    ext v
    simp only [T_sub, embT, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk, true_and]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
    · intro hv; exact ⟨⟨v, hT_sub_U v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
  have hS_sub_T : S_sub ⊆ T_sub := by
    intro u hu
    have huT : u.1 ∈ T := hST (Finset.mem_map.mpr ⟨u, hu, rfl⟩)
    simp only [T_sub, embT, Finset.mem_map, Finset.mem_attach, true_and]
    exact ⟨⟨u.1, huT⟩, Subtype.ext rfl⟩
  have hT_sub_2c : IsTwoConnected ((G.induce U).induce (T_sub : Set U)) := by
    have hT_2c' : IsTwoConnected (G.induce ((T_sub.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)) := by
      rwa [hT_eq_map]
    exact isTwoConnected_of_iso (induceSubIso G U T_sub) hT_2c'
  have hEq_sub : T_sub = S_sub := hblk.2 T_sub hS_sub_T hT_sub_2c
  rw [← hT_eq_map, hEq_sub]

/-- When `y` is not a cut-vertex of `G` and `|blockSet G y| ≥ 3`, `blockSet G y` is a maximal
2-connected block of `G`. -/
private lemma isTwoConnBlock_blockSet {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (y : V)
    (hy_not_cut : (G.induce ({y}ᶜ : Set V)).Connected)
    (S_B : Finset V) (hSB : ∀ v, v ∈ S_B ↔ v ∈ blockSet G y)
    (hcard : 3 ≤ S_B.card) :
    IsTwoConnBlock G S_B := by
  classical
  have hcoe : (S_B : Set V) = blockSet G y := by ext v; exact hSB v
  have h2c : IsTwoConnected (G.induce (S_B : Set V)) := by
    have hcard' : 3 ≤ Fintype.card (blockSet G y) := by
      rwa [Fintype.card_of_subtype S_B hSB]
    have h2c_B : IsTwoConnected (G.induce (blockSet G y)) :=
      isTwoConnected_induce_blockSet hG y hy_not_cut hcard'
    let iso : G.induce (blockSet G y) ≃g G.induce (S_B : Set V) :=
      { toFun := fun a => ⟨a.1, (hSB a.1).mpr a.2⟩
        invFun := fun b => ⟨b.1, (hSB b.1).mp b.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := fun {_ _} => Iff.rfl }
    exact isTwoConnected_of_iso iso h2c_B
  refine ⟨h2c, ?_⟩
  intro T hST hT_2c
  apply Finset.Subset.antisymm _ hST
  intro w hwT
  rw [hSB]
  intro c _ hwc hyc
  have hyT : y ∈ T := hST ((hSB y).mpr (mem_blockSet_self G y))
  by_cases hcT : c ∈ T
  · have hconn_del := hT_2c.2.2 ⟨c, hcT⟩
    have hw_ne : (⟨w, hwT⟩ : (T : Set V)) ≠ ⟨c, hcT⟩ := fun h => hwc (congrArg Subtype.val h)
    have hy_ne : (⟨y, hyT⟩ : (T : Set V)) ≠ ⟨c, hcT⟩ := fun h => hyc (congrArg Subtype.val h)
    obtain ⟨p⟩ := hconn_del ⟨⟨w, hwT⟩, hw_ne⟩ ⟨⟨y, hyT⟩, hy_ne⟩
    let f : (G.induce (T : Set V)).induce ({(⟨c, hcT⟩ : (T : Set V))}ᶜ : Set (T : Set V)) →g
        G.induce ({c}ᶜ : Set V) :=
      { toFun := fun x => ⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩
        map_rel' := fun h => h }
    exact ⟨p.map f⟩
  · obtain ⟨p⟩ := hT_2c.2.1 ⟨w, hwT⟩ ⟨y, hyT⟩
    let f : G.induce (T : Set V) →g G.induce ({c}ᶜ : Set V) :=
      { toFun := fun x => ⟨x.1, fun h => hcT (h ▸ x.2)⟩
        map_rel' := fun h => h }
    exact ⟨p.map f⟩

/-- **Localized Per-Graph Block-Cut Tree Closure (`pDagger_of_pTree_blocks_local`):**
For a fixed connected graph `G`, if every maximal 2-connected block `G[S]` (`|S| ≥ 3`) satisfies
`PTree`, then `PDagger G y` holds for EVERY `y ∈ V(G)`. -/
private theorem pDagger_of_pTree_blocks_local.{u} :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.Connected →
      (∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) →
      ∀ y : V, PDagger G y := by
  have hMain : ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected →
      (∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) →
      ∀ y : V, PDagger G y := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G hcard hG hBlocks y
      by_cases h1 : n ≤ 1
      · have hn1 : Fintype.card V = 1 := by
          have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.nonempty
          omega
        exact pDagger_of_card_one G hn1 y
      by_cases h2 : n = 2
      · have hn2 : Fintype.card V = 2 := by omega
        exact pDagger_of_pTree (pTree_of_card_two G hn2 hG) y
      have hge3 : 3 ≤ Fintype.card V := by omega
      by_cases hy_conn : (G.induce ({y}ᶜ : Set V)).Connected
      · -- Case 2: y is not a cut-vertex; extract unique block B = G[blockSet G y]
        classical
        let Bset : Set V := blockSet G y
        have hyB : y ∈ Bset := mem_blockSet_self G y
        have hB_conn : (G.induce Bset).Connected := connected_induce_blockSet hG y
        have hB_ge2 : 2 ≤ Fintype.card Bset := two_le_card_blockSet hG (by omega) y
        have hB_PTree : PTree (G.induce Bset) := by
          by_cases hB2 : Fintype.card Bset = 2
          · exact pTree_of_card_two (G.induce Bset) hB2 hB_conn
          · have hB3 : 3 ≤ Fintype.card Bset := by omega
            let S_B : Finset V := Finset.univ.filter (fun v => v ∈ Bset)
            have hSB_iff : ∀ v : V, v ∈ S_B ↔ v ∈ blockSet G y := fun v => by simp [S_B, Bset]
            have hSB_card : 3 ≤ S_B.card := by
              rwa [← Fintype.card_of_subtype S_B hSB_iff]
            have hSB_blk : IsTwoConnBlock G S_B :=
              isTwoConnBlock_blockSet hG y hy_conn S_B hSB_iff hSB_card
            have hSB_PTree : PTree (G.induce (S_B : Set V)) := hBlocks S_B hSB_blk
            let iso : G.induce Bset ≃g G.induce (S_B : Set V) :=
              { toFun := fun a => ⟨a.1, by simp [S_B, a.2]⟩
                invFun := fun b => ⟨b.1, by have hb := b.2; simp [S_B] at hb; exact hb⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl
                map_rel_iff' := fun {_ _} => Iff.rfl }
            exact pTree_of_iso iso hSB_PTree
        -- Apply strong IH to every attached child subgraph attachSet G y x (x ≠ y)
        have hchild : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            PDagger (G.induce (attachSet G y x.1)) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy
          have hne : x.1 ≠ y := fun h => hxy (Subtype.ext h)
          have hlt : Fintype.card (attachSet G y x.1) < n := by
            rw [← hcard]; exact card_attachSet_lt hne
          have hbdry : ∀ u ∈ attachSet G y x.1, u ≠ x.1 → ∀ v, G.Adj u v → v ∈ attachSet G y x.1 := by
            intro u hu hux v huv
            rcases Set.mem_insert_iff.mp hu with rfl | ⟨huNotB, w₀, hw₀, hadj₀, hr₀⟩
            · exact absurd rfl hux
            · by_cases hvB : v ∈ blockSet G y
              · have hu_in_v : u ∈ attachSet G y v :=
                  Set.mem_insert_of_mem v ⟨huNotB, u, huNotB, huv, Reachable.refl _⟩
                have hvx : v = x.1 := attachSet_unique hvB x.2 huNotB hu_in_v hu
                exact hvx ▸ mem_attachSet_self G y x.1
              · have hvu_out : (G.induce ((blockSet G y)ᶜ : Set V)).Adj ⟨v, hvB⟩ ⟨u, huNotB⟩ :=
                  huv.symm
                exact Set.mem_insert_of_mem x.1
                  ⟨hvB, w₀, hw₀, hadj₀, (Adj.reachable hvu_out).trans hr₀⟩
          have hBlocks_x : ∀ S_sub : Finset (attachSet G y x.1),
              IsTwoConnBlock (G.induce (attachSet G y x.1)) S_sub →
              PTree ((G.induce (attachSet G y x.1)).induce (S_sub : Set (attachSet G y x.1))) := by
            intro S_sub hblk_sub
            have hblk := isTwoConnBlock_of_sub (mem_attachSet_self G y x.1) hbdry hblk_sub
            exact pTree_of_iso (induceSubIso G (attachSet G y x.1) S_sub).symm (hBlocks _ hblk)
          exact ih (Fintype.card (attachSet G y x.1)) hlt (G.induce (attachSet G y x.1)) rfl
            (connected_induce_attachSet y x.1) hBlocks_x ⟨x.1, mem_attachSet_self G y x.1⟩
        -- Identical demand-matching merge as Theorem B!
        let L_of : ∀ x : Bset, x ≠ ⟨y, hyB⟩ →
            List (PathPiece (G.induce (attachSet G y x.1))) :=
          fun x hxy => (hchild x hxy).choose
        have hL_spec : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            IsPathListDecomp (G.induce (attachSet G y x.1)) (L_of x hxy) ∧
            2 * (L_of x hxy).length ≤ Fintype.card (attachSet G y x.1) + 1 ∧
            2 * (L_of x hxy).length + 1 ≤
              Fintype.card (attachSet G y x.1) +
              endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
          fun x hxy => (hchild x hxy).choose_spec
        let t : Bset → ℕ := fun x =>
          if hxy : x = ⟨y, hyB⟩ then 0
          else
            let len := (L_of x hxy).length
            let sz := Fintype.card (attachSet G y x.1)
            if 2 * len + 1 ≤ sz then 0
            else if 2 * len = sz then 1
            else 2
        have ht_le2 : ∀ x : Bset, x ≠ ⟨y, hyB⟩ → t x ≤ 2 := by
          intro x hxy; dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        have ht_len : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            2 * (L_of x hxy).length + 1 ≤ Fintype.card (attachSet G y x.1) + t x := by
          intro x hxy; have hspec := (hL_spec x hxy).2.1
          dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        have ht_end : ∀ (x : Bset) (hxy : x ≠ ⟨y, hyB⟩),
            t x ≤ endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ := by
          intro x hxy; have h1 := (hL_spec x hxy).2.1; have h2 := (hL_spec x hxy).2.2
          dsimp only [t]; rw [dif_neg hxy]; split_ifs <;> omega
        obtain ⟨L_B, hdecB, hsumB, htotB⟩ := hB_PTree ⟨y, hyB⟩ t ht_le2
        let M_B := L_B.map (PathPiece.map (indHom G Bset) (indHom_injective G Bset))
        let M_of : ∀ (x : Bset), x ≠ ⟨y, hyB⟩ → List (PathPiece G) :=
          fun x hxy =>
            (L_of x hxy).map
              (PathPiece.map (indHom G (attachSet G y x.1)) (indHom_injective G (attachSet G y x.1)))
        have hmerge_iter : ∀ F : Finset Bset, ⟨y, hyB⟩ ∉ F →
            ∃ L : List (PathPiece G),
              PairwiseEdgeDisj L ∧
              edgeUnion L =
                Sym2.map (indHom G Bset) '' (G.induce Bset).edgeSet ∪
                ⋃ x ∈ F, Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet ∧
              (∀ P ∈ L, ∀ v ∈ P.walk.support, v ∈ Bset ∪ ⋃ x ∈ F, attachSet G y x.1) ∧
              (∀ z : Bset, z ∉ F → endCount L z.1 = endCount L_B z) ∧
              2 * L.length + (∑ x ∈ F, 2 * min (endCount L_B x) (t x)) ≤
                2 * L_B.length +
                ∑ x ∈ F, ((Fintype.card (attachSet G y x.1) - 1) + t x) := by
          intro F
          induction F using Finset.induction_on with
          | empty =>
            intro _
            refine ⟨M_B, hdecB.1.map _ _, by rw [edgeUnion_map, hdecB.2]; simp, ?_, ?_, by simp [M_B]⟩
            · intro P hP v hv
              rcases List.mem_map.mp hP with ⟨P₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩; exact Or.inl u.2
            · intro z _; exact endCount_map_apply (indHom G Bset) (indHom_injective G Bset) L_B z
          | @insert x F hxF ih =>
            intro hy_not
            have hxy : x ≠ ⟨y, hyB⟩ := fun h => hy_not (h ▸ Finset.mem_insert_self x F)
            have hy_notF : ⟨y, hyB⟩ ∉ F := fun h => hy_not (Finset.mem_insert_of_mem h)
            obtain ⟨L₀, hpd₀, hunion₀, hsupp₀, hend₀, hlen₀⟩ := ih hy_notF
            let Mx := M_of x hxy
            have hpdx : PairwiseEdgeDisj Mx := (hL_spec x hxy).1.1.map _ _
            have hunionx : edgeUnion Mx =
                Sym2.map (indHom G (attachSet G y x.1)) ''
                  (G.induce (attachSet G y x.1)).edgeSet := by
              rw [edgeUnion_map, (hL_spec x hxy).1.2]
            have hsuppx : ∀ Q ∈ Mx, ∀ v ∈ Q.walk.support, v ∈ attachSet G y x.1 := by
              intro Q hQ v hv
              rcases List.mem_map.mp hQ with ⟨Q₀, _, rfl⟩
              rw [PathPiece.map_support, List.mem_map] at hv
              rcases hv with ⟨u, _, rfl⟩; exact u.2
            let S₁ : Set V := Bset ∪ ⋃ z ∈ F, attachSet G y z.1
            let S₂ : Set V := attachSet G y x.1
            have hinter : ∀ v, v ∈ S₁ → v ∈ S₂ → v = x.1 := by
              intro v hv₁ hv₂
              rcases hv₁ with hvB | hvF
              · exact attachSet_inter_blockSet x.2 v hvB hv₂
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact absurd hv₂ (Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hvz)
            have hdisj : Disjoint (edgeUnion L₀) (edgeUnion Mx) := by
              rw [hunion₀, hunionx, Set.disjoint_left]
              intro e he₁ he₂
              induction e using Sym2.ind with | _ a b =>
              rw [image_indHom_edgeSet_iff] at he₂
              rcases he₁ with heB | heF
              · rw [image_indHom_edgeSet_iff] at heB
                exact he₂.1.ne ((attachSet_inter_blockSet x.2 a heB.2.1 he₂.2.1).trans
                  (attachSet_inter_blockSet x.2 b heB.2.2 he₂.2.2).symm)
              · simp only [Set.mem_iUnion, exists_prop] at heF
                rcases heF with ⟨z, hzF, hez⟩
                rw [image_indHom_edgeSet_iff] at hez
                have hzx : z.1 ≠ x.1 := fun h => hxF (by rwa [Subtype.ext h] at hzF)
                exact Set.disjoint_left.mp (attachSet_disjoint_of_ne z.2 x.2 hzx) hez.2.1 he₂.2.1
            have heL₀_x : endCount L₀ x.1 = endCount L_B x := hend₀ x hxF
            have heMx_x : endCount Mx x.1 =
                endCount (L_of x hxy) ⟨x.1, mem_attachSet_self G y x.1⟩ :=
              endCount_map_apply (indHom G (attachSet G y x.1))
                (indHom_injective G (attachSet G y x.1)) (L_of x hxy)
                ⟨x.1, mem_attachSet_self G y x.1⟩
            let m := min (endCount L_B x) (t x)
            have hm₁ : m ≤ endCount L₀ x.1 := by rw [heL₀_x]; exact min_le_left _ _
            have hm₂ : m ≤ endCount Mx x.1 := by
              rw [heMx_x]; exact le_trans (min_le_right _ _) (ht_end x hxy)
            obtain ⟨L₁, hpd₁, hunion₁, hsupp₁, hlen₁, _, hendv₁⟩ :=
              exists_merge_at x.1 S₁ S₂ hinter L₀ Mx hpd₀ hpdx hdisj hsupp₀ hsuppx m hm₁ hm₂
            refine ⟨L₁, hpd₁, ?_, ?_, ?_, ?_⟩
            · rw [hunion₁, hunion₀, hunionx]
              ext e
              simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, exists_prop]
              constructor
              · rintro ((hB | ⟨z, hzF, hz⟩) | hx_e)
                · exact Or.inl hB
                · exact Or.inr ⟨z, Or.inr hzF, hz⟩
                · exact Or.inr ⟨x, Or.inl rfl, hx_e⟩
              · rintro (hB | ⟨z, rfl | hzF, hz⟩)
                · exact Or.inl (Or.inl hB)
                · exact Or.inr hz
                · exact Or.inl (Or.inr ⟨z, hzF, hz⟩)
            · intro P hP v hv
              rcases hsupp₁ P hP v hv with (hvB | hvF) | hvx
              · exact Or.inl hvB
              · simp only [Set.mem_iUnion, exists_prop] at hvF
                rcases hvF with ⟨z, hzF, hvz⟩
                exact Or.inr (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_of_mem hzF, hvz⟩)
              · exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_insert_self x F, hvx⟩)
            · intro z hz_not
              have hzx : z.1 ≠ x.1 := fun h => hz_not (Subtype.ext h ▸ Finset.mem_insert_self x F)
              have hz_notF : z ∉ F := fun h => hz_not (Finset.mem_insert_of_mem h)
              rw [hendv₁ z.1 hzx, hend₀ z hz_notF]
              have hz_not_range : z.1 ∉ Set.range (indHom G (attachSet G y x.1)) := by
                rintro ⟨u, hu⟩
                exact hzx (attachSet_inter_blockSet x.2 z.1 z.2 (hu ▸ u.2))
              have h0 : endCount Mx z.1 = 0 := endCount_map_of_notMem_range _ _ _ hz_not_range
              omega
            · rw [Finset.sum_insert hxF, Finset.sum_insert hxF]
              have hMx_len : Mx.length = (L_of x hxy).length := List.length_map _
              have hsz_pos : 1 ≤ Fintype.card (attachSet G y x.1) :=
                Fintype.card_pos_iff.mpr ⟨⟨x.1, mem_attachSet_self G y x.1⟩⟩
              have htx_len := ht_len x hxy
              omega
        let F_all : Finset Bset := Finset.univ.erase ⟨y, hyB⟩
        have hy_not_Fall : ⟨y, hyB⟩ ∉ F_all := Finset.notMem_erase _ _
        obtain ⟨L, hpdL, hunionL, _, hendL, hlenL⟩ := hmerge_iter F_all hy_not_Fall
        have hunion_G : edgeUnion L = G.edgeSet := by
          rw [hunionL]
          ext e
          induction e using Sym2.ind with | _ a b =>
          simp only [Set.mem_union, Set.mem_iUnion, exists_prop, image_indHom_edgeSet_iff,
            SimpleGraph.mem_edgeSet]
          constructor
          · rintro (hB | ⟨x, _, hx⟩)
            · exact hB.1
            · exact hx.1
          · intro hab
            rcases adj_mem_blockSet_or_attachSet hG y hab with hB | ⟨x, hxB, hxy, ha, hb⟩
            · exact Or.inl ⟨hab, hB⟩
            · refine Or.inr ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hab, ha, hb⟩
        have hcard_part :
            Fintype.card Bset + ∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1) =
              Fintype.card V := by
          let Bfin : Finset V := Finset.univ.filter (· ∈ Bset)
          let Afin : Bset → Finset V := fun x =>
            Finset.univ.filter (fun v => v ∈ attachSet G y x.1 ∧ v ≠ x.1)
          have hBcard : Fintype.card Bset = Bfin.card :=
            Fintype.card_of_subtype Bfin (by simp [Bfin])
          have hAcard : ∀ x : Bset, Fintype.card (attachSet G y x.1) - 1 = (Afin x).card := by
            intro x
            have h1 : Fintype.card (attachSet G y x.1) =
                (Finset.univ.filter (· ∈ attachSet G y x.1)).card :=
              Fintype.card_of_subtype _ (by simp)
            have h2 : Afin x = (Finset.univ.filter (· ∈ attachSet G y x.1)).erase x.1 := by
              ext v; simp [Afin, and_comm]
            rw [h1, h2, Finset.card_erase_of_mem (by simp [mem_attachSet_self])]
          rw [hBcard, Finset.sum_congr rfl (fun x _ => hAcard x)]
          have hdisj_biU : (F_all : Set Bset).PairwiseDisjoint Afin := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro v hv₁ hv₂
            simp only [Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
            exact Set.disjoint_left.mp
              (attachSet_disjoint_of_ne x₁.2 x₂.2 (fun h => hne (Subtype.ext h))) hv₁.1 hv₂.1
          rw [← Finset.card_biUnion hdisj_biU]
          have hdisj_BA : Disjoint Bfin (F_all.biUnion Afin) := by
            rw [Finset.disjoint_left]
            intro v hvB hvA
            simp only [Bfin, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
            simp only [Finset.mem_biUnion, Afin, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
            rcases hvA with ⟨x, _, hvAx, hvne⟩
            exact hvne (attachSet_inter_blockSet x.2 v hvB hvAx)
          rw [← Finset.card_union_of_disjoint hdisj_BA]
          have huniv : Bfin ∪ F_all.biUnion Afin = Finset.univ := by
            ext v
            simp only [Finset.mem_union, Bfin, Finset.mem_biUnion, Afin, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases hvB : v ∈ Bset
            · exact Or.inl hvB
            · right
              obtain ⟨x, hxB, hxy, hvx⟩ := exists_attachSet_of_notMem hG y hvB
              refine ⟨⟨x, hxB⟩, Finset.mem_erase.mpr ⟨fun h => hxy (congrArg Subtype.val h),
                Finset.mem_univ _⟩, hvx, fun h => hvB (h ▸ hxB)⟩
          rw [huniv, Finset.card_univ]
        have hhand_B : endCount L_B ⟨y, hyB⟩ + ∑ x ∈ F_all, endCount L_B x = 2 * L_B.length := by
          dsimp only [F_all]
          rw [Finset.add_sum_erase Finset.univ (fun x : Bset => endCount L_B x)
            (Finset.mem_univ (⟨y, hyB⟩ : Bset))]
          exact sum_endCount_eq_two_mul_length L_B
        have hdist_sum :
            (∑ x ∈ F_all, endCount L_B x) + (∑ x ∈ F_all, t x) =
              (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) +
              (∑ x ∈ F_all, 2 * min (endCount L_B x) (t x)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun x _ => nat_add_eq_dist_add_two_min (endCount L_B x) (t x)
        have hsum_split :
            (∑ x ∈ F_all, ((Fintype.card (attachSet G y x.1) - 1) + t x)) =
              (∑ x ∈ F_all, (Fintype.card (attachSet G y x.1) - 1)) + ∑ x ∈ F_all, t x :=
          Finset.sum_add_distrib
        have hey_L : endCount L y = endCount L_B ⟨y, hyB⟩ := hendL ⟨y, hyB⟩ hy_not_Fall
        change (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) + 1 ≤ Fintype.card Bset at hsumB
        change endCount L_B ⟨y, hyB⟩ + (∑ x ∈ F_all, Nat.dist (endCount L_B x) (t x)) ≤
          Fintype.card Bset + 1 at htotB
        refine ⟨L, ⟨hpdL, hunion_G⟩, ?_, ?_⟩ <;> omega
      · -- Case 1: y is a cut-vertex of G!
        obtain ⟨S₁, S₂, hy₁, hy₂, hinter, hcover, hedges, hconn₁, hconn₂, hlt₁, hlt₂⟩ :=
          exists_cutVertex_split G hG hge3 y hy_conn
        classical
        have hbdry₁ : ∀ u ∈ S₁, u ≠ y → ∀ v, G.Adj u v → v ∈ S₁ := by
          intro u hu huy v huv
          rcases hedges u v huv with ⟨_, hv₁⟩ | ⟨hu₂, _⟩
          · exact hv₁
          · exact absurd (hinter u hu hu₂) huy
        have hbdry₂ : ∀ u ∈ S₂, u ≠ y → ∀ v, G.Adj u v → v ∈ S₂ := by
          intro u hu huy v huv
          rcases hedges u v huv with ⟨hu₁, _⟩ | ⟨_, hv₂⟩
          · exact absurd (hinter u hu₁ hu) huy
          · exact hv₂
        have hBlocks₁ : ∀ S_sub : Finset S₁, IsTwoConnBlock (G.induce S₁) S_sub →
            PTree ((G.induce S₁).induce (S_sub : Set S₁)) := fun S_sub hblk =>
          pTree_of_iso (induceSubIso G S₁ S_sub).symm
            (hBlocks _ (isTwoConnBlock_of_sub hy₁ hbdry₁ hblk))
        have hBlocks₂ : ∀ S_sub : Finset S₂, IsTwoConnBlock (G.induce S₂) S_sub →
            PTree ((G.induce S₂).induce (S_sub : Set S₂)) := fun S_sub hblk =>
          pTree_of_iso (induceSubIso G S₂ S_sub).symm
            (hBlocks _ (isTwoConnBlock_of_sub hy₂ hbdry₂ hblk))
        have h₁ : PDagger (G.induce S₁) ⟨y, hy₁⟩ :=
          ih (Fintype.card S₁) (hcard ▸ hlt₁) (G.induce S₁) rfl hconn₁ hBlocks₁ ⟨y, hy₁⟩
        have h₂ : PDagger (G.induce S₂) ⟨y, hy₂⟩ :=
          ih (Fintype.card S₂) (hcard ▸ hlt₂) (G.induce S₂) rfl hconn₂ hBlocks₂ ⟨y, hy₂⟩
        exact pDagger_cutVertex G y S₁ S₂ hy₁ hy₂ hinter hcover hedges h₁ h₂
  intro V _ _ G hG hBlocks y
  exact hMain (Fintype.card V) G rfl hG hBlocks y

/-- Localized per-graph Erdős 583 closure: if every maximal 2-connected block of `G` satisfies
`PTree`, then `G` satisfies Gallai's path decomposition bound `≤ ⌈|V|/2⌉`. -/
private theorem erdos_583_of_pTree_blocks_local {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected)
    (hBlocks : ∀ S : Finset V, IsTwoConnBlock G S → PTree (G.induce (S : Set V))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_pTree_blocks_local G hG hBlocks y)

/- ## 2. Unconditional Tree Corollary (Every 2-Connected Graph Contains a Cycle!) -/

/-- Every 2-connected graph contains a simple cycle (and every vertex has degree ≥ 2). -/
private lemma not_isAcyclic_of_isTwoConnected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h2c : IsTwoConnected G) : ¬ G.IsAcyclic := by
  classical
  intro hacyc
  have hpos : 0 < Fintype.card V := by have := h2c.1; omega
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hpos
  -- Show a has at least two distinct neighbors b ≠ c!
  have hdeg2 : 2 ≤ (G.neighborFinset a).card := by
    by_contra hlt
    push Not at hlt
    have hcard_le1 : (G.neighborFinset a).card ≤ 1 := by omega
    by_cases h0 : (G.neighborFinset a).card = 0
    · -- a is isolated -> contradicts connected since |V| ≥ 3
      have h1 : 1 < Fintype.card V := by have := h2c.1; omega
      obtain ⟨u, hua⟩ := Fintype.exists_ne_of_one_lt_card h1 a
      obtain ⟨w⟩ := h2c.2.1 a u
      cases w with
      | nil => exact hua rfl
      | @cons _ b _ hadj _ =>
        have hb : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hadj
        have := Finset.card_pos.mpr ⟨b, hb⟩
        omega
    · have h1 : (G.neighborFinset a).card = 1 := by omega
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
      have hba : b ≠ a := by
        have hb : b ∈ G.neighborFinset a := by rw [hb_eq]; exact Finset.mem_singleton_self b
        exact ((mem_neighborFinset G a b).mp hb).ne.symm
      -- Pick a third vertex c ∉ {a, b} (since |V| ≥ 3)!
      have hc_ex : ∃ c : V, c ≠ a ∧ c ≠ b := by
        have hsub : (Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b)).card ≥ 1 := by
          have hpair : ({a, b} : Finset V).card ≤ 2 := Finset.card_le_two
          have huniv : Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b) =
              Finset.univ \ {a, b} := by ext v; simp
          rw [huniv, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          have := h2c.1
          omega
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun v : V => v ≠ a ∧ v ≠ b)).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact ⟨c, hc⟩
      rcases hc_ex with ⟨c, hca, hcb⟩
      -- Since G is 2-connected, G - b is connected, so a reaches c in G - b!
      obtain ⟨w⟩ := h2c.2.2 b ⟨a, hba.symm⟩ ⟨c, hcb⟩
      cases w with
      | nil => exact hca rfl
      | @cons _ d _ hadj _ =>
        have hd_nbr : d.1 ∈ G.neighborFinset a := (mem_neighborFinset G a d.1).mpr hadj
        rw [hb_eq, Finset.mem_singleton] at hd_nbr
        exact d.2 hd_nbr
  obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset a).card)
  have hab : G.Adj a b := (mem_neighborFinset G a b).mp hb
  have hac : G.Adj a c := (mem_neighborFinset G a c).mp hc
  -- Since G - a is connected, there is a simple path p from b to c in G - a!
  obtain ⟨w₀⟩ := h2c.2.2 a ⟨b, hab.ne.symm⟩ ⟨c, hac.ne.symm⟩
  let p := w₀.toPath
  let pG := p.1.map (indHom G ({a}ᶜ : Set V))
  have hpG_path : pG.IsPath := p.2.map (indHom_injective G ({a}ᶜ : Set V))
  have ha_not : a ∉ pG.support := by
    intro hmem
    rw [Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨x, _, hxa⟩
    exact x.2 hxa
  have hab' : G.Adj a (indHom G ({a}ᶜ : Set V) ⟨b, hab.ne.symm⟩) := hab
  have hca' : G.Adj (indHom G ({a}ᶜ : Set V) ⟨c, hac.ne.symm⟩) a := hac.symm
  have hcyc := (close_path_by_fresh_vertex pG hpG_path hbc ha_not hab' hca').1
  exact hacyc _ hcyc

/-- Every finite connected tree (acyclic connected graph) satisfies `PDagger G y` unconditionally. -/
private theorem pDagger_of_isAcyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.Connected) (hacyc : G.IsAcyclic) (y : V) :
    PDagger G y := by
  refine pDagger_of_pTree_blocks_local G hG (fun S hblk => ?_) y
  exfalso
  refine not_isAcyclic_of_isTwoConnected hblk.1 ?_
  intro u c hc
  exact hacyc (c.map (indHom G (S : Set V))) (hc.map (indHom_injective G (S : Set V)))

/-- Unconditional proof of Erdős 583 (Gallai's conjecture) for all trees via Theorem B! -/
private theorem erdos_583_of_isAcyclic {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hG : G.Connected) (hacyc : G.IsAcyclic) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  classical
  obtain ⟨y⟩ := hG.nonempty
  exact erdos_583_of_pDagger (pDagger_of_isAcyclic G hG hacyc y)

/- ## 3. `PTree` for All-Odd & At-Most-One-Even Blocks + `K₃` -/

/-- Bridge from a `Finset G.Subgraph` path decomposition to a `List (PathPiece G)` decomposition
of length `≤ D.card`. -/
private lemma pathListDecomp_of_finset {V : Type*} {G : SimpleGraph V}
    {D : Finset G.Subgraph}
    (hP : ∀ H ∈ D, Erdos583.IsPathSubgraph H)
    (hD : IsDecomposition G D) :
    ∃ L : List (PathPiece G), IsPathListDecomp G L ∧ L.length ≤ D.card := by
  classical
  let D' : Finset G.Subgraph := D.filter (fun H => H.edgeSet.Nonempty)
  have hpiece : ∀ H : {H // H ∈ D'}, ∃ P : PathPiece G, P.walk.toSubgraph = H.1 := by
    rintro ⟨H, hHD'⟩
    have hHD : H ∈ D := (Finset.mem_filter.mp hHD').1
    have hne_e : H.edgeSet.Nonempty := (Finset.mem_filter.mp hHD').2
    rcases hP H hHD with ⟨u, v, p, hp, hEq⟩
    have huv : u ≠ v := by
      intro heq; subst heq
      have hnil : p = Walk.nil := by
        cases p with
        | nil => rfl
        | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
      subst hnil
      rcases hne_e with ⟨e, he⟩
      rw [hEq] at he
      simp at he
    exact ⟨⟨u, v, p, hp, huv⟩, hEq.symm⟩
  let toP : {H // H ∈ D'} → PathPiece G := fun H => (hpiece H).choose
  have htoP : ∀ H : {H // H ∈ D'}, (toP H).walk.toSubgraph = H.1 :=
    fun H => (hpiece H).choose_spec
  let L : List (PathPiece G) := D'.attach.toList.map toP
  refine ⟨L, ⟨?_, ?_⟩, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_map]
    have hnd : D'.attach.toList.Nodup := Finset.nodup_toList _
    exact hnd.imp fun {H₁ H₂} hne => by
      rw [htoP H₁, htoP H₂]
      exact hD.1 (Finset.mem_filter.mp H₁.2).1 (Finset.mem_filter.mp H₂.2).1
        (fun h => hne (Subtype.ext h))
  · rw [← hD.2]
    ext e
    simp only [edgeUnion, L, Set.mem_iUnion, List.mem_map, Finset.mem_toList,
      Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨_, ⟨H, rfl⟩, he⟩
      rw [htoP H] at he
      exact ⟨H.1, (Finset.mem_filter.mp H.2).1, he⟩
    · rintro ⟨H, hHD, he⟩
      have hHD' : H ∈ D' := Finset.mem_filter.mpr ⟨hHD, ⟨e, he⟩⟩
      refine ⟨toP ⟨H, hHD'⟩, ⟨⟨H, hHD'⟩, rfl⟩, ?_⟩
      rwa [htoP ⟨H, hHD'⟩]
  · calc L.length = D'.attach.toList.length := List.length_map _
      _ = D'.attach.card := Finset.length_toList _
      _ = D'.card := Finset.card_attach
      _ ≤ D.card := Finset.card_filter_le _ _

/-- Every odd-degree vertex has `endCount L v ≥ 1` in any path-list decomposition `L`. -/
private lemma one_le_endCount_of_odd_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {L : List (PathPiece G)}
    (hL : IsPathListDecomp G L) {v : V} (hodd : Odd (G.degree v)) :
    1 ≤ endCount L v := by
  classical
  let D : Finset G.Subgraph := (L.map (fun P => P.walk.toSubgraph)).toFinset
  have hPC : ∀ H ∈ D, IsPathOrCycle H := by
    intro H hH
    simp only [D, List.mem_toFinset, List.mem_map] at hH
    rcases hH with ⟨P, _, rfl⟩
    exact Or.inl ⟨P.fst, P.snd, P.walk, P.isPath, rfl⟩
  have hD : IsDecomposition G D := by
    constructor
    · intro H₁ hH₁ H₂ hH₂ hne
      simp only [D, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hH₁ hH₂
      rcases hH₁ with ⟨P₁, hP₁, rfl⟩
      rcases hH₂ with ⟨P₂, hP₂, rfl⟩
      have hPne : P₁ ≠ P₂ := fun h => hne (by subst h; rfl)
      rcases List.mem_iff_getElem.mp hP₁ with ⟨i, hi, rfl⟩
      rcases List.mem_iff_getElem.mp hP₂ with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun h => hPne (by subst h; rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact List.pairwise_iff_getElem.mp hL.1 i j hi hj hlt
      · exact (List.pairwise_iff_getElem.mp hL.1 j i hj hi hgt).symm
    · rw [← hL.2]
      ext e
      simp only [D, edgeUnion, Set.mem_iUnion, List.mem_toFinset, List.mem_map, exists_prop]
      constructor
      · rintro ⟨_, ⟨P, hPL, rfl⟩, he⟩; exact ⟨P, hPL, he⟩
      · rintro ⟨P, hPL, he⟩; exact ⟨P.walk.toSubgraph, ⟨P, hPL, rfl⟩, he⟩
  obtain ⟨H, hHD, hv_deg1⟩ := mem_degOneVerts_of_odd_degree hPC hD hodd
  simp only [D, List.mem_toFinset, List.mem_map] at hHD
  rcases hHD with ⟨P, hPL, rfl⟩
  rw [degOneVerts_of_isPath_ne P.isPath P.ne_ends, Finset.mem_insert, Finset.mem_singleton] at hv_deg1
  have hpos : 0 < L.countP (fun Q => decide (v = Q.fst ∨ v = Q.snd)) :=
    List.countP_pos_iff.mpr ⟨P, hPL, by simpa using hv_deg1⟩
  exact hpos

/-- Splitting a path in `L` at an internal vertex `w` (`endCount L w = 0`, `w` incident to an edge
of `G`) produces a new path-list decomposition `L'` with `endCount L' w = 2` and
`endCount L' v = endCount L v` for all `v ≠ w`. -/
private lemma exists_split_at_internal {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : IsPathListDecomp G L)
    {w u : V} (hwu : G.Adj w u) (h0 : endCount L w = 0) :
    ∃ L' : List (PathPiece G),
      IsPathListDecomp G L' ∧
      endCount L' w = 2 ∧
      ∀ v, v ≠ w → endCount L' v = endCount L v := by
  have hmem_e : s(w, u) ∈ edgeUnion L := by rw [hL.2]; exact hwu
  simp only [edgeUnion, Set.mem_iUnion] at hmem_e
  rcases hmem_e with ⟨P₀, hP₀L, heP₀⟩
  have hpos : 0 < L.countP (fun P => decide (s(w, u) ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P₀, hP₀L, by simpa [Walk.mem_edges_toSubgraph] using heP₀⟩
  obtain ⟨P, L_rest, hpP, _, hPL, hpd_fn, hunion, _, hend⟩ := extract_piece L _ hpos
  obtain ⟨hpd_rest, hdisj_P⟩ := hpd_fn hL.1
  have hw_supp : w ∈ P.walk.support := by
    have he : s(w, u) ∈ P.walk.edges := by simpa using hpP
    exact Walk.fst_mem_support_of_mem_edges P.walk he
  have hw_not_ends : ¬ (w = P.fst ∨ w = P.snd) := by
    have h1 := hend w
    rw [h0] at h1
    intro h; simp [h] at h1; omega
  have hwf : P.fst ≠ w := fun h => hw_not_ends (Or.inl h.symm)
  have hws : w ≠ P.snd := fun h => hw_not_ends (Or.inr h)
  obtain ⟨hp1, hp2, hdisj12, hunion12⟩ := path_split_at_vertex P.walk P.isPath hw_supp
  let P₁ : PathPiece G := ⟨P.fst, w, P.walk.takeUntil w hw_supp, hp1, hwf⟩
  let P₂ : PathPiece G := ⟨w, P.snd, P.walk.dropUntil w hw_supp, hp2, hws⟩
  refine ⟨P₁ :: P₂ :: L_rest, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, hpd_rest⟩
    · intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact hdisj12
      · refine hdisj_P.mono ?_ ?_
        · rw [← hunion12]; exact Set.subset_union_left
        · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ', he⟩
    · intro Q hQ
      refine hdisj_P.mono ?_ ?_
      · rw [← hunion12]; exact Set.subset_union_right
      · intro e he; exact Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc, hunion12, ← hunion, hL.2]
  · rw [endCount_cons, endCount_cons]
    have hrest0 : endCount L_rest w = 0 := by
      have h1 := hend w; rw [h0] at h1; simp [hw_not_ends] at h1; exact h1.symm
    simp [P₁, P₂, hrest0]
  · intro v hvw
    rw [endCount_cons, endCount_cons, hend v]
    have h1 : (v = P₁.fst ∨ v = P₁.snd) ↔ v = P.fst := by
      simp [P₁, hvw]
    have h2 : (v = P₂.fst ∨ v = P₂.snd) ↔ v = P.snd := by
      simp [P₂, hvw]
    simp only [h1, h2]
    by_cases hvf : v = P.fst <;> by_cases hvs : v = P.snd
    · exact absurd (hvf.symm.trans hvs) P.ne_ends
    · simp [hvf, P.ne_ends]
    · simp [hvs, P.ne_ends.symm]
    · simp [hvf, hvs]

/-- **`PTree` for All-Odd-Degree Graphs with a `≤ n / 2` Path Decomposition:**
If every vertex of `B` has `endCount L v = 1`, then `PTree B` holds immediately. -/
private theorem pTree_of_all_odd_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : ∀ v : W, Odd (B.degree v))
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    PTree B := by
  have he1 : ∀ v : W, endCount L v = 1 := by
    have hge : ∀ v : W, 1 ≤ endCount L v := fun v => one_le_endCount_of_odd_degree hL (hodd v)
    have hsum_eq : ∑ v : W, endCount L v = Fintype.card W := by
      have h1 : Fintype.card W ≤ ∑ v : W, endCount L v := by
        calc Fintype.card W = ∑ _v : W, 1 := by simp
          _ ≤ ∑ v : W, endCount L v := Finset.sum_le_sum (fun v _ => hge v)
      have h2 : ∑ v : W, endCount L v = 2 * L.length := sum_endCount_eq_two_mul_length L
      omega
    intro v
    by_contra hne
    have hgt : 2 ≤ endCount L v := by have := hge v; omega
    have hsum_gt : Fintype.card W + 1 ≤ ∑ u : W, endCount L u := by
      rw [← Finset.add_sum_erase Finset.univ (fun u => endCount L u) (Finset.mem_univ v)]
      have hrest : Fintype.card W - 1 ≤ ∑ u ∈ Finset.univ.erase v, endCount L u := by
        calc Fintype.card W - 1
            = (Finset.univ.erase v).card := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
          _ = ∑ _u ∈ Finset.univ.erase v, 1 := by simp
          _ ≤ ∑ u ∈ Finset.univ.erase v, endCount L u :=
                Finset.sum_le_sum (fun u _ => hge u)
      have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    omega
  intro y t ht
  refine ⟨L, hL, ?_, ?_⟩
  · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
        Fintype.card W - 1 := by
      calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
          ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have htv : t v ≤ 2 := ht v hvy
              rw [he1 v]; unfold Nat.dist; omega
        _ = (Finset.univ.erase y).card := by simp
        _ = Fintype.card W - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega
  · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
        Fintype.card W - 1 := by
      calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
          ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
              refine Finset.sum_le_sum fun v hv => ?_
              have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
              have htv : t v ≤ 2 := ht v hvy
              rw [he1 v]; unfold Nat.dist; omega
        _ = (Finset.univ.erase y).card := by simp
        _ = Fintype.card W - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    rw [he1 y]
    have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
    omega

/-- **`PTree` for Connected Blocks with At Most 1 Even-Degree Vertex & a `≤ n / 2` Path Decomposition:**
Covers BOTH all-odd-degree blocks (`n` even) and blocks with a single even-degree vertex `w`
(`n` odd, connected, `n ≥ 2`). Uses internal path splitting at `w` when `y ≠ w` and `t w = 2`! -/
private theorem pTree_of_at_most_one_even_decomp {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) (hcard2 : 2 ≤ Fintype.card W)
    (hodd_many : Fintype.card W - 1 ≤ (oddVerts B).card)
    {L : List (PathPiece B)} (hL : IsPathListDecomp B L)
    (hlen : L.length ≤ Fintype.card W / 2) :
    PTree B := by
  have heven_u : Even (oddVerts B).card := even_card_oddVerts B
  have hge_odd : ∀ v ∈ oddVerts B, 1 ≤ endCount L v := by
    intro v hv
    exact one_le_endCount_of_odd_degree hL (Finset.mem_filter.mp hv).2
  have hu_ge : 2 * (Fintype.card W / 2) ≤ (oddVerts B).card := by
    rcases heven_u with ⟨k, hk⟩; omega
  have hsum_all : ∑ v : W, endCount L v = 2 * L.length := sum_endCount_eq_two_mul_length L
  have hsum_odd_le : ∑ v ∈ oddVerts B, endCount L v ≤ ∑ v : W, endCount L v :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_odd_ge : (oddVerts B).card ≤ ∑ v ∈ oddVerts B, endCount L v := by
    calc (oddVerts B).card = ∑ _v ∈ oddVerts B, 1 := by simp
      _ ≤ ∑ v ∈ oddVerts B, endCount L v := Finset.sum_le_sum hge_odd
  -- Exact endpoint counts: 1 on oddVerts B, 0 outside oddVerts B!
  have he_odd : ∀ v ∈ oddVerts B, endCount L v = 1 := by
    intro v hv
    by_contra hne
    have hgt : 2 ≤ endCount L v := by have := hge_odd v hv; omega
    have hsum_gt : (oddVerts B).card + 1 ≤ ∑ u ∈ oddVerts B, endCount L u := by
      rw [← Finset.add_sum_erase (oddVerts B) (fun u => endCount L u) hv]
      have hrest : (oddVerts B).card - 1 ≤ ∑ u ∈ (oddVerts B).erase v, endCount L u := by
        calc (oddVerts B).card - 1
            = ((oddVerts B).erase v).card := by rw [Finset.card_erase_of_mem hv]
          _ = ∑ _u ∈ (oddVerts B).erase v, 1 := by simp
          _ ≤ ∑ u ∈ (oddVerts B).erase v, endCount L u :=
                Finset.sum_le_sum (fun u hu => hge_odd u (Finset.mem_of_mem_erase hu))
      have hpos : 1 ≤ (oddVerts B).card := Finset.card_pos.mpr ⟨v, hv⟩
      omega
    omega
  have he_even : ∀ v : W, v ∉ oddVerts B → endCount L v = 0 := by
    intro v hv
    have hsplit : ∑ u : W, endCount L u =
        (∑ u ∈ oddVerts B, endCount L u) + (∑ u ∈ Finset.univ \ oddVerts B, endCount L u) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    have hzero : ∑ u ∈ Finset.univ \ oddVerts B, endCount L u = 0 := by omega
    have hmem : v ∈ Finset.univ \ oddVerts B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
    exact (Finset.sum_eq_zero_iff.mp hzero) v hmem
  -- Now prove PTree B!
  intro y t ht
  by_cases hall_odd : (oddVerts B).card = Fintype.card W
  · have hodd_all : ∀ v : W, Odd (B.degree v) := by
      intro v
      have heq : oddVerts B = Finset.univ :=
        Finset.eq_univ_of_card (oddVerts B) hall_odd
      have : v ∈ oddVerts B := by rw [heq]; exact Finset.mem_univ v
      exact (Finset.mem_filter.mp this).2
    exact pTree_of_all_odd_decomp B hodd_all hL hlen y t ht
  · -- Exactly one even-degree vertex w!
    have hcompl_card : (Finset.univ \ oddVerts B).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hw_not_odd : w ∉ oddVerts B := by
      have : w ∈ Finset.univ \ oddVerts B := by rw [hw_eq]; exact Finset.mem_singleton_self w
      exact (Finset.mem_sdiff.mp this).2
    have hne_w_odd : ∀ v : W, v ≠ w → v ∈ oddVerts B := by
      intro v hvw
      by_contra hnot
      have : v ∈ Finset.univ \ oddVerts B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hnot⟩
      rw [hw_eq, Finset.mem_singleton] at this
      exact hvw this
    by_cases hcase : y = w ∨ t w ≤ 1
    · -- Use L directly!
      refine ⟨L, hL, ?_, ?_⟩
      · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hvw : v = w
                  · subst hvw
                    have htw1 : t v ≤ 1 := hcase.resolve_left hvy.symm
                    rw [he_even v hw_not_odd]; unfold Nat.dist; omega
                  · rw [he_odd v (hne_w_odd v hvw)]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hvw : v = w
                  · subst hvw
                    have htw1 : t v ≤ 1 := hcase.resolve_left hvy.symm
                    rw [he_even v hw_not_odd]; unfold Nat.dist; omega
                  · rw [he_odd v (hne_w_odd v hvw)]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        have hey_le1 : endCount L y ≤ 1 := by
          by_cases hyw : y = w
          · rw [hyw, he_even w hw_not_odd]; omega
          · rw [he_odd y (hne_w_odd y hyw)]
        omega
    · -- y ≠ w AND t w = 2 -> split a path in L at internal vertex w!
      push Not at hcase
      rcases hcase with ⟨hyw, htw_gt1⟩
      have htw2 : t w = 2 := by have := ht w hyw.symm; omega
      -- Since B is connected and |W| ≥ 2, w has some neighbor u!
      have hex_nbr : ∃ u : W, B.Adj w u := by
        obtain ⟨q⟩ := hB w y
        cases q with
        | nil => exact absurd rfl hyw.symm
        | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
      rcases hex_nbr with ⟨u, hwu⟩
      obtain ⟨L', hL', hew', hev'⟩ := exists_split_at_internal hL hwu (he_even w hw_not_odd)
      have hw_mem : w ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hyw.symm, Finset.mem_univ w⟩
      have hsum_le : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v) ≤
          Fintype.card W - 2 := by
        rw [← Finset.add_sum_erase (Finset.univ.erase y)
          (fun v => Nat.dist (endCount L' v) (t v)) hw_mem]
        have hw_zero : Nat.dist (endCount L' w) (t w) = 0 := by rw [hew', htw2]; simp
        rw [hw_zero, zero_add]
        calc ∑ v ∈ (Finset.univ.erase y).erase w, Nat.dist (endCount L' v) (t v)
            ≤ ∑ _v ∈ (Finset.univ.erase y).erase w, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
                have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hv)).1
                have htv : t v ≤ 2 := ht v hvy
                rw [hev' v hvw, he_odd v (hne_w_odd v hvw)]
                unfold Nat.dist; omega
          _ = ((Finset.univ.erase y).erase w).card := by simp
          _ = Fintype.card W - 2 := by
                rw [Finset.card_erase_of_mem hw_mem,
                  Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
                omega
      have hey' : endCount L' y = 1 := by
        rw [hev' y hyw, he_odd y (hne_w_odd y hyw)]
      refine ⟨L', hL', ?_, ?_⟩ <;> omega

/-- Unconditional proof of `PTree` for every 2-connected graph on 3 vertices (`K₃`). -/
private theorem pTree_of_card_three {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) (hcard : Fintype.card W = 3) (h2c : IsTwoConnected B) :
    PTree B := by
  -- Every pair of distinct vertices in a 2-connected graph on 3 vertices is adjacent (B = K₃)!
  have hadj_all : ∀ a b : W, a ≠ b → B.Adj a b := by
    intro a b hab
    have hc_ex : ∃ c : W, c ≠ a ∧ c ≠ b := by
      have hcard_sdiff : (Finset.univ \ ({a, b} : Finset W)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair hab, hcard]
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({a, b} : Finset W)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hc
      exact ⟨c, hc⟩
    rcases hc_ex with ⟨c, hca, hcb⟩
    obtain ⟨w⟩ := h2c.2.2 c ⟨a, hca.symm⟩ ⟨b, hcb.symm⟩
    cases w with
    | nil => exact absurd rfl hab
    | @cons _ d _ hstep _ =>
      have hd_eq : d.1 = b := by
        by_contra hdb
        have h3 : ({a, b, c} : Finset W).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
            Finset.card_pair hcb.symm]
        have huniv : ({a, b, c} : Finset W) = Finset.univ :=
          Finset.eq_univ_of_card _ (h3.trans hcard.symm)
        have hd_mem : d.1 ∈ ({a, b, c} : Finset W) := by rw [huniv]; exact Finset.mem_univ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
        rcases hd_mem with hda | hdb' | hdc
        · exact hstep.ne (Subtype.ext hda.symm)
        · exact hdb hdb'
        · exact d.2 hdc
      exact hd_eq ▸ hstep
  intro y t ht
  have herase_card : (Finset.univ.erase y).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, hcard]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp herase_card
  have huy : u ≠ y := (Finset.mem_erase.mp (by rw [huv_eq]; simp)).1
  have hvy : v ≠ y := (Finset.mem_erase.mp (by rw [huv_eq]; simp)).1
  have hall : ∀ x : W, x = y ∨ x = u ∨ x = v := by
    intro x
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right
      have hx : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
      rw [huv_eq, Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx
  have hyu : B.Adj y u := hadj_all y u huy.symm
  have hyv : B.Adj y v := hadj_all y v hvy.symm
  have h_uv : B.Adj u v := hadj_all u v huv
  -- Helper: the 2-path decomposition [y - b - a, y - a] for any ordering (a, b) of {u, v}!
  have h2path : ∀ a b : W, a ≠ b → a ≠ y → b ≠ y → (∀ x : W, x = y ∨ x = a ∨ x = b) →
      ∃ L : List (PathPiece B), IsPathListDecomp B L ∧
        endCount L y = 2 ∧ endCount L a = 2 ∧ endCount L b = 0 := by
    intro a b hab hay hby hall'
    have hya : B.Adj y a := hadj_all y a hay.symm
    have hyb : B.Adj y b := hadj_all y b hby.symm
    have hba : B.Adj b a := hadj_all b a hab.symm
    let P₁ : PathPiece B :=
      { fst := y
        snd := a
        walk := Walk.cons hyb (Walk.cons hba Walk.nil)
        isPath := Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.symm]))
          (by simp [hby.symm, hay.symm])
        ne_ends := hay.symm }
    let P₂ : PathPiece B :=
      { fst := y
        snd := a
        walk := Walk.cons hya Walk.nil
        isPath := Walk.IsPath.cons Walk.IsPath.nil (by simp [hay.symm])
        ne_ends := hay.symm }
    refine ⟨[P₁, P₂], ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [PairwiseEdgeDisj, List.pairwise_pair]
      rw [Set.disjoint_left]
      intro e he1 he2
      simp only [P₁, P₂, Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at he1 he2
      rw [he2] at he1
      rcases he1 with h | h
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact hab h1
        · exact hby h1.symm
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
        rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
        · exact hby h1.symm
        · exact hab h1
    · ext e
      induction e using Sym2.ind with | _ p q =>
      simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, P₁, P₂,
        Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_cons,
        List.not_mem_nil, or_false, Set.mem_union]
      constructor
      · rintro ((h | h) | h)
        · rw [h]; exact hyb
        · rw [h]; exact hba
        · rw [h]; exact hya
      · intro hpq
        rw [SimpleGraph.mem_edgeSet] at hpq
        rcases hall' p with rfl | rfl | rfl <;> rcases hall' q with rfl | rfl | rfl
        · exact absurd rfl hpq.ne
        · exact Or.inr rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr Sym2.eq_swap
        · exact absurd rfl hpq.ne
        · exact Or.inl (Or.inr Sym2.eq_swap)
        · exact Or.inl (Or.inl Sym2.eq_swap)
        · exact Or.inl (Or.inr rfl)
        · exact absurd rfl hpq.ne
    · simp [endCount_cons, P₁, P₂]
    · simp [endCount_cons, P₁, P₂]
    · simp [endCount_cons, P₁, P₂, hby, hab.symm]
  -- Case split on (t u, t v) ∈ {0, 1, 2}²!
  have htu : t u ≤ 2 := ht u huy
  have htv : t v ≤ 2 := ht v hvy
  by_cases hboth2 : t u = 2 ∧ t v = 2
  · -- 3 single-edge paths [y-u, u-v, v-y]: endCount = (2, 2, 2)!
    let E₁ : PathPiece B := ⟨y, u, Walk.cons hyu Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huy.symm]), huy.symm⟩
    let E₂ : PathPiece B := ⟨u, v, Walk.cons h_uv Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [huv]), huv⟩
    let E₃ : PathPiece B := ⟨v, y, Walk.cons hyv.symm Walk.nil,
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hvy]), hvy⟩
    have hne12 : s(y, u) ≠ s(u, v) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huy h1.symm; exact hvy h1.symm]
    have hne13 : s(y, u) ≠ s(v, y) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨_, h1⟩ <;> [exact hvy h1.symm; exact huv h1]
    have hne23 : s(u, v) ≠ s(v, y) := by
      intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact huv h1; exact huy h1]
    have hdec : IsPathListDecomp B [E₁, E₂, E₃] := by
      constructor
      · rw [PairwiseEdgeDisj]
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr ?_⟩
        · intro Q hQ
          rcases List.mem_cons.mp hQ with rfl | hQ'
          · rw [Set.disjoint_left]; intro e h1 h2
            simp [E₁, E₂] at h1 h2; exact hne12 (h1.symm.trans h2)
          · rw [List.mem_singleton.mp hQ', Set.disjoint_left]; intro e h1 h2
            simp [E₁, E₃] at h1 h2; exact hne13 (h1.symm.trans h2)
        · rw [Set.disjoint_left]; intro e h1 h2
          simp [E₂, E₃] at h1 h2; exact hne23 (h1.symm.trans h2)
      · ext e
        induction e using Sym2.ind with | _ p q =>
        simp only [edgeUnion_cons, edgeUnion_nil, Set.union_empty, E₁, E₂, E₃,
          Walk.mem_edges_toSubgraph, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
          Set.mem_union]
        constructor
        · rintro (h | h | h)
          · rw [h]; exact hyu
          · rw [h]; exact h_uv
          · rw [h]; exact hyv.symm
        · intro hpq
          rw [SimpleGraph.mem_edgeSet] at hpq
          rcases hall p with rfl | rfl | rfl <;> rcases hall q with rfl | rfl | rfl
          · exact absurd rfl hpq.ne
          · exact Or.inl rfl
          · exact Or.inr (Or.inr Sym2.eq_swap)
          · exact Or.inl Sym2.eq_swap
          · exact absurd rfl hpq.ne
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl Sym2.eq_swap)
          · exact absurd rfl hpq.ne
    have hey : endCount [E₁, E₂, E₃] y = 2 := by simp [endCount_cons, E₁, E₂, E₃, huy.symm, hvy.symm]
    have heu : endCount [E₁, E₂, E₃] u = 2 := by simp [endCount_cons, E₁, E₂, E₃, huy, huv]
    have hev : endCount [E₁, E₂, E₃] v = 2 := by simp [endCount_cons, E₁, E₂, E₃, hvy, huv.symm]
    refine ⟨[E₁, E₂, E₃], hdec, ?_, ?_⟩
    · rw [huv_eq, Finset.sum_pair huv, heu, hev, hboth2.1, hboth2.2, hcard]; simp
    · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hboth2.1, hboth2.2, hcard]; simp
  · by_cases hge : t v ≤ t u
    · obtain ⟨L, hdec, hey, heu, hev⟩ := h2path u v huv huy hvy hall
      refine ⟨L, hdec, ?_, ?_⟩
      · rw [huv_eq, Finset.sum_pair huv, heu, hev, hcard]; unfold Nat.dist; omega
      · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hcard]; unfold Nat.dist; omega
    · have hall_sw : ∀ x : W, x = y ∨ x = v ∨ x = u := fun x => by
        rcases hall x with rfl | rfl | rfl <;> tauto
      obtain ⟨L, hdec, hey, hev, heu⟩ := h2path v u huv.symm hvy huy hall_sw
      refine ⟨L, hdec, ?_, ?_⟩
      · rw [huv_eq, Finset.sum_pair huv, heu, hev, hcard]; unfold Nat.dist; omega
      · rw [huv_eq, Finset.sum_pair huv, hey, heu, hev, hcard]; unfold Nat.dist; omega

/- === Brick: c5_k4.lean === -/

/-
# Erdős Problem 583 — `PTree` for All 2-Connected Graphs on 4 Vertices & `k ≥ 5` Reduction (Coworker 5)

Proves (zero `sorry`, zero warnings, standard axioms only):
1. `two_le_degree_of_isTwoConnected`: Every vertex of a 2-connected graph has degree `≥ 2`.
2. `pTree_of_card_four`: Every 2-connected graph `B : SimpleGraph (Fin 4)` satisfies `PTree B`
   (by classifying into `K₄`, `K₄ - e`, and `C₄` via missing-edge matching).
3. `erdos_583_of_pTree_twoConnected_ge_five`: Upgrades `erdos_583_of_pTree_twoConnected_two_even`
   so that conditional on `Lovasz1968`, ALL of `Erdos583.erdos_583` reduces to `PTree B` ONLY
   for 2-connected graphs `B : SimpleGraph (Fin k)` with **`5 ≤ k`** and **`2 ≤ n_even B`**!
-/




/- ## 1. Minimum Degree ≥ 2 in 2-Connected Graphs -/

private lemma two_le_degree_of_isTwoConnected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h2c : IsTwoConnected G) (a : V) :
    2 ≤ G.degree a := by
  rw [← G.card_neighborFinset_eq_degree]
  by_contra hlt
  push Not at hlt
  by_cases h0 : (G.neighborFinset a).card = 0
  · have h1 : 1 < Fintype.card V := by have := h2c.1; omega
    obtain ⟨u, hua⟩ := Fintype.exists_ne_of_one_lt_card h1 a
    obtain ⟨w⟩ := h2c.2.1 a u
    cases w with
    | nil => exact hua rfl
    | @cons _ b _ hadj _ =>
      have := Finset.card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hadj⟩
      omega
  · have h1 : (G.neighborFinset a).card = 1 := by omega
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
    have hba : b ≠ a :=
      ((mem_neighborFinset G a b).mp (by rw [hb_eq]; exact Finset.mem_singleton_self b)).ne.symm
    have hc_card : 1 ≤ (Finset.univ \ ({a, b} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hba.symm]
      have := h2c.1; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({a, b} : Finset V)).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hc
    obtain ⟨w⟩ := h2c.2.2 b ⟨a, hba.symm⟩ ⟨c, hc.2⟩
    cases w with
    | nil => exact hc.1 rfl
    | @cons _ d _ hadj _ =>
      have hd_nbr : d.1 ∈ G.neighborFinset a := (mem_neighborFinset G a d.1).mpr hadj
      rw [hb_eq, Finset.mem_singleton] at hd_nbr
      exact d.2 hd_nbr

/- ## 2. Tiny Walk & Edge-Set Constructors on `Fin 4` -/

private def mkEdge {G : SimpleGraph (Fin 4)} {u v : Fin 4} (h : G.Adj u v) : PathPiece G :=
  ⟨u, v, Walk.cons h Walk.nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [h.ne]), h.ne⟩

private def mkP2 {G : SimpleGraph (Fin 4)} {u v w : Fin 4}
    (h1 : G.Adj u v) (h2 : G.Adj v w) (huw : u ≠ w) : PathPiece G :=
  ⟨u, w, Walk.cons h1 (Walk.cons h2 Walk.nil),
    Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h2.ne]))
      (by simp [h1.ne, huw]), huw⟩

private def mkP3 {G : SimpleGraph (Fin 4)} {a b c d : Fin 4}
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) : PathPiece G :=
  ⟨a, d, Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil)),
    Walk.IsPath.cons
      (Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [h3.ne]))
        (by simp [h2.ne, hbd]))
      (by simp [h1.ne, hac, had]), had⟩

private lemma pair_disj_of_edges {G : SimpleGraph (Fin 4)} {P Q : PathPiece G}
    (h : ∀ e ∈ P.walk.edges, e ∉ Q.walk.edges) :
    Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  rw [Walk.mem_edges_toSubgraph] at he1 he2
  exact h e he1 he2

private lemma edgeUnion_eq_of_iff {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    {L : List (PathPiece G)}
    (h : ∀ a b : Fin 4, (∃ P ∈ L, s(a, b) ∈ P.walk.edges) ↔ G.Adj a b) :
    edgeUnion L = G.edgeSet := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [edgeUnion, Set.mem_iUnion, exists_prop, Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
  exact h a b

private lemma sum_erase_fin4_0 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (0 : Fin 4), f v = f 1 + f 2 + f 3 := by
  have h : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_1 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (1 : Fin 4), f v = f 0 + f 2 + f 3 := by
  have h : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_2 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (2 : Fin 4), f v = f 0 + f 1 + f 3 := by
  have h : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  rw [h]; simp [add_assoc]

private lemma sum_erase_fin4_3 (f : Fin 4 → ℕ) :
    ∑ v ∈ Finset.univ.erase (3 : Fin 4), f v = f 0 + f 1 + f 2 := by
  have h : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  rw [h]; simp [add_assoc]

/- ## 3. Canonical Graphs `K₄ - e` and `C₄` on `Fin 4` -/

/-- `K₄ - e` on `Fin 4`: 4-cycle `0-1-2-3-0` plus chord `1-3` (missing edge `{0, 2}`). -/
private def K4mE : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

private instance : DecidableRel K4mE.Adj := fun a b =>
  show Decidable (a ≠ b ∧ ¬ ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0))) from inferInstance

/-- `C₄` on `Fin 4`: 4-cycle `0-1-2-3-0` (missing edges `{0, 2}` and `{1, 3}`). -/
private def C4 : SimpleGraph (Fin 4) where
  Adj a b :=
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun a => by fin_cases a <;> decide⟩

private instance : DecidableRel C4.Adj := fun a b =>
  show Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨
    (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)) from inferInstance

private lemma pTree_K4mE : PTree K4mE := by
  -- 3 explicit path decompositions of K4mE:
  -- L0 = [3-0-1-2, 1-3-2]     -> endCount = (0, 1, 2, 1)
  -- L2 = [3-2-1-0, 1-3-0]     -> endCount = (2, 1, 0, 1)
  -- L02 = [3-0, 0-1-2, 1-3-2] -> endCount = (2, 1, 2, 1)
  let L0 : List (PathPiece K4mE) :=
    [mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (a := 3) (b := 0) (c := 1) (d := 2),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 2)]
  let L2 : List (PathPiece K4mE) :=
    [mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
       (a := 3) (b := 2) (c := 1) (d := 0),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 0)]
  let L02 : List (PathPiece K4mE) :=
    [mkEdge (by decide) (u := 3) (v := 0),
     mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
     mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 3) (w := 2)]
  have hdec0 : IsPathListDecomp K4mE L0 := by
    refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
      edgeUnion_eq_of_iff (fun a b => ?_)⟩
    fin_cases a <;> fin_cases b <;> decide
  have hdec2 : IsPathListDecomp K4mE L2 := by
    refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
      edgeUnion_eq_of_iff (fun a b => ?_)⟩
    fin_cases a <;> fin_cases b <;> decide
  have hdec02 : IsPathListDecomp K4mE L02 := by
    refine ⟨?_, edgeUnion_eq_of_iff (fun a b => ?_)⟩
    · rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (pair_disj_of_edges (by decide))⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges (by decide)
      · rw [List.mem_singleton.mp hQ']; exact pair_disj_of_edges (by decide)
    · fin_cases a <;> fin_cases b <;> decide
  have he0 : endCount L0 0 = 0 ∧ endCount L0 1 = 1 ∧ endCount L0 2 = 2 ∧ endCount L0 3 = 1 := by
    decide
  have he2 : endCount L2 0 = 2 ∧ endCount L2 1 = 1 ∧ endCount L2 2 = 0 ∧ endCount L2 3 = 1 := by
    decide
  have he02 : endCount L02 0 = 2 ∧ endCount L02 1 = 1 ∧ endCount L02 2 = 2 ∧ endCount L02 3 = 1 := by
    decide
  intro y t ht
  have hy_cases : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by fin_cases y <;> decide
  rcases hy_cases with rfl | rfl | rfl | rfl
  · -- y = 0
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h2 : t 2 = 2
    · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_0, he0, h2, Fintype.card_fin]; unfold Nat.dist; omega
    · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_0, he2, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 1
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h02 : t 0 = 2 ∧ t 2 = 2
    · refine ⟨L02, hdec02, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_1, he02, h02.1, h02.2, Fintype.card_fin]; unfold Nat.dist; omega
    · by_cases hle : t 0 ≤ t 2
      · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_1, he0, Fintype.card_fin]; unfold Nat.dist; omega
      · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_1, he2, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 2
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h0 : t 0 = 2
    · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_2, he2, h0, Fintype.card_fin]; unfold Nat.dist; omega
    · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_2, he0, Fintype.card_fin]; unfold Nat.dist; omega
  · -- y = 3
    have ht0 : t 0 ≤ 2 := ht 0 (by decide)
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    by_cases h02 : t 0 = 2 ∧ t 2 = 2
    · refine ⟨L02, hdec02, ?_, ?_⟩ <;>
      · simp only [sum_erase_fin4_3, he02, h02.1, h02.2, Fintype.card_fin]; unfold Nat.dist; omega
    · by_cases hle : t 0 ≤ t 2
      · refine ⟨L0, hdec0, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_3, he0, Fintype.card_fin]; unfold Nat.dist; omega
      · refine ⟨L2, hdec2, ?_, ?_⟩ <;>
        · simp only [sum_erase_fin4_3, he2, Fintype.card_fin]; unfold Nat.dist; omega

/-- Cyclic shift automorphism `x ↦ x + y` of `C₄`. -/
private def C4Rot (y : Fin 4) : C4 ≃g C4 where
  toFun x := x + y
  invFun x := x - y
  left_inv x := add_sub_cancel_right x y
  right_inv x := sub_add_cancel x y
  map_rel_iff' := by
    intro a b
    fin_cases y <;> fin_cases a <;> fin_cases b <;> decide

private lemma pTree_C4 : PTree C4 := by
  -- Prove y = 0 first via 7 explicit path decompositions of C4, then rotate by C4Rot y!
  have hzero : ∀ (t : Fin 4 → ℕ), (∀ v, v ≠ 0 → t v ≤ 2) →
      ∃ L : List (PathPiece C4),
        IsPathListDecomp C4 L ∧
        (∑ v ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L v) (t v)) + 1 ≤
          Fintype.card (Fin 4) ∧
        endCount L 0 + (∑ v ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L v) (t v)) ≤
          Fintype.card (Fin 4) + 1 := by
    -- 7 decompositions covering all 7 nonempty endpoint subsets of {1, 2, 3} with e_0 = 2:
    let L1 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (a := 0) (b := 3) (c := 2) (d := 1)]
    let L2 : List (PathPiece C4) :=
      [mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
       mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 3) (w := 2)]
    let L3 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 3),
       mkP3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
         (a := 0) (b := 1) (c := 2) (d := 3)]
    let L12 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkEdge (by decide) (u := 1) (v := 2),
       mkP2 (by decide) (by decide) (by decide) (u := 2) (v := 3) (w := 0)]
    let L13 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkP2 (by decide) (by decide) (by decide) (u := 1) (v := 2) (w := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    let L23 : List (PathPiece C4) :=
      [mkP2 (by decide) (by decide) (by decide) (u := 0) (v := 1) (w := 2),
       mkEdge (by decide) (u := 2) (v := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    let L123 : List (PathPiece C4) :=
      [mkEdge (by decide) (u := 0) (v := 1),
       mkEdge (by decide) (u := 1) (v := 2),
       mkEdge (by decide) (u := 2) (v := 3),
       mkEdge (by decide) (u := 3) (v := 0)]
    have hpd3 : ∀ {A B C : PathPiece C4},
        (∀ e ∈ A.walk.edges, e ∉ B.walk.edges) →
        (∀ e ∈ A.walk.edges, e ∉ C.walk.edges) →
        (∀ e ∈ B.walk.edges, e ∉ C.walk.edges) →
        PairwiseEdgeDisj [A, B, C] := by
      intro A B C hAB hAC hBC
      rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_pair.mpr (pair_disj_of_edges hBC)⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges hAB
      · rw [List.mem_singleton.mp hQ']; exact pair_disj_of_edges hAC
    have hd1 : IsPathListDecomp C4 L1 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd2 : IsPathListDecomp C4 L2 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd3 : IsPathListDecomp C4 L3 :=
      ⟨List.pairwise_pair.mpr (pair_disj_of_edges (by decide)),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd12 : IsPathListDecomp C4 L12 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd13 : IsPathListDecomp C4 L13 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd23 : IsPathListDecomp C4 L23 :=
      ⟨hpd3 (by decide) (by decide) (by decide),
        edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
    have hd123 : IsPathListDecomp C4 L123 := by
      refine ⟨?_, edgeUnion_eq_of_iff (fun a b => by fin_cases a <;> fin_cases b <;> decide)⟩
      rw [PairwiseEdgeDisj]
      refine List.pairwise_cons.mpr ⟨?_, hpd3 (by decide) (by decide) (by decide)⟩
      intro Q hQ
      rcases List.mem_cons.mp hQ with rfl | hQ'
      · exact pair_disj_of_edges (by decide)
      · rcases List.mem_cons.mp hQ' with rfl | hQ''
        · exact pair_disj_of_edges (by decide)
        · rw [List.mem_singleton.mp hQ'']; exact pair_disj_of_edges (by decide)
    have he1 : endCount L1 0 = 2 ∧ endCount L1 1 = 2 ∧ endCount L1 2 = 0 ∧ endCount L1 3 = 0 := by decide
    have he2 : endCount L2 0 = 2 ∧ endCount L2 1 = 0 ∧ endCount L2 2 = 2 ∧ endCount L2 3 = 0 := by decide
    have he3 : endCount L3 0 = 2 ∧ endCount L3 1 = 0 ∧ endCount L3 2 = 0 ∧ endCount L3 3 = 2 := by decide
    have he12 : endCount L12 0 = 2 ∧ endCount L12 1 = 2 ∧ endCount L12 2 = 2 ∧ endCount L12 3 = 0 := by decide
    have he13 : endCount L13 0 = 2 ∧ endCount L13 1 = 2 ∧ endCount L13 2 = 0 ∧ endCount L13 3 = 2 := by decide
    have he23 : endCount L23 0 = 2 ∧ endCount L23 1 = 0 ∧ endCount L23 2 = 2 ∧ endCount L23 3 = 2 := by decide
    have he123 : endCount L123 0 = 2 ∧ endCount L123 1 = 2 ∧ endCount L123 2 = 2 ∧ endCount L123 3 = 2 := by decide
    intro t ht
    have ht1 : t 1 ≤ 2 := ht 1 (by decide)
    have ht2 : t 2 ≤ 2 := ht 2 (by decide)
    have ht3 : t 3 ≤ 2 := ht 3 (by decide)
    by_cases h1 : t 1 = 2 <;> by_cases h2 : t 2 = 2 <;> by_cases h3 : t 3 = 2
    · refine ⟨L123, hd123, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he123, h1, h2, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L12, hd12, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he12, h1, h2, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L13, hd13, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he13, h1, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L1, hd1, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he1, h1, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L23, hd23, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he23, h2, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L2, hd2, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he2, h2, Fintype.card_fin]; unfold Nat.dist; omega)
    · refine ⟨L3, hd3, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he3, h3, Fintype.card_fin]; unfold Nat.dist; omega)
    · -- All t 1, t 2, t 3 ≤ 1: pick L1 if t 1 = 1 or all 0, L2 if t 2 = 1, L3 if t 3 = 1!
      by_cases k2 : t 2 = 1
      · refine ⟨L2, hd2, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he2, k2, Fintype.card_fin]; unfold Nat.dist; omega)
      · by_cases k3 : t 3 = 1
        · refine ⟨L3, hd3, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he3, k3, Fintype.card_fin]; unfold Nat.dist; omega)
        · refine ⟨L1, hd1, ?_, ?_⟩ <;> (simp only [sum_erase_fin4_0, he1, Fintype.card_fin]; unfold Nat.dist; omega)
  -- Rotate any root y : Fin 4 to 0 using C4Rot y!
  intro y t ht
  let e := C4Rot y
  let t0 : Fin 4 → ℕ := fun x => t (e x)
  have ht0 : ∀ v, v ≠ 0 → t0 v ≤ 2 := by
    intro v hv
    apply ht (e v)
    intro heq
    apply hv
    have : e v = e 0 := by simpa [e, C4Rot] using heq
    exact e.injective this
  obtain ⟨L0, hdec0, hsum0, htot0⟩ := hzero t0 ht0
  let L := L0.map (PathPiece.map e.toHom e.injective)
  have hend_eq : ∀ v : Fin 4, endCount L v = endCount L0 (e.symm v) := by
    intro v
    have h := endCount_map_apply e.toHom e.injective L0 (e.symm v)
    simpa [L] using h
  have hsum_eq : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
      ∑ w ∈ Finset.univ.erase (0 : Fin 4), Nat.dist (endCount L0 w) (t0 w) := by
    refine Finset.sum_bij (fun v _ => e.symm v) ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv ⊢
      intro h
      exact hv (by have := congrArg e h; simpa [e, C4Rot] using this)
    · intro v₁ _ v₂ _ h; exact e.symm.injective h
    · intro w hw
      refine ⟨e w, ?_, e.symm_apply_apply w⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      intro h
      exact hw (e.injective (by simpa [e, C4Rot] using h))
    · intro v _
      simp [hend_eq v, t0]
  have hey : endCount L y = endCount L0 0 := by
    rw [hend_eq y]; simp [e, C4Rot]
  refine ⟨L, ⟨hdec0.1.map _ _, ?_⟩, ?_, ?_⟩
  · rw [edgeUnion_map, hdec0.2]; exact edgeSet_iso_image e
  · rw [hsum_eq]; exact hsum0
  · rw [hey, hsum_eq]; exact htot0

/- ## 4. Classification & `pTree_of_card_four` -/

/-- Every 2-connected graph on `Fin 4` satisfies `PTree` unconditionally! -/
private theorem pTree_of_card_four (B : SimpleGraph (Fin 4)) (h2c : IsTwoConnected B) :
    PTree B := by
  classical
  have hdeg2 : ∀ v : Fin 4, 2 ≤ B.degree v := two_le_degree_of_isTwoConnected h2c
  -- Every vertex has at most one non-neighbor ≠ itself!
  have huniq_nonadj : ∀ v a b : Fin 4, a ≠ v → b ≠ v → ¬ B.Adj v a → ¬ B.Adj v b → a = b := by
    intro v a b hav hbv hna hnb
    by_contra hab
    have hsub : B.neighborFinset v ⊆ Finset.univ \ ({v, a, b} : Finset (Fin 4)) := by
      intro x hx
      have hxv : B.Adj v x := (mem_neighborFinset B v x).mp hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or]
      exact ⟨hxv.ne.symm, fun h => hna (h ▸ hxv), fun h => hnb (h ▸ hxv)⟩
    have h3 : ({v, a, b} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hav.symm, hbv.symm]), Finset.card_pair hab]
    have hle : (B.neighborFinset v).card ≤ 1 := by
      calc (B.neighborFinset v).card
          ≤ (Finset.univ \ ({v, a, b} : Finset (Fin 4))).card := Finset.card_le_card hsub
        _ = 4 - 3 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin, h3]
        _ = 1 := rfl
    have := hdeg2 v
    rw [← B.card_neighborFinset_eq_degree] at this
    omega
  by_cases hcomplete : ∀ u v : Fin 4, u ≠ v → B.Adj u v
  · -- Case 1: B = K₄ (all vertices have odd degree 3)!
    have hodd : ∀ v : Fin 4, Odd (B.degree v) := by
      intro v
      have hnbr : B.neighborFinset v = Finset.univ.erase v := by
        ext x
        simp only [mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h => h.ne.symm, fun h => hcomplete v x h.symm⟩
      rw [← B.card_neighborFinset_eq_degree, hnbr,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      exact ⟨1, rfl⟩
    let L : List (PathPiece B) :=
      [mkP3 (hcomplete 0 1 (by decide)) (hcomplete 1 2 (by decide)) (hcomplete 2 3 (by decide))
         (by decide) (by decide) (by decide),
       mkP3 (hcomplete 1 3 (by decide)) (hcomplete 3 0 (by decide)) (hcomplete 0 2 (by decide))
         (by decide) (by decide) (by decide)]
    have hdec : IsPathListDecomp B L := by
      refine ⟨List.pairwise_pair.mpr (pair_disj_of_edges ?_),
        edgeUnion_eq_of_iff (fun a b => ?_)⟩
      · intro e he1 he2
        simp only [mkP3, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he1 he2
        rcases he1 with rfl | rfl | rfl <;> rcases he2 with h | h | h <;>
          exact absurd h (by decide)
      · constructor
        · intro h; apply hcomplete; fin_cases a <;> fin_cases b <;> simp [L, mkP3] at h ⊢
        · intro hab; have hne := hab.ne; fin_cases a <;> fin_cases b <;> simp [L, mkP3] at hne ⊢
    exact pTree_of_all_odd_decomp B hodd hdec (by simp [L])
  · -- Case 2: ∃ missing edge u ≠ v with ¬ B.Adj u v!
    push Not at hcomplete
    rcases hcomplete with ⟨u, v, huv, hnuv⟩
    -- Let {a, b} = Fin 4 \ {u, v}!
    have hrem : (Finset.univ \ ({u, v} : Finset (Fin 4))).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_pair huv]
    obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hrem
    have ha_ne : a ≠ u ∧ a ≠ v := by
      have hm : a ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hab_eq]; simp
      simpa using hm
    have hb_ne : b ≠ u ∧ b ≠ v := by
      have hm : b ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by rw [hab_eq]; simp
      simpa using hm
    have hall : ∀ x : Fin 4, x = u ∨ x = a ∨ x = v ∨ x = b := by
      intro x
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inr (Or.inl hxv))
        · have hm : x ∈ Finset.univ \ ({u, v} : Finset (Fin 4)) := by simp [hxu, hxv]
          rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr rfl))
    -- By huniq_nonadj, u and v are both adjacent to both a and b!
    have hua : B.Adj u a := by
      by_contra h; exact ha_ne.2 (huniq_nonadj u a v ha_ne.1 huv.symm h hnuv)
    have hub : B.Adj u b := by
      by_contra h; exact hb_ne.2 (huniq_nonadj u b v hb_ne.1 huv.symm h hnuv)
    have hva : B.Adj v a := by
      by_contra h; exact ha_ne.1 (huniq_nonadj v a u ha_ne.2 huv h (fun h' => hnuv h'.symm))
    have hvb : B.Adj v b := by
      by_contra h; exact hb_ne.1 (huniq_nonadj v b u hb_ne.2 huv h (fun h' => hnuv h'.symm))
    -- Explicit equivalence Fin 4 ≃ Fin 4 sending 0 ↦ u, 1 ↦ a, 2 ↦ v, 3 ↦ b!
    let f : Fin 4 → Fin 4 := fun i => match i with
      | 0 => u | 1 => a | 2 => v | 3 => b
    have hf_inj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      all_goals first | exact absurd hij ha_ne.1.symm | exact absurd hij huv
                      | exact absurd hij hb_ne.1.symm | exact absurd hij ha_ne.1
                      | exact absurd hij ha_ne.2 | exact absurd hij hab
                      | exact absurd hij huv.symm | exact absurd hij ha_ne.2.symm
                      | exact absurd hij hb_ne.2.symm | exact absurd hij hb_ne.1
                      | exact absurd hij hab.symm | exact absurd hij hb_ne.2
    let eqv : Fin 4 ≃ Fin 4 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hnuv' : ¬ B.Adj v u := fun h => hnuv h.symm
    by_cases hadj_ab : B.Adj a b
    · -- Subcase 2a: B ≃g K4mE!
      let iso : K4mE ≃g B :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [eqv, f, K4mE, hua, hub, hva, hvb, hadj_ab,
                hua.symm, hub.symm, hva.symm, hvb.symm, hadj_ab.symm, hnuv, hnuv'] }
      exact pTree_of_iso iso.symm pTree_K4mE
    · -- Subcase 2b: B ≃g C4!
      have hnab' : ¬ B.Adj b a := fun h => hadj_ab h.symm
      let iso : C4 ≃g B :=
        { toEquiv := eqv
          map_rel_iff' := by
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [eqv, f, C4, hua, hub, hva, hvb, hadj_ab,
                hua.symm, hub.symm, hva.symm, hvb.symm, hnab', hnuv, hnuv'] }
      exact pTree_of_iso iso.symm pTree_C4

/- === Brick: c3_deg2_inline.lean === -/

/-
# Erdős Problem 583 — Compact Self-Contained `PTree` for Cycles, Cactus Graphs & `Δ ≤ 2` Blocks (Coworker 3)

Imports **ONLY `C5K4`** (zero `C3Pyber` dependency!) and uses `C5BlockReduction.PathPiece`/`PTree`
directly (~28 KB total, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`):

1. `pTree_of_hamiltonianCycle`: Any finite graph whose edge set is traced by a Hamiltonian cycle
   satisfies `C5BlockReduction.PTree`.
2. `isCycleGraph_of_connected_two_regular` & `pTree_of_connected_two_regular`: Every finite
   connected 2-regular graph is a Hamiltonian cycle graph and satisfies `PTree`.
3. `pTree_of_two_connected_max_deg_le_two`: Every 2-connected graph `B` with `∀ v, B.degree v ≤ 2`
   satisfies `C5BlockReduction.PTree B` (eliminating all `Δ(B) ≤ 2` blocks so reduction hypotheses
   immediately gain `∃ v, 3 ≤ B.degree v`).
4. `erdos_583_of_cactus` & `erdos_583_of_max_deg_le_two`: Unconditional proofs of
   `Erdos583.erdos_583` for all finite cactus graphs and all finite connected graphs with `Δ ≤ 2`.
-/




/- ## 1. Exact Cycle & Path Splitting + `PTree` for Hamiltonian Cycle Graphs -/

private lemma pairwiseEdgeDisj_append {V : Type*} {G : SimpleGraph V}
    {L₁ L₂ : List (PathPiece G)}
    (h₁ : PairwiseEdgeDisj L₁) (h₂ : PairwiseEdgeDisj L₂)
    (hdisj : Disjoint (edgeUnion L₁) (edgeUnion L₂)) :
    PairwiseEdgeDisj (L₁ ++ L₂) := by
  rw [PairwiseEdgeDisj, List.pairwise_append]
  refine ⟨h₁, h₂, fun P hP Q hQ => ?_⟩
  exact hdisj.mono (fun e he => Set.mem_iUnion₂.mpr ⟨P, hP, he⟩)
    (fun e he => Set.mem_iUnion₂.mpr ⟨Q, hQ, he⟩)

private lemma end_mem_support_tail_of_ne {W : Type*} {B : SimpleGraph W} {a b : W}
    (q : B.Walk a b) (hab : a ≠ b) : b ∈ q.support.tail := by
  cases q with
  | nil => exact absurd rfl hab
  | cons _ q' => exact Walk.end_mem_support q'

private lemma mem_support_split_iff {W : Type*} [DecidableEq W] {B : SimpleGraph W} {u v x : W}
    (p : B.Walk u v) (hp : p.IsPath) (hx : x ∈ p.support) {w : W} (hwx : w ≠ x) :
    (w ∈ p.support ↔ w ∈ (p.takeUntil x hx).support ∨ w ∈ (p.dropUntil x hx).support) ∧
    ¬ (w ∈ (p.takeUntil x hx).support ∧ w ∈ (p.dropUntil x hx).support) := by
  have hspec := p.take_spec hx
  have hsupp : p.support = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail := by
    conv_lhs => rw [← hspec]
    exact Walk.support_append _ _
  have hnodup : ((p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail).Nodup := by
    rw [← hsupp]; exact hp.support_nodup
  have hdisj := (List.nodup_append.mp hnodup).2.2
  have hdrop_eq : (p.dropUntil x hx).support = x :: (p.dropUntil x hx).support.tail := by
    cases hq : p.dropUntil x hx with
    | nil => simp
    | cons _ _ => simp
  have hmem_drop : w ∈ (p.dropUntil x hx).support ↔ w ∈ (p.dropUntil x hx).support.tail := by
    rw [hdrop_eq, List.mem_cons]
    exact ⟨fun h => h.resolve_left hwx, Or.inr⟩
  constructor
  · rw [hsupp, List.mem_append, hmem_drop]
  · rintro ⟨h1, h2⟩
    exact hdisj w h1 w (hmem_drop.mp h2) rfl

/-- Cycle 2-split: any cycle `c : B.Walk y y` and `z ∈ c.support` (`z ≠ y`) split `c` into two
edge-disjoint simple paths `y ⇝ z` and `z ⇝ y` partitioning `c.support \ {y, z}`. -/
private lemma split_cycle_at_two {W : Type*} [DecidableEq W] {B : SimpleGraph W} {y z : W}
    (c : B.Walk y y) (hc : c.IsCycle) (hz : z ∈ c.support) (hzy : z ≠ y) :
    ∃ (P₁ P₂ : PathPiece B),
      P₁.fst = y ∧ P₁.snd = z ∧ P₂.fst = z ∧ P₂.snd = y ∧
      Disjoint P₁.walk.toSubgraph.edgeSet P₂.walk.toSubgraph.edgeSet ∧
      P₁.walk.toSubgraph.edgeSet ∪ P₂.walk.toSubgraph.edgeSet = c.toSubgraph.edgeSet ∧
      ∀ w : W, w ≠ y → w ≠ z →
        (w ∈ c.support ↔ w ∈ P₁.walk.support ∨ w ∈ P₂.walk.support) ∧
        ¬ (w ∈ P₁.walk.support ∧ w ∈ P₂.walk.support) := by
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h p =>
    rename_i u
    have hiff := (Walk.cons_isCycle_iff p h).mp hc
    have hp : p.IsPath := hiff.1
    have hnot_e : s(y, u) ∉ p.edges := hiff.2
    have hzp : z ∈ p.support := by
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.resolve_left hzy
    obtain ⟨hp₁, hp₂, hdisj₁₂, hunion₁₂⟩ := path_split_at_vertex p hp hzp
    let p₁ := p.takeUntil z hzp
    let p₂ := p.dropUntil z hzp
    have hy_not_p₁ : y ∉ p₁.support := by
      have hspec := p.take_spec hzp
      have hsupp : p.support = p₁.support ++ p₂.support.tail := by
        conv_lhs => rw [← hspec]
        exact Walk.support_append p₁ p₂
      have hnodup : (p₁.support ++ p₂.support.tail).Nodup := by
        rw [← hsupp]; exact hp.support_nodup
      have hyt : y ∈ p₂.support.tail := end_mem_support_tail_of_ne p₂ hzy
      intro hy1
      exact (List.nodup_append.mp hnodup).2.2 y hy1 y hyt rfl
    have hP₁_path : (Walk.cons h p₁).IsPath := (Walk.cons_isPath_iff h p₁).mpr ⟨hp₁, hy_not_p₁⟩
    let P₁ : PathPiece B := ⟨y, z, Walk.cons h p₁, hP₁_path, hzy.symm⟩
    let P₂ : PathPiece B := ⟨z, y, p₂, hp₂, hzy⟩
    have hP₁_edge : P₁.walk.toSubgraph.edgeSet = insert s(y, u) p₁.toSubgraph.edgeSet := by
      ext e
      simp only [P₁, Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
    have hnot_p₂ : s(y, u) ∉ p₂.toSubgraph.edgeSet := by
      intro hm
      have hsub : p₂.toSubgraph.edgeSet ⊆ p.toSubgraph.edgeSet := by
        rw [← hunion₁₂]; exact Set.subset_union_right
      exact hnot_e ((Walk.mem_edges_toSubgraph p).mp (hsub hm))
    refine ⟨P₁, P₂, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · rw [hP₁_edge, Set.disjoint_insert_left]
      exact ⟨hnot_p₂, hdisj₁₂⟩
    · rw [hP₁_edge]
      ext e
      have hc_e : (Walk.cons h p).toSubgraph.edgeSet = insert s(y, u) p.toSubgraph.edgeSet := by
        ext x
        simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
      rw [hc_e, ← hunion₁₂]
      simp only [Set.mem_union, Set.mem_insert_iff]
      tauto
    · intro w hwy hwz
      have hsplit := mem_support_split_iff p hp hzp hwz
      have h1 : w ∈ (Walk.cons h p).support ↔ w ∈ p.support := by
        simp [Walk.support_cons, hwy]
      have h2 : w ∈ P₁.walk.support ↔ w ∈ p₁.support := by
        simp [P₁, Walk.support_cons, hwy]
      rw [h1, h2]
      exact hsplit

/-- Path finset-split: split a simple path `P` at all internal vertices lying in `S`. -/
private lemma split_path_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W}
    (P : PathPiece B) (S : Finset W) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∧
      ∀ w : W, endCount L w =
        (if w = P.fst ∨ w = P.snd then 1 else 0) +
        (if w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd then 2 else 0) := by
  suffices ∀ (n : ℕ) (P : PathPiece B), P.walk.length = n →
      ∃ L : List (PathPiece B),
        PairwiseEdgeDisj L ∧
        edgeUnion L = P.walk.toSubgraph.edgeSet ∧
        ∀ w : W, endCount L w =
          (if w = P.fst ∨ w = P.snd then 1 else 0) +
          (if w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd then 2 else 0) by
    exact this P.walk.length P rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hlen
    by_cases hex : ∃ x ∈ S, x ∈ P.walk.support ∧ x ≠ P.fst ∧ x ≠ P.snd
    · rcases hex with ⟨x, hxS, hxsupp, hxfst, hxsnd⟩
      obtain ⟨hp₁, hp₂, hdisj₁₂, hunion₁₂⟩ := path_split_at_vertex P.walk P.isPath hxsupp
      let P₁ : PathPiece B := ⟨P.fst, x, P.walk.takeUntil x hxsupp, hp₁, hxfst.symm⟩
      let P₂ : PathPiece B := ⟨x, P.snd, P.walk.dropUntil x hxsupp, hp₂, hxsnd⟩
      have hlen_sum : P₁.walk.length + P₂.walk.length = P.walk.length := by
        have hspec := P.walk.take_spec hxsupp
        rw [← Walk.length_append, hspec]
      have hpos₁ : 0 < P₁.walk.length := by
        cases hq : P₁.walk with
        | nil => exact absurd rfl P₁.ne_ends
        | cons _ _ => simp
      have hpos₂ : 0 < P₂.walk.length := by
        cases hq : P₂.walk with
        | nil => exact absurd rfl P₂.ne_ends
        | cons _ _ => simp
      obtain ⟨L₁, hpd₁, hu₁, he₁⟩ := ih P₁.walk.length (by omega) P₁ rfl
      obtain ⟨L₂, hpd₂, hu₂, he₂⟩ := ih P₂.walk.length (by omega) P₂ rfl
      refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hpd₁ hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
      · rw [edgeUnion_append, hu₁, hu₂, hunion₁₂]
      · intro w
        rw [endCount_append, he₁ w, he₂ w]
        by_cases hwx : w = x
        · subst hwx
          simp [P₁, P₂, hxfst, hxsnd, hxS, hxsupp]
        · have hsp := mem_support_split_iff P.walk P.isPath hxsupp hwx
          have hf_not₂ : P.fst ∉ P₂.walk.support := by
            have h1 := Walk.start_mem_support P₁.walk
            intro h2
            exact (mem_support_split_iff P.walk P.isPath hxsupp hxfst.symm).2 ⟨h1, h2⟩
          have hs_not₁ : P.snd ∉ P₁.walk.support := by
            have h2 := Walk.end_mem_support P₂.walk
            intro h1
            exact (mem_support_split_iff P.walk P.isPath hxsupp hxsnd.symm).2 ⟨h1, h2⟩
          by_cases hwf : w = P.fst
          · subst hwf
            simp [P₁, P₂, P.ne_ends, hxfst.symm, hf_not₂]
          · by_cases hws : w = P.snd
            · subst hws
              simp [P₁, P₂, P.ne_ends.symm, hxsnd.symm, hs_not₁]
            · have h1e : ¬ (w = P₁.fst ∨ w = P₁.snd) := by simp [P₁, hwf, hwx]
              have h2e : ¬ (w = P₂.fst ∨ w = P₂.snd) := by simp [P₂, hwx, hws]
              have hpe : ¬ (w = P.fst ∨ w = P.snd) := by simp [hwf, hws]
              simp only [h1e, h2e, hpe, ↓reduceIte, zero_add]
              by_cases hwS : w ∈ S
              · by_cases hwP₁ : w ∈ P₁.walk.support
                · have hwP₂ : w ∉ P₂.walk.support := fun h2 => hsp.2 ⟨hwP₁, h2⟩
                  have hwP : w ∈ P.walk.support := hsp.1.mpr (Or.inl hwP₁)
                  simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
                · by_cases hwP₂ : w ∈ P₂.walk.support
                  · have hwP : w ∈ P.walk.support := hsp.1.mpr (Or.inr hwP₂)
                    simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
                  · have hwP : w ∉ P.walk.support := fun h =>
                      (hsp.1.mp h).elim hwP₁ hwP₂
                    simp [P₁, P₂, hwS, hwP₁, hwP₂, hwP, hwf, hws, hwx]
              · simp [hwS]
    · push Not at hex
      refine ⟨[P], by simp [PairwiseEdgeDisj], by simp [edgeUnion], ?_⟩
      intro w
      rw [endCount_cons, endCount_nil, add_zero]
      have hnone : ¬ (w ∈ S ∧ w ∈ P.walk.support ∧ w ≠ P.fst ∧ w ≠ P.snd) := by
        rintro ⟨h1, h2, h3, h4⟩
        exact h4 (hex w h1 h2 h3)
      simp [hnone]

/-- Cycle finset-split: split a cycle `c` at any `S` (`|S| ≥ 2`, `S ⊆ c.support`), yielding
endpoint count `2` on `S` and `0` outside `S`. -/
private lemma split_cycle_at_finset {W : Type*} [DecidableEq W] {B : SimpleGraph W} {v₀ : W}
    (c : B.Walk v₀ v₀) (hc : c.IsCycle) (S : Finset W)
    (hS_card : 2 ≤ S.card) (hS_sub : ∀ w ∈ S, w ∈ c.support) :
    ∃ L : List (PathPiece B),
      PairwiseEdgeDisj L ∧
      edgeUnion L = c.toSubgraph.edgeSet ∧
      ∀ w : W, endCount L w = if w ∈ S then 2 else 0 := by
  obtain ⟨a, haS, b, hbS, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let c' := c.rotate a (hS_sub a haS)
  have hc' : c'.IsCycle := hc.rotate (hS_sub a haS)
  have hsupp_eq : ∀ w : W, w ∈ c'.support ↔ w ∈ c.support := fun w =>
    Walk.mem_support_rotate_iff c a (hS_sub a haS)
  have hedge_eq : c'.toSubgraph.edgeSet = c.toSubgraph.edgeSet := by
    rw [Walk.toSubgraph_rotate c (hS_sub a haS)]
  have hb_c' : b ∈ c'.support := (hsupp_eq b).mpr (hS_sub b hbS)
  obtain ⟨P₁, P₂, h1f, h1s, h2f, h2s, hdisj₁₂, hunion₁₂, hpart⟩ :=
    split_cycle_at_two c' hc' hb_c' hab.symm
  obtain ⟨L₁, hpd₁, hu₁, he₁⟩ := split_path_at_finset P₁ S
  obtain ⟨L₂, hpd₂, hu₂, he₂⟩ := split_path_at_finset P₂ S
  refine ⟨L₁ ++ L₂, pairwiseEdgeDisj_append hpd₁ hpd₂ (by rw [hu₁, hu₂]; exact hdisj₁₂), ?_, ?_⟩
  · rw [edgeUnion_append, hu₁, hu₂, hunion₁₂, hedge_eq]
  · intro w
    rw [endCount_append, he₁ w, he₂ w]
    simp only [h1f, h1s, h2f, h2s]
    by_cases hwa : w = a
    · subst hwa; simp [haS]
    · by_cases hwb : w = b
      · subst hwb; simp [hbS]
      · have hp := hpart w hwa hwb
        simp only [hwa, hwb, or_self, ↓reduceIte, zero_add]
        by_cases hwS : w ∈ S
        · have hwc' : w ∈ c'.support := (hsupp_eq w).mpr (hS_sub w hwS)
          rcases hp.1.mp hwc' with h1 | h2
          · have hn2 : w ∉ P₂.walk.support := fun h2 => hp.2 ⟨h1, h2⟩
            simp [hwS, h1, hn2, hwa, hwb]
          · have hn1 : w ∉ P₁.walk.support := fun h1 => hp.2 ⟨h1, h2⟩
            simp [hwS, h2, hn1, hwa, hwb]
        · simp [hwS]

/-- Any finite graph whose edge set is traced by a Hamiltonian cycle satisfies
`C5BlockReduction.PTree`. -/
private theorem pTree_of_hamiltonianCycle {W : Type*} [Fintype W] [DecidableEq W]
    {B : SimpleGraph W} {v₀ : W} (c : B.Walk v₀ v₀) (hc : c.IsCycle)
    (hedge : c.toSubgraph.edgeSet = B.edgeSet)
    (hham : ∀ w : W, w ∈ c.support) :
    PTree B := by
  have hcard : 3 ≤ Fintype.card W := by
    have hlen_tail : c.support.tail.length = c.length := by simp [Walk.length_support]
    calc 3 ≤ c.length := hc.three_le_length
      _ = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup hc.support_nodup).symm
      _ ≤ Fintype.card W := Finset.card_le_univ _
  intro y t ht
  let S2 : Finset W := (Finset.univ.erase y).filter (fun v => t v = 2)
  by_cases hS2 : 2 ≤ S2.card
  · obtain ⟨L, hpd, hu, hend⟩ := split_cycle_at_finset c hc S2 hS2 (fun w _ => hham w)
    have hdec : IsPathListDecomp B L := ⟨hpd, hu.trans hedge⟩
    have hey : endCount L y = 0 := by
      rw [hend y]
      have hy_not : y ∉ S2 := by simp [S2]
      simp [hy_not]
    have hsum_le : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        (Finset.univ.erase y).card - S2.card := by
      have hterm : ∀ v ∈ Finset.univ.erase y,
          Nat.dist (endCount L v) (t v) ≤ if v ∈ S2 then 0 else 1 := by
        intro v hv
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have htv : t v ≤ 2 := ht v hvy
        rw [hend v]
        by_cases hvS : v ∈ S2
        · have ht2 : t v = 2 := (Finset.mem_filter.mp hvS).2
          simp [hvS, ht2]
        · have ht_ne2 : t v ≠ 2 := fun h => hvS (Finset.mem_filter.mpr ⟨hv, h⟩)
          simp only [hvS, ↓reduceIte, Nat.dist_zero_left]
          omega
      calc (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v))
          ≤ ∑ v ∈ Finset.univ.erase y, (if v ∈ S2 then 0 else 1) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.univ.erase y).filter (fun v => v ∉ S2)).card := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul, mul_one]
        _ = (Finset.univ.erase y).card - S2.card := by
            have hsub : S2 ⊆ Finset.univ.erase y := Finset.filter_subset _ _
            have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase y) (p := (· ∈ S2))
            have hfeq : (Finset.univ.erase y).filter (· ∈ S2) = S2 := by
              ext v; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
            rw [hfeq] at hpart
            omega
    have herase : (Finset.univ.erase y).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    refine ⟨L, hdec, ?_, ?_⟩ <;> omega
  · have hex_non_y : (Finset.univ.erase y).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := congrArg Finset.card hemp
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Finset.card_empty] at this
      omega
    have hex_z : ∃ z ∈ Finset.univ.erase y,
        (∀ v ∈ Finset.univ.erase y, v ≠ z → t v ≤ 1) ∧
        ((∃ v ∈ Finset.univ.erase y, 1 ≤ t v) → 1 ≤ t z) := by
      by_cases h2 : S2.Nonempty
      · rcases h2 with ⟨z, hzS2⟩
        have hz_er : z ∈ Finset.univ.erase y := (Finset.mem_filter.mp hzS2).1
        have htz2 : t z = 2 := (Finset.mem_filter.mp hzS2).2
        refine ⟨z, hz_er, ?_, fun _ => by omega⟩
        intro v hv hvz
        have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
        have htv : t v ≤ 2 := ht v hvy
        by_contra hgt
        have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, by omega⟩
        have hpair : ({v, z} : Finset W) ⊆ S2 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hle := Finset.card_le_card hpair
        rw [Finset.card_pair hvz] at hle
        exact hS2 hle
      · rw [Finset.not_nonempty_iff_eq_empty] at h2
        have hall1 : ∀ v ∈ Finset.univ.erase y, t v ≤ 1 := by
          intro v hv
          have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
          have htv : t v ≤ 2 := ht v hvy
          by_contra hgt
          have hvS2 : v ∈ S2 := Finset.mem_filter.mpr ⟨hv, by omega⟩
          rw [h2] at hvS2
          exact Finset.notMem_empty v hvS2
        by_cases h1 : ∃ v ∈ Finset.univ.erase y, 1 ≤ t v
        · rcases h1 with ⟨z, hz, htz⟩
          exact ⟨z, hz, fun v hv _ => hall1 v hv, fun _ => htz⟩
        · rcases hex_non_y with ⟨z, hz⟩
          exact ⟨z, hz, fun v hv _ => hall1 v hv, fun h => absurd h h1⟩
    rcases hex_z with ⟨z, hz_er, hrest_le1, htz_pos⟩
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_er).1
    let S : Finset W := {y, z}
    have hS_card : 2 ≤ S.card := by rw [Finset.card_pair hzy.symm]
    obtain ⟨L, hpd, hu, hend⟩ := split_cycle_at_finset c hc S hS_card (fun w _ => hham w)
    have hdec : IsPathListDecomp B L := ⟨hpd, hu.trans hedge⟩
    have hey : endCount L y = 2 := by rw [hend y]; simp [S]
    have hez : endCount L z = 2 := by rw [hend z]; simp [S]
    have herase : (Finset.univ.erase y).card = Fintype.card W - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
    have hsum_split :
        (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist 2 (t z) + ∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v) := by
      rw [← Finset.add_sum_erase _ _ hz_er, hez]
      congr 1
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvz : v ≠ z := (Finset.mem_erase.mp hv).1
      have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      rw [hend v]
      have hvS : v ∉ S := by simp [S, hvy, hvz]
      simp [hvS]
    have hsum_le : (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤ Fintype.card W - 1 := by
      rw [hsum_split]
      by_cases hpos : ∃ v ∈ Finset.univ.erase y, 1 ≤ t v
      · have htz1 : 1 ≤ t z := htz_pos hpos
        have htz2 : t z ≤ 2 := ht z hzy
        have hdz : Nat.dist 2 (t z) ≤ 1 := by unfold Nat.dist; omega
        have hrest : (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v)) ≤
            ((Finset.univ.erase y).erase z).card := by
          calc (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v))
              ≤ ∑ _v ∈ (Finset.univ.erase y).erase z, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have h1 := hrest_le1 v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
                simp only [Nat.dist_zero_left]; exact h1
            _ = ((Finset.univ.erase y).erase z).card := by simp
        have hcard2 : ((Finset.univ.erase y).erase z).card = Fintype.card W - 2 := by
          rw [Finset.card_erase_of_mem hz_er, herase]; omega
        omega
      · push Not at hpos
        have htz0 : t z = 0 := by have := hpos z hz_er; omega
        have hrest0 : (∑ v ∈ (Finset.univ.erase y).erase z, Nat.dist 0 (t v)) = 0 := by
          refine Finset.sum_eq_zero fun v hv => ?_
          have := hpos v (Finset.mem_erase.mp hv).2
          simp only [Nat.dist_zero_left]; omega
        rw [htz0, hrest0, add_zero]
        simp only [Nat.dist_zero_right]
        omega
    refine ⟨L, hdec, ?_, ?_⟩ <;> omega

/- ## 2. Cactus Graphs & 2-Connected Blocks with `Δ ≤ 2` -/

/-- A graph `B` is a simple cycle graph if its edge set is traced by a Hamiltonian cycle. -/
private def IsCycleGraph {W : Type*} (B : SimpleGraph W) : Prop :=
  ∃ (v₀ : W) (c : B.Walk v₀ v₀),
    c.IsCycle ∧ c.toSubgraph.edgeSet = B.edgeSet ∧ ∀ w : W, w ∈ c.support

/-- A finite connected graph is a cactus graph if every maximal 2-connected block is a cycle. -/
private def IsCactusGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∀ S : Finset V, IsTwoConnBlock G S → IsCycleGraph (G.induce (S : Set V))

/-- **Unconditional Proof of Erdős Problem 583 for ALL Cactus Graphs.** -/
private theorem erdos_583_of_cactus {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hCactus : IsCactusGraph G) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  refine erdos_583_of_pTree_blocks_local G hCactus.1 ?_
  intro S hBlk
  obtain ⟨_, c, hc, hedge, hsupp⟩ := hCactus.2 S hBlk
  exact pTree_of_hamiltonianCycle c hc hedge hsupp

private lemma eq_of_mem_edges_cons_isPath {W : Type*} {B : SimpleGraph W}
    {a b c : W} {h : B.Adj a b} {p' : B.Walk b c}
    (hp : (Walk.cons h p').IsPath) {z : W} (hz : s(a, z) ∈ (Walk.cons h p').edges) :
    z = b := by
  rw [Walk.edges_cons, List.mem_cons] at hz
  rcases hz with heq | hmem
  · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd rfl h.ne
  · exfalso
    have ha_supp : a ∈ p'.support := Walk.fst_mem_support_of_mem_edges p' hmem
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1 ha_supp

private lemma exists_two_edges_of_internal {W : Type*} {B : SimpleGraph W} :
    ∀ {u v : W} (p : B.Walk u v), p.IsPath →
      ∀ {w : W}, w ∈ p.support → w ≠ u → w ≠ v →
        ∃ x y : W, x ≠ y ∧ s(x, w) ∈ p.edges ∧ s(y, w) ∈ p.edges
  | _, _, Walk.nil, _, _, hw, hwu, _ => by
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact absurd hw hwu
  | u, v, Walk.cons (v := b) h_ub p', hp, w, hw, hwu, hwv => by
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    rw [Walk.support_cons, List.mem_cons] at hw
    have hw' : w ∈ p'.support := hw.resolve_left hwu
    by_cases hwb : w = b
    · subst hwb
      cases p' with
      | nil => exact absurd rfl hwv
      | @cons _ c _ h_wc p'' =>
        refine ⟨u, c, ?_, ?_, ?_⟩
        · intro huc; subst huc; exact hnd.1 (by simp)
        · rw [Walk.edges_cons]; exact List.mem_cons_self
        · rw [Walk.edges_cons, Walk.edges_cons]
          exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact List.mem_cons_self)
    · obtain ⟨x, y, hxy, hx, hy⟩ :=
        exists_two_edges_of_internal p' hp.of_cons hw' hwb hwv
      exact ⟨x, y, hxy, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

/-- Every finite connected 2-regular simple graph is a simple cycle graph (`IsCycleGraph`). -/
private theorem isCycleGraph_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    IsCycleGraph B := by
  classical
  let P_len : ℕ → Prop := fun n => ∃ (u v : W) (p : B.Walk u v), p.IsPath ∧ p.length = n
  let S : Finset ℕ := (Finset.range (Fintype.card W)).filter P_len
  obtain ⟨v₀⟩ := hConn.nonempty
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
    exact ⟨Fintype.card_pos_iff.mpr ⟨v₀⟩, v₀, v₀, Walk.nil, Walk.IsPath.nil, rfl⟩
  obtain ⟨m, hmS, hmMax⟩ := S.exists_max_image id ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range, P_len] at hmS
  obtain ⟨_, u, v, p, hp, hplen⟩ := hmS
  have hp_max : ∀ {a b : W} (q : B.Walk a b), q.IsPath → q.length ≤ p.length := by
    intro a b q hq
    have hq_lt : q.length < Fintype.card W := by
      have hcard : q.support.toFinset.card ≤ Fintype.card W := Finset.card_le_univ _
      rw [List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support] at hcard
      omega
    have hqS : q.length ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range, P_len]
      exact ⟨hq_lt, a, b, q, hq, rfl⟩
    have := hmMax q.length hqS
    dsimp only [id] at this
    omega
  have hp_pos : 1 ≤ p.length := by
    by_contra h0
    have hcardv : (B.neighborFinset v).card = 2 := by
      rw [card_neighborFinset_eq_degree]; exact hDeg v
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.neighborFinset v).card)
    have hvw : B.Adj v w := (mem_neighborFinset B v w).mp hw
    have hq_path : (Walk.cons hvw Walk.nil).IsPath :=
      Walk.IsPath.cons Walk.IsPath.nil (by simp [hvw.ne])
    have := hp_max (Walk.cons hvw Walk.nil) hq_path
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  have hrev_path : p.reverse.IsPath := hp.reverse
  cases hrev : p.reverse with
  | nil =>
    have := congrArg Walk.length hrev
    simp only [Walk.length_reverse, Walk.length_nil] at this
    omega
  | @cons _ prev _ h_vp q' =>
    have hrev_path' : (Walk.cons h_vp q').IsPath := hrev ▸ hrev_path
    have hvp_mem : s(v, prev) ∈ p.edges := by
      rw [← List.mem_reverse, ← Walk.edges_reverse, hrev, Walk.edges_cons]
      exact List.mem_cons_self
    have hprev_nb : prev ∈ B.neighborFinset v := (mem_neighborFinset B v prev).mpr h_vp
    have herase_card : ((B.neighborFinset v).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hprev_nb, card_neighborFinset_eq_degree, hDeg v]
    obtain ⟨w, hw_erase⟩ := Finset.card_pos.mp (by omega : 0 < ((B.neighborFinset v).erase prev).card)
    have hw_ne_prev : w ≠ prev := (Finset.mem_erase.mp hw_erase).1
    have h_vw : B.Adj v w := (mem_neighborFinset B v w).mp (Finset.mem_erase.mp hw_erase).2
    have hw_supp : w ∈ p.support := by
      by_contra hnot
      have hcat : (p.concat h_vw).IsPath := by
        refine Walk.IsPath.mk' ?_
        rw [Walk.support_concat, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hnot hx
      have := hp_max (p.concat h_vw) hcat
      rw [Walk.length_concat] at this
      omega
    have hvw_not_edges : s(v, w) ∉ p.edges := by
      intro hmem
      have hmem' : s(v, w) ∈ (Walk.cons h_vp q').edges := by
        rw [← hrev, Walk.edges_reverse, List.mem_reverse]; exact hmem
      exact hw_ne_prev (eq_of_mem_edges_cons_isPath hrev_path' hmem')
    have hw_eq_u : w = u := by
      by_contra hwu
      have hwv : w ≠ v := h_vw.ne.symm
      obtain ⟨x, y, hxy, hxw, hyw⟩ := exists_two_edges_of_internal p hp hw_supp hwu hwv
      have hvx : v ≠ x := fun h => by subst h; exact hvw_not_edges hxw
      have hvy : v ≠ y := fun h => by subst h; exact hvw_not_edges hyw
      have hsub : ({x, y, v} : Finset W) ⊆ B.neighborFinset w := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (Walk.adj_of_mem_edges p hxw).symm
        · exact (Walk.adj_of_mem_edges p hyw).symm
        · exact h_vw.symm
      have hcard3 : ({x, y, v} : Finset W).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hvy)]
        simp [hxy, Ne.symm hvx]
      have hle : ({x, y, v} : Finset W).card ≤ (B.neighborFinset w).card :=
        Finset.card_le_card hsub
      rw [hcard3, card_neighborFinset_eq_degree, hDeg w] at hle
      omega
    subst hw_eq_u
    let c : B.Walk v v := Walk.cons h_vw p
    have hc_cyc : c.IsCycle := by
      refine ⟨⟨⟨?_⟩, by simp [c]⟩, ?_⟩
      · rw [Walk.edges_cons, List.nodup_cons]
        exact ⟨hvw_not_edges, hp.edges_nodup⟩
      · rw [Walk.support_cons, List.tail_cons]
        exact hp.support_nodup
    have hclosed : ∀ {x y : W}, x ∈ c.support → B.Adj x y →
        s(x, y) ∈ c.edges ∧ y ∈ c.support := by
      intro x y hx hxy
      have htwo : ∃ a b : W, a ≠ b ∧ s(a, x) ∈ c.edges ∧ s(b, x) ∈ c.edges := by
        have hx_p : x ∈ p.support := by
          rw [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | h
          · exact Walk.end_mem_support p
          · exact h
        by_cases hxv : x = v
        · subst hxv
          refine ⟨prev, w, Ne.symm hw_ne_prev, ?_, ?_⟩
          · rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ (by rw [Sym2.eq_swap]; exact hvp_mem)
          · rw [Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
        · by_cases hxw : x = w
          · subst hxw
            cases hp_eq : p with
            | nil =>
              have := congrArg Walk.length hp_eq
              simp only [Walk.length_nil] at this; omega
            | @cons _ nxt _ h_wn p'' =>
              have hne_nv : nxt ≠ v := by
                intro h; subst h; apply hvw_not_edges
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
              refine ⟨nxt, v, hne_nv, ?_, ?_⟩
              · rw [Walk.edges_cons]
                refine List.mem_cons_of_mem _ ?_
                rw [hp_eq, Walk.edges_cons, Sym2.eq_swap]; exact List.mem_cons_self
              · rw [Walk.edges_cons]; exact List.mem_cons_self
          · obtain ⟨a, b, hab, ha, hb⟩ := exists_two_edges_of_internal p hp hx_p hxw hxv
            exact ⟨a, b, hab, List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
      obtain ⟨a, b, hab, hax, hbx⟩ := htwo
      have hsub : ({a, b} : Finset W) ⊆ B.neighborFinset x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [mem_neighborFinset]
        rcases hz with rfl | rfl
        · exact (Walk.adj_of_mem_edges c hax).symm
        · exact (Walk.adj_of_mem_edges c hbx).symm
      have heq_nb : ({a, b} : Finset W) = B.neighborFinset x :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hDeg x])
      have hy_ab : y ∈ ({a, b} : Finset W) := by
        rw [heq_nb, mem_neighborFinset]; exact hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_ab
      rcases hy_ab with rfl | rfl
      · exact ⟨by rw [Sym2.eq_swap]; exact hax, Walk.fst_mem_support_of_mem_edges c hax⟩
      · exact ⟨by rw [Sym2.eq_swap]; exact hbx, Walk.fst_mem_support_of_mem_edges c hbx⟩
    have hsupp_all : ∀ z : W, z ∈ c.support := by
      have hwalk : ∀ {a b : W} (q : B.Walk a b), a ∈ c.support → b ∈ c.support := by
        intro a b q
        induction q with
        | nil => exact id
        | cons h_ab q' ih => intro ha; exact ih (hclosed ha h_ab).2
      intro z
      obtain ⟨q⟩ := hConn v z
      exact hwalk q (Walk.start_mem_support c)
    have hedge_all : c.toSubgraph.edgeSet = B.edgeSet := by
      ext e
      induction e using Sym2.ind with | _ x y =>
      rw [Walk.mem_edges_toSubgraph, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => Walk.adj_of_mem_edges c h, fun h => (hclosed (hsupp_all x) h).1⟩
    exact ⟨v, c, hc_cyc, hedge_all, hsupp_all⟩

/-- Every finite connected 2-regular graph satisfies `C5BlockReduction.PTree`. -/
private theorem pTree_of_connected_two_regular {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hConn : B.Connected) (hDeg : ∀ v : W, B.degree v = 2) :
    PTree B := by
  obtain ⟨_, c, hc, hedge, hsupp⟩ := isCycleGraph_of_connected_two_regular B hConn hDeg
  exact pTree_of_hamiltonianCycle c hc hedge hsupp

/-- **Every 2-connected graph with maximum degree `≤ 2` satisfies `C5BlockReduction.PTree`!** -/
private theorem pTree_of_two_connected_max_deg_le_two {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (h2c : IsTwoConnected B) (hMax : ∀ v : W, B.degree v ≤ 2) :
    PTree B := by
  have hDeg : ∀ v : W, B.degree v = 2 := fun v =>
    le_antisymm (hMax v) (two_le_degree_of_isTwoConnected h2c v)
  exact pTree_of_connected_two_regular B h2c.2.1 hDeg

/- === Brick: c1_series_inline.lean === -/

/-
# Erdős Problem 583 — Compact Series-Contraction Closure of `PTree` (Coworker 1)

Ultra-compact (~22 KB), zero-sorry module importing ONLY `C5BlockExt` (reusing
`C5BlockReduction.PathPiece`, `endCount`, `IsPathListDecomp`, `PDagger`, `PTree`,
`IsTwoConnected`, `pTree_of_iso`, and `C5BlockExt.exists_split_at_internal` directly):
1. `contractDeg2` & `connected_contractDeg2` & `isTwoConnected_contractDeg2`:
   Suppressing a degree-2 vertex `w` with distinct neighbors `a, b` preserves connectivity
   and (for `|V| ≥ 4`) preserves 2-connectivity (`IsTwoConnected`).
2. `subdivide_path_edge` & `split_path_edge` → `subdivide_deg2_list` & `split_deg2_list`:
   Exact endpoint-preserving `PathPiece` list lifts (`e_w = 0` and `e_w = 2`).
3. `pTree_series_lift` (`y ≠ w`), `pTree_series_of_pDagger_w` (ALL `y : V`),
   `pTree_series_odd_full` (100% unconditional on odd order `|V|`), and `pTree_series_odd_fin`
   (ready for strong induction on `k` over 2-connected `SimpleGraph (Fin k)`).
-/




/- ## 1. Contracting a Degree-2 Vertex & Preserving 2-Connectivity -/

/-- Suppress vertex `w` and add edge `s(a', b')` on `{x : V // x ≠ w}`. -/
private def contractDeg2 {V : Type*} (G : SimpleGraph V) (w a b : V)
    (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b) : SimpleGraph {x : V // x ≠ w} where
  Adj x y := G.Adj x.val y.val ∨ s(x, y) = s(⟨a, haw⟩, ⟨b, hbw⟩)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr (by rwa [Sym2.eq_swap]))⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact G.loopless.irrefl x.val h
    · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hab (congrArg Subtype.val (h1.symm.trans h2))
      · exact hab (congrArg Subtype.val (h2.symm.trans h1))⟩

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (w : V) :
    Fintype.card {x : V // x ≠ w} = Fintype.card V - 1 := by
  have h1 : Fintype.card {x : V // x = w} = 1 := Fintype.card_subtype_eq w
  have h2 := Fintype.card_subtype_compl (fun x : V => x = w)
  have h3 : Fintype.card {x : V // x ≠ w} = Fintype.card {x : V // ¬x = w} := rfl
  omega

/-- Contracting a degree-2 vertex `w` with neighbors `a, b` preserves connectivity. -/
private theorem connected_contractDeg2 {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b) :
    (contractDeg2 G w a b haw hbw hab).Connected := by
  let G' := contractDeg2 G w a b haw hbw hab
  have : Nonempty {x : V // x ≠ w} := ⟨⟨a, haw⟩⟩
  refine SimpleGraph.Connected.mk fun x y => ?_
  obtain ⟨p⟩ := hG x.val y.val
  suffices h : ∀ (k : ℕ) {u v : V} (q : G.Walk u v),
      q.length ≤ k → ∀ (hu : u ≠ w) (hv : v ≠ w), G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ from
    h p.length p le_rfl x.property y.property
  intro k; induction k with
  | zero =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact Reachable.refl _
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro u v q hlen hu hv
    cases q with
    | nil => exact Reachable.refl _
    | cons h₁ q₁ =>
      rename_i z
      by_cases hzw : z = w
      · subst z
        cases q₁ with
        | nil => exact absurd rfl hv
        | cons h₂ q₂ =>
          rename_i u₂
          have hu₂w : u₂ ≠ w := h₂.ne.symm
          have hreach₂ : G'.Reachable ⟨u₂, hu₂w⟩ ⟨v, hv⟩ :=
            ih q₂ (by simp at hlen; omega) hu₂w hv
          by_cases huu₂ : u = u₂
          · subst u₂; exact hreach₂
          · have hadj : G'.Adj ⟨u, hu⟩ ⟨u₂, hu₂w⟩ := by
              right
              rcases hdeg2 u h₁.symm with rfl | rfl <;> rcases hdeg2 u₂ h₂ with rfl | rfl
              · exact absurd rfl huu₂
              · rfl
              · exact Sym2.eq_swap
              · exact absurd rfl huu₂
            exact (Adj.reachable hadj).trans hreach₂
      · exact (Adj.reachable (Or.inl h₁)).trans (ih q₁ (by simp at hlen; omega) hzw hv)

/-- Contracting a degree-2 vertex `w` (neighbors `a, b`) of a 2-connected graph `B` on `n ≥ 4`
vertices preserves `IsTwoConnected`! -/
private theorem isTwoConnected_contractDeg2 {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (h2c : IsTwoConnected B) (hn4 : 4 ≤ Fintype.card V)
    (w a b : V) (haw : a ≠ w) (hbw : b ≠ w) (hab : a ≠ b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b) :
    IsTwoConnected (contractDeg2 B w a b haw hbw hab) := by
  let B' := contractDeg2 B w a b haw hbw hab
  have hcard' : 3 ≤ Fintype.card {x : V // x ≠ w} := by rw [card_subtype_ne w]; omega
  refine ⟨hcard', connected_contractDeg2 B h2c.2.1 w a b haw hbw hab hdeg2, ?_⟩
  intro x
  have hne_c : Nonempty ({x}ᶜ : Set {z : V // z ≠ w}) := by
    obtain ⟨y, hyx⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card {z : V // z ≠ w}) x
    exact ⟨⟨y, hyx⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have hux : u.val.val ≠ x.val := fun h => u.property (Subtype.ext h)
  have hvx : v.val.val ≠ x.val := fun h => v.property (Subtype.ext h)
  obtain ⟨p0⟩ := h2c.2.2 x.val ⟨u.val.val, hux⟩ ⟨v.val.val, hvx⟩
  let p := p0.toPath.val
  have hp_nd : p.support.Nodup := p0.toPath.property.support_nodup
  suffices h : ∀ (k : ℕ) {s t : ({x.val}ᶜ : Set V)}
      (q : (B.induce ({x.val}ᶜ : Set V)).Walk s t),
      q.length ≤ k → q.support.Nodup →
      ∀ (hs : s.val ≠ w) (ht : t.val ≠ w),
        (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Reachable
          ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
          ⟨⟨t.val, ht⟩, fun h => t.property (congrArg Subtype.val h)⟩ from
    h p.length p le_rfl hp_nd u.val.property v.val.property
  intro k; induction k with
  | zero =>
    intro s t q hlen _ hs ht
    cases q with
    | nil => exact Reachable.refl _
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro s t q hlen hnd hs ht
    cases q with
    | nil => exact Reachable.refl _
    | cons h₁ q₁ =>
      rename_i z
      have hnd₁ : q₁.support.Nodup := (List.nodup_cons.mp (by rwa [Walk.support_cons] at hnd)).2
      by_cases hzw : z.val = w
      · cases q₁ with
        | nil => exact absurd hzw ht
        | cons h₂ q₂ =>
          rename_i r
          have hnd₂ : q₂.support.Nodup :=
            (List.nodup_cons.mp (by rwa [Walk.support_cons] at hnd₁)).2
          have hsr : s.val ≠ r.val := by
            intro heq
            have hsr_sub : s = r := Subtype.ext heq
            rw [Walk.support_cons, Walk.support_cons, List.nodup_cons] at hnd
            exact hnd.1 (by simp [hsr_sub, Walk.start_mem_support])
          have hsw : B.Adj w s.val := by have h' : B.Adj z.val s.val := h₁.symm; rwa [hzw] at h'
          have hrw : B.Adj w r.val := by have h' : B.Adj z.val r.val := h₂; rwa [hzw] at h'
          have hrw_ne : r.val ≠ w := hrw.ne.symm
          have hadj : (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Adj
              ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
              ⟨⟨r.val, hrw_ne⟩, fun h => r.property (congrArg Subtype.val h)⟩ := by
            right
            change s((⟨s.val, hs⟩ : {z : V // z ≠ w}), ⟨r.val, hrw_ne⟩) = s(⟨a, haw⟩, ⟨b, hbw⟩)
            rcases hdeg2 s.val hsw with hs_eq | hs_eq <;> rcases hdeg2 r.val hrw with hr_eq | hr_eq
            · exact absurd (hs_eq.trans hr_eq.symm) hsr
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Subtype.mk.injEq]
              exact Or.inl ⟨hs_eq, hr_eq⟩
            · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq]
              exact Or.inr ⟨hs_eq, hr_eq⟩
            · exact absurd (hs_eq.trans hr_eq.symm) hsr
          exact (Adj.reachable hadj).trans (ih q₂ (by simp at hlen; omega) hnd₂ hrw_ne ht)
      · have hadj : (B'.induce ({x}ᶜ : Set {z : V // z ≠ w})).Adj
            ⟨⟨s.val, hs⟩, fun h => s.property (congrArg Subtype.val h)⟩
            ⟨⟨z.val, hzw⟩, fun h => z.property (congrArg Subtype.val h)⟩ := Or.inl h₁
        exact (Adj.reachable hadj).trans (ih q₁ (by simp at hlen; omega) hnd₁ hzw ht)

/- ## 2. Walk Primitives: Lifting, Splitting at an Edge, Subdividing & Splitting -/

/-- Lift a walk in `contractDeg2 G w a b` avoiding `s(a', b')` into `G`. -/
private def liftWalkAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {u v : {x : V // x ≠ w}} :
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) →
    s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges → G.Walk u.val v.val
  | Walk.nil, _ => Walk.nil
  | @Walk.cons _ _ x y _ hadj q, hav =>
    have hne : s(x, y) ≠ s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) := fun heq =>
      hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl heq.symm)
    have hav' : s((⟨a, haw⟩ : {z : V // z ≠ w}), ⟨b, hbw⟩) ∉ q.edges := fun h =>
      hav (by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr h)
    Walk.cons (hadj.resolve_right hne) (liftWalkAvoiding q hav')

private lemma liftWalkAvoiding_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).support = p.support.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkAvoiding, Walk.support_cons, ih]

private lemma liftWalkAvoiding_edges {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).edges = p.edges.map (Sym2.map Subtype.val) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [liftWalkAvoiding, Walk.edges_cons, ih]

private lemma liftWalkAvoiding_isPath {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    {p : (contractDeg2 G w a b haw hbw hab).Walk u v}
    (hp : p.IsPath) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).IsPath := by
  rw [Walk.isPath_def, liftWalkAvoiding_support]
  exact hp.support_nodup.map Subtype.val_injective

private lemma liftWalkAvoiding_notMem_support {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    w ∉ (liftWalkAvoiding p hav).support := by
  rw [liftWalkAvoiding_support, List.mem_map]
  rintro ⟨x, _, hxw⟩; exact x.property hxw

private lemma liftWalkAvoiding_edgeSet {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} {u v : {x : V // x ≠ w}}
    (p : (contractDeg2 G w a b haw hbw hab).Walk u v) (hav : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ p.edges) :
    (liftWalkAvoiding p hav).toSubgraph.edgeSet =
      Sym2.map Subtype.val '' p.toSubgraph.edgeSet := by
  ext e; simp only [Walk.mem_edges_toSubgraph, liftWalkAvoiding_edges, List.mem_map, Set.mem_image]

private lemma walk_split_at_edge {W : Type*} {H : SimpleGraph W} {u v : W}
    (p : H.Walk u v) {e₀ : Sym2 W} (he : e₀ ∈ p.edges) :
    ∃ (c d : W) (hcd : H.Adj c d) (p₁ : H.Walk u c) (p₂ : H.Walk d v),
      s(c, d) = e₀ ∧ p = p₁.append (Walk.cons hcd p₂) := by
  induction p with
  | nil => simp at he
  | cons hadj q ih =>
    rename_i x y z
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hq
    · exact ⟨x, y, hadj, Walk.nil, q, rfl, rfl⟩
    · obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := ih hq
      exact ⟨c, d, hcd, Walk.cons hadj p₁, p₂, hcd_eq, rfl⟩

/-- Replace edge `s(a', b')` in a simple path `p` of `contractDeg2 G w a b` with `a - w - b`. -/
private theorem subdivide_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}} (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath) (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ q : G.Walk u.val v.val,
      q.IsPath ∧
      q.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have ⟨hp₁_nd, hp₂_nd, hdisj_sup⟩ := List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := fun hm =>
    (List.nodup_append.mp hed_nd).2.2 _ (hcd_eq ▸ hm) _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges :=
    hcd_eq ▸ (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hwa.symm, hwb.symm]
  have hwd : G.Adj w d.val := by rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hwb, hwa]
  let q₁ := liftWalkAvoiding p₁ hav₁
  let q₂ := liftWalkAvoiding p₂ hav₂
  let q : G.Walk u.val v.val := q₁.append (Walk.cons hcw (Walk.cons hwd q₂))
  have hq_sup : q.support = q₁.support ++ w :: q₂.support := by
    simp [q, Walk.support_append, Walk.support_cons]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_sup, List.nodup_append]
    refine ⟨(liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₁_nd) hav₁).support_nodup,
      List.nodup_cons.mpr ⟨liftWalkAvoiding_notMem_support p₂ hav₂,
        (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₂_nd) hav₂).support_nodup⟩, ?_⟩
    intro x hx y hy hxy; subst hxy
    rcases List.mem_cons.mp hy with rfl | hy₂
    · exact liftWalkAvoiding_notMem_support p₁ hav₁ hx
    · rw [liftWalkAvoiding_support, List.mem_map] at hx hy₂
      rcases hx with ⟨x', hx', rfl⟩; rcases hy₂ with ⟨y', hy', hyx⟩
      exact hdisj_sup x' hx' y' hy' (Subtype.val_injective hyx.symm)
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e; rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ _; rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ _; rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨q, hq_path, ?_⟩
  ext e
  have hq_edges : q.edges = q₁.edges ++ s(c.val, w) :: s(w, d.val) :: q₂.edges := by
    simp [q, Walk.edges_append, Walk.edges_cons]
  rw [Walk.mem_edges_toSubgraph, hq_edges, List.mem_append, List.mem_cons, List.mem_cons,
      liftWalkAvoiding_edges, liftWalkAvoiding_edges, List.mem_map, List.mem_map]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro (⟨e', he', rfl⟩ | h1 | h2 | ⟨e', he', rfl⟩)
    · exact Or.inr (Or.inr ⟨e', ⟨Or.inl he', fun h => hav₁ (h ▸ he')⟩, rfl⟩)
    · exact ((hpair_iff e).mp (Or.inl h1)).imp id Or.inl
    · exact ((hpair_iff e).mp (Or.inr h2)).imp id Or.inl
    · exact Or.inr (Or.inr ⟨e', ⟨Or.inr (Or.inr he'), fun h => hav₂ (h ▸ he')⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
    · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
    · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h <;> [exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))]
    · exact Or.inl ⟨e', he₁, rfl⟩
    · exact absurd hcd_eq hne
    · exact Or.inr (Or.inr (Or.inr ⟨e', he₂, rfl⟩))

/-- Split a simple path `p` of `contractDeg2 G w a b` at `s(a', b')` into two edge-disjoint
simple paths ending at `w`. -/
private theorem split_path_edge {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} (hwa : G.Adj w a) (hwb : G.Adj w b)
    {u v : {x : V // x ≠ w}} (p : (contractDeg2 G w a b haw hbw hab).Walk u v)
    (hp : p.IsPath) (he : s(⟨a, haw⟩, ⟨b, hbw⟩) ∈ p.edges) :
    ∃ (qL : G.Walk u.val w) (qR : G.Walk w v.val),
      qL.IsPath ∧ qR.IsPath ∧
      Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet ∧
      qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet =
        insert s(a, w) (insert s(b, w)
          (Sym2.map Subtype.val '' (p.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) := by
  let a' : {x : V // x ≠ w} := ⟨a, haw⟩
  let b' : {x : V // x ≠ w} := ⟨b, hbw⟩
  obtain ⟨c, d, hcd, p₁, p₂, hcd_eq, rfl⟩ := walk_split_at_edge p he
  have hsup_eq : (p₁.append (Walk.cons hcd p₂)).support = p₁.support ++ p₂.support := by
    rw [Walk.support_append, Walk.support_cons, List.tail_cons]
  have ⟨hp₁_nd, hp₂_nd, _⟩ := List.nodup_append.mp (hsup_eq ▸ hp.support_nodup)
  have hed_eq : (p₁.append (Walk.cons hcd p₂)).edges = p₁.edges ++ s(c, d) :: p₂.edges := by
    rw [Walk.edges_append, Walk.edges_cons]
  have hed_nd : (p₁.edges ++ s(c, d) :: p₂.edges).Nodup := hed_eq ▸ hp.isTrail.edges_nodup
  have hav₁ : s(a', b') ∉ p₁.edges := fun hm =>
    (List.nodup_append.mp hed_nd).2.2 _ (hcd_eq ▸ hm) _ (List.mem_cons_self ..) rfl
  have hav₂ : s(a', b') ∉ p₂.edges :=
    hcd_eq ▸ (List.nodup_cons.mp (List.nodup_append.mp hed_nd).2.1).1
  have hcd_cases : (c = a' ∧ d = b') ∨ (c = b' ∧ d = a') := by
    simpa [Sym2.eq, Sym2.rel_iff'] using hcd_eq
  have hcw : G.Adj c.val w := by rcases hcd_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hwa.symm, hwb.symm]
  have hwd : G.Adj w d.val := by rcases hcd_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hwb, hwa]
  let q₁ := liftWalkAvoiding p₁ hav₁
  let q₂ := liftWalkAvoiding p₂ hav₂
  let qL : G.Walk u.val w := q₁.concat hcw
  let qR : G.Walk w v.val := Walk.cons hwd q₂
  have hqL_edges : qL.edges = q₁.edges ++ [s(c.val, w)] := by simp [qL, Walk.edges_concat]
  have hqR_edges : qR.edges = s(w, d.val) :: q₂.edges := by simp [qR, Walk.edges_cons]
  have hcd_val_ne : c.val ≠ d.val := by rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, hab.symm]
  have hcw_ne_wd : s(c.val, w) ≠ s(w, d.val) := by
    intro h; simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩; exacts [c.property h1, hcd_val_ne h1]
  have hdisj : Disjoint qL.toSubgraph.edgeSet qR.toSubgraph.edgeSet := by
    rw [Set.disjoint_left]; intro e heL heR
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map] at heL
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons,
        liftWalkAvoiding_edges, List.mem_map] at heR
    rcases heL with ⟨e₁, he₁, rfl⟩ | rfl
    · rcases heR with hwd_e | ⟨e₂, he₂, heq⟩
      · have hw_in : w ∈ Sym2.map Subtype.val e₁ := hwd_e ▸ Sym2.mem_mk_left w d.val
        induction e₁ using Sym2.ind with | _ x₁ y₁ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h <;> [exact x₁.property h.symm; exact y₁.property h.symm]
      · exact (List.nodup_append.mp hed_nd).2.2 e₁ he₁ e₂ (List.mem_cons_of_mem _ he₂)
          (sym2_map_injective Subtype.val_injective heq.symm)
    · rcases heR with hcw_wd | ⟨e₂, _, heq⟩
      · exact hcw_ne_wd hcw_wd
      · have hw_in : w ∈ Sym2.map Subtype.val e₂ := heq ▸ Sym2.mem_mk_right c.val w
        induction e₂ using Sym2.ind with | _ x₂ y₂ =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hw_in
        rcases hw_in with h | h <;> [exact x₂.property h.symm; exact y₂.property h.symm]
  have hpair_iff : ∀ e : Sym2 V, (e = s(c.val, w) ∨ e = s(w, d.val)) ↔ (e = s(a, w) ∨ e = s(b, w)) := by
    intro e; rcases hcd_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change (e = s(a, w) ∨ e = s(w, b)) ↔ _; rw [show s(w, b) = s(b, w) from Sym2.eq_swap]
    · change (e = s(b, w) ∨ e = s(w, a)) ↔ _; rw [show s(w, a) = s(a, w) from Sym2.eq_swap, or_comm]
  refine ⟨qL, qR,
    isPath_concat_of_notMem (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₁_nd) hav₁) hcw
      (liftWalkAvoiding_notMem_support p₁ hav₁),
    Walk.IsPath.cons (liftWalkAvoiding_isPath ((Walk.isPath_def _).mpr hp₂_nd) hav₂)
      (liftWalkAvoiding_notMem_support p₂ hav₂), hdisj, ?_⟩
  ext e
  have hmemL : e ∈ qL.toSubgraph.edgeSet ↔
      (∃ e₁ ∈ p₁.edges, Sym2.map Subtype.val e₁ = e) ∨ e = s(c.val, w) := by
    rw [Walk.mem_edges_toSubgraph, hqL_edges, List.mem_append, List.mem_singleton,
        liftWalkAvoiding_edges, List.mem_map]
  have hmemR : e ∈ qR.toSubgraph.edgeSet ↔
      e = s(w, d.val) ∨ ∃ e₂ ∈ p₂.edges, Sym2.map Subtype.val e₂ = e := by
    rw [Walk.mem_edges_toSubgraph, hqR_edges, List.mem_cons, liftWalkAvoiding_edges, List.mem_map]
  rw [Set.mem_union, hmemL, hmemR]
  simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff,
    Walk.mem_edges_toSubgraph, hed_eq, List.mem_append, List.mem_cons]
  constructor
  · rintro ((⟨e₁, he₁, rfl⟩ | h1) | (h2 | ⟨e₂, he₂, rfl⟩))
    · exact Or.inr (Or.inr ⟨e₁, ⟨Or.inl he₁, fun h => hav₁ (h ▸ he₁)⟩, rfl⟩)
    · exact ((hpair_iff e).mp (Or.inl h1)).imp id Or.inl
    · exact ((hpair_iff e).mp (Or.inr h2)).imp id Or.inl
    · exact Or.inr (Or.inr ⟨e₂, ⟨Or.inr (Or.inr he₂), fun h => hav₂ (h ▸ he₂)⟩, rfl⟩)
  · rintro (rfl | rfl | ⟨e', ⟨he₁ | rfl | he₂, hne⟩, rfl⟩)
    · rcases (hpair_iff _).mpr (Or.inl rfl) with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]
    · rcases (hpair_iff _).mpr (Or.inr rfl) with h | h <;> [exact Or.inl (Or.inr h); exact Or.inr (Or.inl h)]
    · exact Or.inl (Or.inl ⟨e', he₁, rfl⟩)
    · exact absurd hcd_eq hne
    · exact Or.inr (Or.inr ⟨e', he₂, rfl⟩)

/- ## 3. `PathPiece` List Lifts (Reusing `C5BlockReduction` Directly!) -/

private lemma extract_piece_with_edge {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    (L : List (PathPiece H)) (hdisj : PairwiseEdgeDisj L)
    {e₀ : Sym2 W} (he : e₀ ∈ edgeUnion L) :
    ∃ (P : PathPiece H) (L' : List (PathPiece H)),
      e₀ ∈ P.walk.toSubgraph.edgeSet ∧
      PairwiseEdgeDisj L' ∧
      (∀ Q ∈ L', Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) ∧
      (∀ Q ∈ L', e₀ ∉ Q.walk.toSubgraph.edgeSet) ∧
      edgeUnion L = P.walk.toSubgraph.edgeSet ∪ edgeUnion L' ∧
      (∀ v : W, endCount L v = (if v = P.fst ∨ v = P.snd then 1 else 0) + endCount L' v) := by
  simp only [edgeUnion, Set.mem_iUnion] at he
  rcases he with ⟨P₀, hP₀L, heP₀⟩
  have hpos : 0 < L.countP (fun P => decide (e₀ ∈ P.walk.edges)) :=
    List.countP_pos_iff.mpr ⟨P₀, hP₀L, by simpa [Walk.mem_edges_toSubgraph] using heP₀⟩
  obtain ⟨P, L', hpP, _, _, hpd_fn, hunion, _, hend⟩ := extract_piece L _ hpos
  obtain ⟨hL'_disj, hP_disj⟩ := hpd_fn hdisj
  have hPe : e₀ ∈ P.walk.toSubgraph.edgeSet := by simpa [Walk.mem_edges_toSubgraph] using hpP
  refine ⟨P, L', hPe, hL'_disj,
    fun Q hQ => Set.disjoint_left.mpr fun e heP heQ =>
      Set.disjoint_left.mp hP_disj heP (Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩),
    fun Q hQ hQe => Set.disjoint_left.mp hP_disj hPe (Set.mem_iUnion₂.mpr ⟨Q, hQ, hQe⟩),
    hunion, hend⟩

private def liftListAvoiding {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b} :
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab))) →
    (∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) →
    List (PathPiece G)
  | [], _ => []
  | P :: rest, hav =>
    have havP : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.edges := by
      rw [← Walk.mem_edges_toSubgraph]; exact hav P (List.mem_cons_self ..)
    { fst := P.fst.val, snd := P.snd.val, walk := liftWalkAvoiding P.walk havP,
      isPath := liftWalkAvoiding_isPath P.isPath havP,
      ne_ends := Subtype.val_injective.ne P.ne_ends } ::
      liftListAvoiding rest (fun Q hQ => hav Q (List.mem_cons_of_mem _ hQ))

private lemma liftListAvoiding_edgeUnion {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    edgeUnion (liftListAvoiding L hav) = Sym2.map Subtype.val '' edgeUnion L := by
  induction L with
  | nil => simp [liftListAvoiding, edgeUnion]
  | cons P rest ih =>
    rw [liftListAvoiding, edgeUnion_cons, edgeUnion_cons, Set.image_union, ih]
    congr 1; exact liftWalkAvoiding_edgeSet P.walk _

private lemma liftListAvoiding_pairwise {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hdisj : PairwiseEdgeDisj L)
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (liftListAvoiding L hav) := by
  induction L with
  | nil => simp [liftListAvoiding, PairwiseEdgeDisj]
  | cons P rest ih =>
    rw [PairwiseEdgeDisj, List.pairwise_cons] at hdisj
    rw [liftListAvoiding, PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, ih hdisj.2 _⟩
    intro Q hQ; rw [Set.disjoint_left]; intro e heP heQ
    have heU : e ∈ edgeUnion (liftListAvoiding rest _) := Set.mem_iUnion₂.mpr ⟨Q, hQ, heQ⟩
    rw [liftListAvoiding_edgeUnion] at heU; rw [liftWalkAvoiding_edgeSet] at heP
    rcases heP with ⟨e₁, he₁, rfl⟩; rcases heU with ⟨e₂, he₂, heq⟩
    have := sym2_map_injective Subtype.val_injective heq.symm; subst this
    simp only [edgeUnion, Set.mem_iUnion] at he₂
    rcases he₂ with ⟨R, hR, heR⟩; exact Set.disjoint_left.mp (hdisj.1 R hR) he₁ heR

private lemma liftListAvoiding_endCount_val {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) (x : {z : V // z ≠ w}) :
    endCount (liftListAvoiding L hav) x.val = endCount L x := by
  induction L with
  | nil => rfl
  | cons P rest ih => simp only [liftListAvoiding, endCount_cons, ih, Subtype.val_injective.eq_iff]

private lemma liftListAvoiding_endCount_w {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (L : List (PathPiece (contractDeg2 G w a b haw hbw hab)))
    (hav : ∀ P ∈ L, s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ P.walk.toSubgraph.edgeSet) :
    endCount (liftListAvoiding L hav) w = 0 := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    simp only [liftListAvoiding, endCount_cons, ih, add_zero, P.fst.property.symm, P.snd.property.symm,
      or_self, ↓reduceIte]

private lemma edgeUnion_lift_cover {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {E₁ E₂ : Set (Sym2 {x : V // x ≠ w})}
    (hpart : E₁ ∪ E₂ = (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hE₁_sub : E₁ ⊆ (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hE₂_sub : E₂ ⊆ (contractDeg2 G w a b haw hbw hab).edgeSet)
    (hnot₂ : s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ E₂) :
    insert s(a, w) (insert s(b, w) (Sym2.map Subtype.val '' (E₁ \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))) ∪
      Sym2.map Subtype.val '' E₂ = G.edgeSet := by
  ext e
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ((rfl | rfl | ⟨e₀, ⟨he₀, hne⟩, rfl⟩) | ⟨e₀, he₀, rfl⟩)
    · exact hwa.symm
    · exact hwb.symm
    · induction e₀ using Sym2.ind with | _ x y => exact (hE₁_sub he₀).resolve_right hne
    · induction e₀ using Sym2.ind with | _ x y =>
        exact (hE₂_sub he₀).resolve_right (fun heq => hnot₂ (heq ▸ he₀))
  · intro heG
    induction e using Sym2.ind with | _ x y =>
    by_cases hxw : x = w
    · subst x; rcases hdeg2 y heG with rfl | rfl
      · exact Or.inl (Or.inl Sym2.eq_swap)
      · exact Or.inl (Or.inr (Or.inl Sym2.eq_swap))
    · by_cases hyw : y = w
      · subst y; rcases hdeg2 x heG.symm with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr (Or.inl rfl))
      · have heG' : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ∈
            (contractDeg2 G w a b haw hbw hab).edgeSet := Or.inl heG
        have hne_ab : s((⟨x, hxw⟩ : {z : V // z ≠ w}), ⟨y, hyw⟩) ≠ s(⟨a, haw⟩, ⟨b, hbw⟩) := by
          intro heq
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk, Subtype.mk.injEq] at heq
          rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> [ (subst hx; subst hy; exact hnab heG);
            (subst hx; subst hy; exact hnab heG.symm) ]
        rw [← hpart] at heG'
        rcases heG' with h1 | h2
        · exact Or.inl (Or.inr (Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), ⟨h1, hne_ab⟩, rfl⟩))
        · exact Or.inr ⟨s(⟨x, hxw⟩, ⟨y, hyw⟩), h2, rfl⟩

private lemma disj_subdiv_rest {V : Type*} {G : SimpleGraph V} {w a b : V}
    {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    {P : PathPiece (contractDeg2 G w a b haw hbw hab)}
    {rest' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hP_disj : ∀ Q ∈ rest', Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet)
    (hnot : ∀ Q ∈ rest', s(⟨a, haw⟩, ⟨b, hbw⟩) ∉ Q.walk.toSubgraph.edgeSet)
    {E : Set (Sym2 V)}
    (hE : E = insert s(a, w) (insert s(b, w)
      (Sym2.map Subtype.val '' (P.walk.toSubgraph.edgeSet \ {s(⟨a, haw⟩, ⟨b, hbw⟩)}))))
    {R : PathPiece G} (hR : R ∈ liftListAvoiding rest' hnot) :
    Disjoint E R.walk.toSubgraph.edgeSet := by
  rw [Set.disjoint_left]; intro e heE heR
  have heU : e ∈ edgeUnion (liftListAvoiding rest' hnot) := Set.mem_iUnion₂.mpr ⟨R, hR, heR⟩
  rw [liftListAvoiding_edgeUnion] at heU
  rcases heU with ⟨e₀, he₀, rfl⟩
  rw [hE] at heE
  rcases heE with h1 | h2 | ⟨e₁, ⟨he₁, _⟩, heq1⟩
  · induction e₀ using Sym2.ind with | _ x y =>
    have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(a, w) from h1]; simp
    simp only [Sym2.mem_iff] at hw_in
    rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
  · induction e₀ using Sym2.ind with | _ x y =>
    have hw_in : w ∈ s(x.val, y.val) := by rw [show s(x.val, y.val) = s(b, w) from h2]; simp
    simp only [Sym2.mem_iff] at hw_in
    rcases hw_in with h | h <;> [exact x.property h.symm; exact y.property h.symm]
  · have := sym2_map_injective Subtype.val_injective heq1; subst this
    simp only [edgeUnion, Set.mem_iUnion] at he₀
    rcases he₀ with ⟨S, hS, heS⟩
    exact Set.disjoint_left.mp (hP_disj S hS) he₁ heS

/-- Subdivide `s(a', b')` in a `PathPiece` decomposition: `endCount L w = 0`, all other `endCount` preserved. -/
private theorem subdivide_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ endCount L w = 0 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  have he_in : s((⟨a, haw⟩ : {x : V // x ≠ w}), ⟨b, hbw⟩) ∈ edgeUnion L' := by
    rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj, hnot, hunion, hend⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  obtain ⟨q, hq_path, hq_edgeSet⟩ :=
    subdivide_path_edge hwa hwb P.walk P.isPath (by rwa [← Walk.mem_edges_toSubgraph])
  let Q : PathPiece G :=
    { fst := P.fst.val, snd := P.snd.val, walk := q, isPath := hq_path,
      ne_ends := Subtype.val_injective.ne P.ne_ends }
  refine ⟨Q :: liftListAvoiding rest' hnot, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact List.pairwise_cons.mpr
      ⟨fun R hR => disj_subdiv_rest hP_disj hnot hq_edgeSet hR,
       liftListAvoiding_pairwise rest' hrest'_disj hnot⟩
  · rw [edgeUnion_cons, show Q.walk.toSubgraph.edgeSet = _ from hq_edgeSet, liftListAvoiding_edgeUnion]
    exact edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (hunion.symm.trans hL'.2)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_right)
      (by simp only [edgeUnion, Set.mem_iUnion, not_exists]; exact hnot)
  · rw [endCount_cons, liftListAvoiding_endCount_w]
    simp [Q, P.fst.property.symm, P.snd.property.symm]
  · intro x; rw [endCount_cons, liftListAvoiding_endCount_val, hend x]
    simp [Q, Subtype.val_injective.eq_iff]

/-- Split `s(a', b')` in a `PathPiece` decomposition: `endCount L w = 2`, all other `endCount` preserved. -/
private theorem split_deg2_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : G.Adj w a) (hwb : G.Adj w b) (hnab : ¬G.Adj a b)
    (hdeg2 : ∀ z : V, G.Adj w z → z = a ∨ z = b)
    {L' : List (PathPiece (contractDeg2 G w a b haw hbw hab))}
    (hL' : IsPathListDecomp (contractDeg2 G w a b haw hbw hab) L') :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧ endCount L w = 2 ∧
      ∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x := by
  have he_in : s((⟨a, haw⟩ : {x : V // x ≠ w}), ⟨b, hbw⟩) ∈ edgeUnion L' := by
    rw [hL'.2]; exact Or.inr rfl
  obtain ⟨P, rest', hPe, hrest'_disj, hP_disj, hnot, hunion, hend⟩ :=
    extract_piece_with_edge L' hL'.1 he_in
  obtain ⟨qL, qR, hqL_path, hqR_path, hqLR_disj, hqLR_union⟩ :=
    split_path_edge hwa hwb P.walk P.isPath (by rwa [← Walk.mem_edges_toSubgraph])
  let QL : PathPiece G :=
    { fst := P.fst.val, snd := w, walk := qL, isPath := hqL_path, ne_ends := P.fst.property }
  let QR : PathPiece G :=
    { fst := w, snd := P.snd.val, walk := qR, isPath := hqR_path, ne_ends := P.snd.property.symm }
  refine ⟨QL :: QR :: liftListAvoiding rest' hnot, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [PairwiseEdgeDisj, List.pairwise_cons, List.pairwise_cons]
    refine ⟨?_, ?_, liftListAvoiding_pairwise rest' hrest'_disj hnot⟩
    · intro R hR; rcases List.mem_cons.mp hR with rfl | hRL
      · exact hqLR_disj
      · exact (disj_subdiv_rest hP_disj hnot hqLR_union hRL).mono_left Set.subset_union_left
    · intro R hR
      exact (disj_subdiv_rest hP_disj hnot hqLR_union hR).mono_left Set.subset_union_right
  · rw [edgeUnion_cons, edgeUnion_cons, ← Set.union_assoc]
    change (qL.toSubgraph.edgeSet ∪ qR.toSubgraph.edgeSet) ∪ edgeUnion (liftListAvoiding rest' hnot) = _
    rw [hqLR_union, liftListAvoiding_edgeUnion]
    exact edgeUnion_lift_cover (haw := haw) (hbw := hbw) (hab := hab) hwa hwb hnab hdeg2
      (hunion.symm.trans hL'.2)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_left)
      (by rw [← hL'.2, hunion]; exact Set.subset_union_right)
      (by simp only [edgeUnion, Set.mem_iUnion, not_exists]; exact hnot)
  · rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_w]; simp [QL, QR]
  · intro x; rw [endCount_cons, endCount_cons, liftListAvoiding_endCount_val, hend x]
    simp only [QL, QR, x.property, or_false, false_or, Subtype.val_injective.eq_iff]
    by_cases h1 : x = P.fst
    · subst h1; simp [P.ne_ends]
    · by_cases h2 : x = P.snd
      · subst h2; simp [P.ne_ends.symm]
      · simp [h1, h2]

/- ## 4. Full `PTree` Series-Contraction Closure (`y ≠ w`, `PDagger B w`, and Odd Order!) -/

/-- `PTree` series-contraction lift for any root `y ≠ w`. -/
private theorem pTree_series_lift {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (y : V) (hyw : y ≠ w) (t : V → ℕ) (ht : ∀ v, v ≠ y → t v ≤ 2) :
    ∃ L : List (PathPiece B),
      IsPathListDecomp B L ∧
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
      endCount L y + (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) ≤
        Fintype.card V + 1 := by
  let y' : {x : V // x ≠ w} := ⟨y, hyw⟩
  let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
  obtain ⟨L', hDec', hPhi', hPsi'⟩ :=
    hPT' y' t' (fun x hxy => ht x.val (fun h => hxy (Subtype.ext h)))
  have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
    rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
  have hsum_split : ∀ L : List (PathPiece B),
      (∀ x : {z : V // z ≠ w}, endCount L x.val = endCount L' x) →
      (∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v)) =
        Nat.dist (endCount L w) (t w) +
          ∑ x ∈ Finset.univ.erase y', Nat.dist (endCount L' x) (t' x) := by
    intro L hL_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hyw.symm, Finset.mem_univ w⟩)]
    congr 1
    refine (Finset.sum_bij (fun (x : {z : V // z ≠ w}) _ => x.val) ?_
      (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun x _ => by simp [t', hL_eq x])).symm
    · intro x hx; exact Finset.mem_erase.mpr ⟨x.property, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), Finset.mem_univ _⟩⟩
    · intro v hv
      have ⟨hvw, hv'⟩ := Finset.mem_erase.mp hv
      exact ⟨⟨v, hvw⟩, Finset.mem_erase.mpr
        ⟨fun h => (Finset.mem_erase.mp hv').1 (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
  have htw_le : t w ≤ 2 := ht w hyw.symm
  by_cases htw2 : t w = 2
  · obtain ⟨L, hDec, hew, hL_eq⟩ := split_deg2_list hwa hwb hnab hdeg2 hDec'
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add]; omega
    · rw [hsum_split L hL_eq, hew, htw2, Nat.dist_self, zero_add,
          show endCount L y = endCount L' y' from hL_eq y']; omega
  · obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have : Nat.dist 0 (t w) ≤ 1 := by rw [Nat.dist_zero_left]; omega
    refine ⟨L, hDec, ?_, ?_⟩
    · rw [hsum_split L hL_eq, hew]; omega
    · rw [hsum_split L hL_eq, hew, show endCount L y = endCount L' y' from hL_eq y']; omega

/-- Full `PTree` series-contraction closure for ALL roots `y : V` (including `y = w`!),
assuming `PTree (contractDeg2 B w a b)` and the single `t ≡ 0` case `PDagger B w`. -/
private theorem pTree_series_of_pDagger_w {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hnoiso' : ∀ z : {x : V // x ≠ w}, ∃ u : {x : V // x ≠ w},
      (contractDeg2 B w a b haw hbw hab).Adj z u)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab))
    (hPDw : PDagger B w) :
    PTree B := by
  intro y t ht
  by_cases hyw : y = w
  · subst y
    have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
      rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    by_cases hall0 : ∀ z : V, z ≠ w → t z = 0
    · rcases hPDw with ⟨L, hDec, hlen, hend⟩
      have htot := sum_endCount_eq_two_mul_length L
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at htot
      have hsum : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
          2 * L.length - endCount L w := by
        have h1 : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
            ∑ v ∈ Finset.univ.erase w, endCount L v :=
          Finset.sum_congr rfl fun v hv => by rw [hall0 v (Finset.mem_erase.mp hv).1, Nat.dist_zero_right]
        omega
      refine ⟨L, hDec, ?_, ?_⟩ <;> rw [hsum] <;> omega
    · push Not at hall0
      rcases hall0 with ⟨z, hzw, htz_ne0⟩
      have htz_le : t z ≤ 2 := ht z hzw
      let z' : {x : V // x ≠ w} := ⟨z, hzw⟩
      let t' : {x : V // x ≠ w} → ℕ := fun x => t x.val
      obtain ⟨L', hDec', hPhi', hPsi'⟩ := hPT' z' t' (fun x _ => ht x.val x.property)
      have lift_from : ∀ L₀ : List (PathPiece (contractDeg2 B w a b haw hbw hab)),
          IsPathListDecomp (contractDeg2 B w a b haw hbw hab) L₀ →
          Nat.dist (endCount L₀ z') (t z) +
            (∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x)) + 1 ≤ Fintype.card V →
          ∃ L : List (PathPiece B),
            IsPathListDecomp B L ∧
            (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) + 1 ≤ Fintype.card V ∧
            endCount L w + (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) ≤
              Fintype.card V + 1 := by
        intro L₀ hDec₀ hbound
        obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec₀
        have hsum_eq : (∑ v ∈ Finset.univ.erase w, Nat.dist (endCount L v) (t v)) =
            Nat.dist (endCount L₀ z') (t z) +
              ∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hzw, Finset.mem_univ z⟩)]
          congr 1
          · rw [show endCount L z = endCount L₀ z' from hL_eq z']
          · refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val) ?_
              (fun _ _ _ _ h => Subtype.val_injective h) ?_ (fun x _ => by simp [t', hL_eq x])).symm
            · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h),
                Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
            · intro v hv
              have ⟨hvz, hv'⟩ := Finset.mem_erase.mp hv
              exact ⟨⟨v, (Finset.mem_erase.mp hv').1⟩, Finset.mem_erase.mpr
                ⟨fun h => hvz (congrArg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
        refine ⟨L, hDec, ?_, ?_⟩
        · rw [hsum_eq]; exact hbound
        · rw [hew, zero_add, hsum_eq]; omega
      by_cases htz1 : t z = 1
      · refine lift_from L' hDec' ?_
        rw [htz1]
        rcases h : endCount L' z' with _ | m
        · rw [Nat.dist_zero_left]; omega
        · rw [show Nat.dist (m + 1) 1 = m by simp [Nat.dist]]; rw [h] at hPsi'; omega
      · have htz2 : t z = 2 := by omega
        by_cases hez0 : endCount L' z' = 0
        · obtain ⟨u, hzu⟩ := hnoiso' z'
          obtain ⟨L₀, hDec₀, hez2, hother⟩ := exists_split_at_internal hDec' hzu hez0
          refine lift_from L₀ hDec₀ ?_
          have hsame : (∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L₀ x) (t' x)) =
              ∑ x ∈ Finset.univ.erase z', Nat.dist (endCount L' x) (t' x) :=
            Finset.sum_congr rfl fun x hx => by rw [hother x (Finset.mem_erase.mp hx).1]
          rw [hsame, hez2, htz2, Nat.dist_self, zero_add]; omega
        · refine lift_from L' hDec' ?_
          rw [htz2]
          rcases h : endCount L' z' with _ | _ | m
          · exact absurd h hez0
          · rw [show Nat.dist 1 2 = 1 by decide]; omega
          · rw [show Nat.dist (m + 1 + 1) 2 = m by simp [Nat.dist]]; rw [h] at hPsi'; omega
  · exact pTree_series_lift hwa hwb hnab hdeg2 hPT' y hyw t ht

/-- **Unconditional Full `PTree` Series-Contraction Closure on Odd Order (`|V| = 2m + 1`):**
`Odd |V|` + `PTree (contractDeg2 B w a b)` ALONE implies full `PTree B` for ALL `y : V`! -/
private theorem pTree_series_odd_full {V : Type*} [Fintype V] [DecidableEq V]
    {B : SimpleGraph V} {w a b : V} {haw : a ≠ w} {hbw : b ≠ w} {hab : a ≠ b}
    (hodd : Odd (Fintype.card V))
    (hwa : B.Adj w a) (hwb : B.Adj w b) (hnab : ¬B.Adj a b)
    (hdeg2 : ∀ z : V, B.Adj w z → z = a ∨ z = b)
    (hnoiso' : ∀ z : {x : V // x ≠ w}, ∃ u : {x : V // x ≠ w},
      (contractDeg2 B w a b haw hbw hab).Adj z u)
    (hPT' : PTree (contractDeg2 B w a b haw hbw hab)) :
    PTree B := by
  have hPDw : PDagger B w := by
    let a' : {x : V // x ≠ w} := ⟨a, haw⟩
    obtain ⟨L', hDec', _, hPsi'⟩ := hPT' a' (fun _ => 0) (fun _ _ => Nat.zero_le 2)
    have hsum' : endCount L' a' + (∑ x ∈ Finset.univ.erase a', Nat.dist (endCount L' x) 0) =
        2 * L'.length := by
      have h1 : (∑ x ∈ Finset.univ.erase a', Nat.dist (endCount L' x) 0) =
          ∑ x ∈ Finset.univ.erase a', endCount L' x :=
        Finset.sum_congr rfl fun x _ => Nat.dist_zero_right _
      rw [h1, Finset.add_sum_erase _ _ (Finset.mem_univ a'), sum_endCount_eq_two_mul_length]
    rw [hsum'] at hPsi'
    have hcard_sub : Fintype.card {x : V // x ≠ w} + 1 = Fintype.card V := by
      rw [card_subtype_ne w]; have := Fintype.card_pos_iff.mpr ⟨w⟩; omega
    obtain ⟨L, hDec, hew, hL_eq⟩ := subdivide_deg2_list hwa hwb hnab hdeg2 hDec'
    have hlen_eq : 2 * L.length = 2 * L'.length := by
      rw [← sum_endCount_eq_two_mul_length L, ← sum_endCount_eq_two_mul_length L',
          ← Finset.add_sum_erase _ _ (Finset.mem_univ w), hew, zero_add]
      refine (Finset.sum_bij (fun (x : {u : V // u ≠ w}) _ => x.val)
        (fun x _ => Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => Subtype.val_injective h)
        (fun v hv => ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
        (fun x _ => (hL_eq x).symm)).symm
    rcases hodd with ⟨m, hm⟩
    refine ⟨L, hDec, ?_, ?_⟩ <;> omega
  exact pTree_series_of_pDagger_w hwa hwb hnab hdeg2 hnoiso' hPT' hPDw

/-- **Strong-Induction Ready `Fin k` Theorem:**
For ANY odd `k ≥ 5` and 2-connected `B : SimpleGraph (Fin k)` having a degree-2 vertex `w`
with non-adjacent neighbors `a, b`, if `PTree` holds for all 2-connected graphs on `Fin (k - 1)`,
then `PTree B` holds! -/
private theorem pTree_series_odd_fin {k : ℕ} (hodd : Odd k) (hk5 : 5 ≤ k)
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj] (h2c : IsTwoConnected B)
    (w : Fin k) (hdeg : B.degree w = 2)
    (a b : Fin k) (hwa : B.Adj w a) (hwb : B.Adj w b) (hab : a ≠ b) (hnab : ¬B.Adj a b)
    (hIH : ∀ B' : SimpleGraph (Fin (k - 1)), IsTwoConnected B' → PTree B') :
    PTree B := by
  have hdeg2 : ∀ z : Fin k, B.Adj w z → z = a ∨ z = b := by
    have hcard : (B.neighborFinset w).card = 2 := by rwa [B.card_neighborFinset_eq_degree]
    have hsub : ({a, b} : Finset (Fin k)) ⊆ B.neighborFinset w := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact (mem_neighborFinset B w _).mpr (by assumption)
    have hpair : ({a, b} : Finset (Fin k)).card = 2 := Finset.card_pair hab
    have heq : {a, b} = B.neighborFinset w := Finset.eq_of_subset_of_card_le hsub (by omega)
    intro z hz
    have hmem : z ∈ ({a, b} : Finset (Fin k)) := heq ▸ (mem_neighborFinset B w z).mpr hz
    simpa using hmem
  let B' := contractDeg2 B w a b hwa.ne.symm hwb.ne.symm hab
  have h2c' : IsTwoConnected B' :=
    isTwoConnected_contractDeg2 B h2c (by simpa using (by omega : 4 ≤ k)) w a b
      hwa.ne.symm hwb.ne.symm hab hdeg2
  have hcard' : Fintype.card {x : Fin k // x ≠ w} = k - 1 := by
    rw [card_subtype_ne w, Fintype.card_fin]
  let eqv : {x : Fin k // x ≠ w} ≃ Fin (k - 1) := Fintype.equivFinOfCardEq hcard'
  let Bfin : SimpleGraph (Fin (k - 1)) := B'.comap eqv.symm
  let iso : B' ≃g Bfin := { toEquiv := eqv, map_rel_iff' := by intro x y; simp [Bfin] }
  have hPT' : PTree B' := pTree_of_iso iso (hIH Bfin (isTwoConnected_of_iso iso h2c'))
  have hnoiso' : ∀ z : {x : Fin k // x ≠ w}, ∃ u : {x : Fin k // x ≠ w}, B'.Adj z u := by
    intro z
    obtain ⟨y, hyz⟩ := Fintype.exists_ne_of_one_lt_card
      (by omega : 1 < Fintype.card {x : Fin k // x ≠ w}) z
    obtain ⟨p⟩ := h2c'.2.1 z y
    cases p with
    | nil => exact absurd rfl hyz.symm
    | cons hadj _ => exact ⟨_, hadj⟩
  exact pTree_series_odd_full (by simpa using hodd) hwa hwb hnab hdeg2 hnoiso' hPT'

/- === Brick: c6_all_odd.lean === -/

/-
# Erdős Problem 583 — Unconditional Proof of Lovász's All-Odd-Degree Theorem (Coworker 6)

Self-contained, zero-sorry Lean 4 formalization of Lovász's (1968) All-Odd-Degree Path
Decomposition Theorem (via Coworker 4's atomic pivot-absorption / partial-injective-map proof)
and its immediate corollary for graphs with at most one even-degree vertex (`g ≤ 1`):

1. `forest_path_decomp`: every finite acyclic graph `F` decomposes into `(oddVerts F).card / 2`
   edge-disjoint simple paths (`endCount = 1` on odd vertices, `0` on even vertices).
2. `flip_half_path`: atomic single-path rotation replacing `p - w₁ - ... - y` with
   `p - y - ... - w₁`, preserving vertex set, edge-disjointness, and the untouched `p → z` half.
3. `absorb_chain`: induction on chain length `m` absorbing an uncovered edge `(p, w₀)` with
   `endCount' p = endCount p + 1`, `endCount' w₀ = endCount w₀ - 1`, all others unchanged.
4. `exists_pivot_chain`: finite pigeonhole on the partial-injective map `step` on `V \ {p}`
   producing a valid absorption chain whenever `∀ v ≠ p, 1 ≤ endCount L v`.
5. `lovasz_all_odd_list` & `lovasz_all_odd`: every finite graph with all odd degrees decomposes
   into `n / 2` edge-disjoint simple paths with `endCount L v = 1` for all `v`!
6. `pTree_of_all_odd`: unconditional `PTree B` for every all-odd graph (plugging directly into
   `C5BlockExt.pTree_of_all_odd_decomp`!).
7. `erdos_583_of_at_most_one_even`: unconditional `Erdos583` bound for every finite graph with
   at most one even-degree vertex!
-/




/- ## 0. Small Helpers on Graph Edge Deletion & List Mutation -/

/-- Delete a set of edges `E` from `G` (represented via `Adj a b := G.Adj a b ∧ s(a, b) ∉ E`). -/
private def delEdges {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ s(a, b) ∉ E
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 (by rwa [Sym2.eq_swap] at h')⟩⟩
  loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩

/-- Graph homomorphism induced by `G₁ ≤ G₂`. -/
private def homLe {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) : G₁ →g G₂ where
  toFun := id
  map_rel' hab := h hab

private lemma homLe_injective {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Injective (homLe h) := Function.injective_id

private lemma delEdges_le {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    delEdges G E ≤ G := fun _ _ h => h.1

private lemma delEdges_edgeSet {V : Type*} (G : SimpleGraph V) (E : Set (Sym2 V)) :
    (delEdges G E).edgeSet = G.edgeSet \ E := by
  ext e
  induction e using Sym2.ind with | _ a b =>
  rfl

private lemma delEdges_isAcyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) (E : Set (Sym2 V)) :
    (delEdges G E).IsAcyclic := by
  intro v c hc
  exact h (c.map (homLe (delEdges_le G E))) (hc.map (homLe_injective (delEdges_le G E)))

private lemma degree_delEdges_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : G.Subgraph)
    [DecidableRel (delEdges G H.edgeSet).Adj] (v : V) :
    (delEdges G H.edgeSet).degree v + (incEdges H v).card = G.degree v := by
  classical
  rw [← card_graphIncEdges_eq_degree (delEdges G H.edgeSet) v,
      ← card_graphIncEdges_eq_degree G v]
  have hdisj : Disjoint (graphIncEdges (delEdges G H.edgeSet) v) (incEdges H v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      delEdges_edgeSet, Set.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1
  have hunion : graphIncEdges (delEdges G H.edgeSet) v ∪ incEdges H v = graphIncEdges G v := by
    ext e
    simp only [Finset.mem_union, graphIncEdges, incEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, delEdges_edgeSet, Set.mem_sdiff]
    constructor
    · rintro (⟨⟨heG, _⟩, hv⟩ | ⟨heH, hv⟩)
      · exact ⟨heG, hv⟩
      · exact ⟨H.edgeSet_subset heH, hv⟩
    · rintro ⟨heG, hv⟩
      by_cases heH : e ∈ H.edgeSet
      · exact Or.inr ⟨heH, hv⟩
      · exact Or.inl ⟨⟨heG, heH⟩, hv⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_edgeFinset_delEdges_lt {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V))
    [DecidableRel (delEdges G E).Adj] {e : Sym2 V} (heG : e ∈ G.edgeSet) (heE : e ∈ E) :
    (delEdges G E).edgeFinset.card < G.edgeFinset.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro x hx
    rw [mem_edgeFinset, delEdges_edgeSet] at hx
    exact mem_edgeFinset.mpr hx.1
  · intro hEq
    have : e ∈ (delEdges G E).edgeFinset := by rw [hEq]; exact mem_edgeFinset.mpr heG
    rw [mem_edgeFinset, delEdges_edgeSet] at this
    exact this.2 heE

private lemma endCount_set {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G) (v : V) :
    endCount (L.set i.val Q') v + (if v = (L[i.val]).fst ∨ v = (L[i.val]).snd then 1 else 0) =
      endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) := by
  induction L with
  | nil => exact Fin.elim0 i
  | cons P L' ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, endCount_cons, List.getElem_cons_zero]
      omega
    | succ k =>
      simp only [List.set_cons_succ, endCount_cons, List.getElem_cons_succ]
      have hsub := ih ⟨k, Nat.lt_of_succ_lt_succ hidx⟩
      dsimp only at hsub
      omega

private lemma pairwiseEdgeDisj_set {V : Type*} {G : SimpleGraph V}
    {L : List (PathPiece G)} (hL : PairwiseEdgeDisj L) (i : Fin L.length) (Q' : PathPiece G)
    (hdisj : ∀ (j : Fin L.length), j ≠ i →
      Disjoint Q'.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet) :
    PairwiseEdgeDisj (L.set i.val Q') := by
  rw [PairwiseEdgeDisj, List.pairwise_iff_getElem] at hL ⊢
  intro a b ha hb hab
  simp only [List.length_set] at ha hb
  by_cases hai : a = i.val
  · subst hai
    have hbi : b ≠ i.val := Nat.ne_of_gt hab
    rw [List.getElem_set_self, List.getElem_set_ne (Ne.symm hbi)]
    exact hdisj ⟨b, hb⟩ (fun h => hbi (congrArg Fin.val h))
  · by_cases hbi : b = i.val
    · subst hbi
      rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_self]
      exact (hdisj ⟨a, ha⟩ (fun h => hai (congrArg Fin.val h))).symm
    · rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
      exact hL a b ha hb hab

private lemma edgeUnion_set {V : Type*} {G : SimpleGraph V}
    (L : List (PathPiece G)) (i : Fin L.length) (Q' : PathPiece G)
    (hL : PairwiseEdgeDisj L) :
    edgeUnion (L.set i.val Q') =
      Q'.walk.toSubgraph.edgeSet ∪ (edgeUnion L \ (L[i.val]).walk.toSubgraph.edgeSet) := by
  ext e
  simp only [edgeUnion, Set.mem_iUnion, Set.mem_union, Set.mem_sdiff, exists_prop]
  constructor
  · rintro ⟨P, hP, he⟩
    rw [List.mem_iff_getElem] at hP
    rcases hP with ⟨j, hj, rfl⟩
    simp only [List.length_set] at hj
    by_cases hji : j = i.val
    · subst hji
      rw [List.getElem_set_self] at he
      exact Or.inl he
    · rw [List.getElem_set_ne (Ne.symm hji)] at he
      right
      refine ⟨⟨L[j], List.getElem_mem hj, he⟩, ?_⟩
      intro hei
      have hd : Disjoint (L[j]).walk.toSubgraph.edgeSet (L[i.val]).walk.toSubgraph.edgeSet := by
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL j i.val hj i.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL i.val j i.isLt hj hgt).symm
      exact Set.disjoint_left.mp hd he hei
  · rintro (heQ | ⟨⟨P, hP, heP⟩, heNot⟩)
    · refine ⟨Q', ?_, heQ⟩
      rw [List.mem_iff_getElem]
      exact ⟨i.val, by simp, by simp⟩
    · rw [List.mem_iff_getElem] at hP
      rcases hP with ⟨j, hj, rfl⟩
      have hji : j ≠ i.val := by intro h; subst h; exact heNot heP
      refine ⟨L[j], ?_, heP⟩
      rw [List.mem_iff_getElem]
      exact ⟨j, by simpa using hj, by rw [List.getElem_set_ne (Ne.symm hji)]⟩

private lemma getElem_edges_eq_mk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.edges.length),
      w.edges[i] = s(w.getVert i, w.getVert (i + 1))
  | _, _, Walk.nil, _, hi => by simp at hi
  | _, _, Walk.cons h w', 0, _ => by simp
  | _, _, Walk.cons h w', i + 1, hi => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact getElem_edges_eq_mk w' i (Nat.lt_of_succ_lt_succ hi)

private lemma takeUntil_append_left_end {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c), p.IsPath →
      ∀ (hm : b ∈ (p.append q).support),
      (p.append q).takeUntil b hm = p
  | _, _, _, Walk.nil, _, _, _ => by simp
  | a, b, _, Walk.cons h p', q, hp, _ => by
    have hiff := (Walk.cons_isPath_iff h p').mp hp
    have hab : a ≠ b := fun heq => hiff.2 (heq ▸ Walk.end_mem_support p')
    simp only [Walk.cons_append, Walk.takeUntil, dif_neg hab]
    exact congrArg (Walk.cons h) (takeUntil_append_left_end p' q hiff.1 _)

/- ## 1. Lemma 1: Forest Path Decomposition (`forest_path_decomp`) -/

/-- Any finite acyclic graph `F` decomposes into `(oddVerts F).card / 2` edge-disjoint simple paths
with `endCount = 1` on odd vertices and `0` on even vertices. -/
private theorem forest_path_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hacyc : F.IsAcyclic) :
    ∃ L : List (PathPiece F),
      IsPathListDecomp F L ∧
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) ∧
      L.length = (oddVerts F).card / 2 := by
  classical
  -- Helper deriving `L.length = (oddVerts F).card / 2` from the `endCount` invariant:
  have hlen_of : ∀ (F : SimpleGraph V) [DecidableRel F.Adj] (L : List (PathPiece F)),
      (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) →
      L.length = (oddVerts F).card / 2 := by
    intro F _ L hend
    have hsum := sum_endCount_eq_two_mul_length L
    have hrhs : (∑ v : V, endCount L v) = (oddVerts F).card := by
      simp_rw [hend]
      rw [Finset.sum_boole]
      simp [oddVerts]
    omega
  -- Strong induction on `m = F.edgeFinset.card`!
  suffices ∀ (m : ℕ) (F : SimpleGraph V) [DecidableRel F.Adj],
      F.edgeFinset.card = m → F.IsAcyclic →
      ∃ L : List (PathPiece F),
        IsPathListDecomp F L ∧
        (∀ v : V, endCount L v = if Odd (F.degree v) then 1 else 0) by
    obtain ⟨L, hL, hend⟩ := this F.edgeFinset.card F rfl hacyc
    exact ⟨L, hL, hend, hlen_of F L hend⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro F _ hm hacyc
    by_cases hemp : F.edgeFinset = ∅
    · refine ⟨[], ⟨List.Pairwise.nil, ?_⟩, ?_⟩
      · ext e
        have : e ∉ F.edgeSet := by
          intro h; have := mem_edgeFinset.mpr h; rw [hemp] at this; exact Finset.notMem_empty e this
        simp [edgeUnion, this]
      · intro v
        have hdeg0 : F.degree v = 0 := by
          rw [← F.card_neighborFinset_eq_degree, Finset.card_eq_zero]
          ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
          intro h; have := mem_edgeFinset.mpr (show s(v, w) ∈ F.edgeSet from h)
          rw [hemp] at this; exact Finset.notMem_empty _ this
        simp [hdeg0]
    · -- `F` has at least one edge, so the set of lengths of simple paths in `F` is nonempty
      -- and bounded by `Fintype.card V`; pick a maximum-length simple path `p`!
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let Lset : Set ℕ := {k : ℕ | ∃ (u w : V) (p : F.Walk u w), p.IsPath ∧ p.length = k}
      have hne_Lset : Lset.Nonempty := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        exact ⟨1, a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
      have hbdd_Lset : BddAbove Lset := by
        refine ⟨Fintype.card V, ?_⟩
        rintro k ⟨u, w, p, hp, rfl⟩
        exact Nat.le_of_lt hp.length_lt
      let kmax := sSup Lset
      have hkmax_mem : kmax ∈ Lset := Nat.sSup_mem hne_Lset hbdd_Lset
      have hkmax_ge1 : 1 ≤ kmax := by
        induction e₀ using Sym2.ind with | _ a b =>
        have hab : F.Adj a b := mem_edgeFinset.mp he₀
        have h1 : 1 ∈ Lset := ⟨a, b, Walk.cons hab Walk.nil,
          Walk.IsPath.cons Walk.IsPath.nil (by simp [hab.ne]), rfl⟩
        exact le_csSup hbdd_Lset h1
      rcases hkmax_mem with ⟨u, w, p, hp, hplen⟩
      have huw : u ≠ w := by
        intro h; subst h
        have hnil : p = Walk.nil := by
          cases p with
          | nil => rfl
          | cons h p' => exfalso; exact ((Walk.cons_isPath_iff h p').mp hp).2 (Walk.end_mem_support p')
        subst hnil; simp at hplen; omega
      -- Both endpoints `u` and `w` of a maximum-length path in an acyclic graph have degree 1!
      have hdeg_end : ∀ {a b : V} (q : F.Walk a b), q.IsPath → q.length = kmax → a ≠ b →
          F.degree a = 1 := by
        intro a b q hq hqlen hab
        have hnil : ¬q.Nil := fun h => hab (Walk.Nil.eq h)
        have hsnd_adj : F.Adj a q.snd := q.adj_snd hnil
        have hnbr_eq : F.neighborFinset a = {q.snd} := by
          ext x
          simp only [mem_neighborFinset, Finset.mem_singleton]
          constructor
          · intro hax
            by_contra hx_ne
            by_cases hx_sup : x ∈ q.support
            · -- `x ∈ q.support`, `x ≠ a`, `x ≠ q.snd`: then `cons hax (q.takeUntil x).reverse` is a cycle!
              let r := (q.takeUntil x hx_sup).reverse
              have hr_path : r.IsPath := (hq.takeUntil hx_sup).reverse
              have hax_not_r : s(a, x) ∉ r.edges := by
                intro hmem
                have hmem' : s(a, x) ∈ (q.takeUntil x hx_sup).edges := by
                  rwa [Walk.edges_reverse, List.mem_reverse] at hmem
                -- Since `q.takeUntil x` starts at `a` with edge `s(a, q.snd)` (and is a path!),
                -- its ONLY edge incident to `a` is `s(a, q.snd)`!
                have hsub_adj : (q.takeUntil x hx_sup).toSubgraph.Adj a x :=
                  (Walk.mem_edges_toSubgraph _).mpr hmem'
                have hq_adj : q.toSubgraph.Adj a x := by
                  have hsub := Walk.edges_takeUntil_subset_edges q hx_sup hmem'
                  exact (Walk.mem_edges_toSubgraph q).mpr hsub
                have hx_mem_ns : x ∈ q.toSubgraph.neighborSet a := hq_adj
                rw [hq.neighborSet_toSubgraph_startpoint hnil, Set.mem_singleton_iff] at hx_mem_ns
                exact hx_ne hx_mem_ns
              have hcyc : (Walk.cons hax r).IsCycle :=
                (Walk.cons_isCycle_iff r hax).mpr ⟨hr_path, hax_not_r⟩
              exact hacyc (Walk.cons hax r) hcyc
            · -- `x ∉ q.support`: `Walk.cons hax.symm q` has length `kmax + 1`, contradicting maximality!
              have hlonger : kmax + 1 ∈ Lset :=
                ⟨x, b, Walk.cons hax.symm q, (Walk.cons_isPath_iff hax.symm q).mpr ⟨hq, hx_sup⟩,
                  by simp [hqlen]⟩
              have hle := le_csSup hbdd_Lset hlonger
              omega
          · rintro rfl; exact hsnd_adj
        rw [← F.card_neighborFinset_eq_degree, hnbr_eq, Finset.card_singleton]
      have hdeg_u : F.degree u = 1 := hdeg_end p hp hplen huw
      have hdeg_w : F.degree w = 1 := hdeg_end p.reverse hp.reverse (by simp [hplen]) huw.symm
      -- Delete `p.toSubgraph.edgeSet` from `F`!
      let F' := delEdges F p.toSubgraph.edgeSet
      have hF'_le : F' ≤ F := delEdges_le F _
      have hF'_acyc : F'.IsAcyclic := delEdges_isAcyclic hacyc _
      have hF'_lt : F'.edgeFinset.card < m := by
        rw [← hm]
        have hnil : ¬p.Nil := fun h => huw (Walk.Nil.eq h)
        exact card_edgeFinset_delEdges_lt F p.toSubgraph.edgeSet (e := s(u, p.snd))
          (p.adj_snd hnil) (p.toSubgraph_adj_snd hnil)
      obtain ⟨L', hL'_dec, hL'_end⟩ := ih F'.edgeFinset.card hF'_lt F' rfl hF'_acyc
      let P : PathPiece F := ⟨u, w, p, hp, huw⟩
      let L : List (PathPiece F) := P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))
      refine ⟨L, ⟨?_, ?_⟩, ?_⟩
      · -- `PairwiseEdgeDisj L`
        rw [PairwiseEdgeDisj, List.pairwise_cons]
        refine ⟨?_, hL'_dec.1.map (homLe hF'_le) (homLe_injective hF'_le)⟩
        intro Q hQ
        rw [List.mem_map] at hQ
        rcases hQ with ⟨Q', hQ', rfl⟩
        rw [PathPiece.map_edgeSet, Set.disjoint_left]
        rintro e heP ⟨e₀, he₀, rfl⟩
        have he₀' : e₀ ∈ F'.edgeSet := by
          rw [← hL'_dec.2]
          exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
        rw [delEdges_edgeSet] at he₀'
        have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
          induction e₀ using Sym2.ind with | _ a b => rfl
        rw [heq] at heP
        exact he₀'.2 heP
      · -- `edgeUnion L = F.edgeSet`
        ext e
        simp only [L, edgeUnion, List.mem_cons, Set.mem_iUnion, exists_prop]
        constructor
        · rintro ⟨Q, rfl | hQm, heQ⟩
          · exact p.toSubgraph.edgeSet_subset heQ
          · rw [List.mem_map] at hQm
            rcases hQm with ⟨Q', hQ', rfl⟩
            rw [PathPiece.map_edgeSet] at heQ
            rcases heQ with ⟨e₀, he₀, rfl⟩
            have he₀' : e₀ ∈ F'.edgeSet := by
              rw [← hL'_dec.2]; exact Set.mem_iUnion₂.mpr ⟨Q', hQ', he₀⟩
            have heq : Sym2.map (homLe hF'_le) e₀ = e₀ := by
              induction e₀ using Sym2.ind with | _ a b => rfl
            rw [heq]
            exact (delEdges_edgeSet F _ ▸ he₀').1
        · intro heF
          by_cases hep : e ∈ p.toSubgraph.edgeSet
          · exact ⟨P, Or.inl rfl, hep⟩
          · have heF' : e ∈ F'.edgeSet := by rw [delEdges_edgeSet]; exact ⟨heF, hep⟩
            rw [← hL'_dec.2] at heF'
            rcases Set.mem_iUnion₂.mp heF' with ⟨Q', hQ', heQ'⟩
            refine ⟨Q'.map (homLe hF'_le) (homLe_injective hF'_le),
              Or.inr (List.mem_map.mpr ⟨Q', hQ', rfl⟩), ?_⟩
            rw [PathPiece.map_edgeSet]
            refine ⟨e, heQ', ?_⟩
            induction e using Sym2.ind with | _ a b => rfl
      · -- `endCount L v = if Odd (F.degree v) then 1 else 0`
        intro v
        have hmap_end : endCount (L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le))) v =
            endCount L' v := by
          have h := endCount_map_apply (homLe hF'_le) (homLe_injective hF'_le) L' v
          exact h
        rw [show L = P :: L'.map (PathPiece.map (homLe hF'_le) (homLe_injective hF'_le)) from rfl,
          endCount_cons, hmap_end, hL'_end v]
        have hdeg_rel : F'.degree v + (incEdges p.toSubgraph v).card = F.degree v :=
          degree_delEdges_subgraph F p.toSubgraph v
        by_cases hvu : v = u
        · subst hvu
          have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
            card_incEdges_startpoint_of_isPath hp huw
          have hF'0 : F'.degree v = 0 := by omega
          simp [P, hdeg_u, hF'0]
        · by_cases hvw : v = w
          · subst hvw
            have hinc1 : (incEdges p.toSubgraph v).card = 1 :=
              card_incEdges_endpoint_of_isPath hp huw
            have hF'0 : F'.degree v = 0 := by omega
            simp [P, hdeg_w, hF'0]
          · have hev_inc : Even (incEdges p.toSubgraph v).card :=
              even_incEdges_of_isPath_of_ne_endpoints hp hvu hvw
            have hodd_iff : Odd (F'.degree v) ↔ Odd (F.degree v) := by
              rcases hev_inc with ⟨r, hr⟩
              constructor <;> rintro ⟨t, ht⟩
              · exact ⟨t + r, by omega⟩
              · exact ⟨t - r, by omega⟩
            simp [P, hvu, hvw, hodd_iff]

/- ## 2. Lemma 2: Atomic Half-Path Rotation (`flip_half_path`) -/

/-- Orientation-free specification that `w` is the unique first neighbor of `p` along the
subpath of `Q` from `p` toward endpoint `v` (with `z` being the other endpoint of `Q`). -/
private def IsFirstStepFrom {V : Type*} {G : SimpleGraph V}
    (Q : PathPiece G) (p v w : V) : Prop :=
  ∃ (z : V) (qL : G.Walk z p) (h : G.Adj p w) (qR' : G.Walk w v),
    (qL.append (Walk.cons h qR')).IsPath ∧
    ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
    Q.walk.toSubgraph.edgeSet = (qL.append (Walk.cons h qR')).toSubgraph.edgeSet ∧
    (∀ u, u ∈ Q.walk.support ↔ u ∈ (qL.append (Walk.cons h qR')).support)

private lemma isFirstStepFrom_edge_mem {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    s(p, w) ∈ Q.walk.toSubgraph.edgeSet := by
  rcases h with ⟨z, qL, hadj, qR', _, _, hE, _⟩
  rw [hE, Walk.mem_edges_toSubgraph, Walk.edges_append, List.mem_append]
  right
  simp

private lemma isFirstStepFrom_ne {V : Type*} {G : SimpleGraph V}
    {Q : PathPiece G} {p v w : V} (h : IsFirstStepFrom Q p v w) :
    p ≠ w ∧ p ≠ v := by
  rcases h with ⟨z, qL, hadj, qR', hpath, _, _, _⟩
  refine ⟨hadj.ne, ?_⟩
  have hR : (Walk.cons hadj qR').IsPath := hpath.of_append_right
  intro hpv; subst hpv
  exact ((Walk.cons_isPath_iff hadj qR').mp hR).2 (Walk.end_mem_support qR')

/-- Existence of the unique first step from `p` toward endpoint `v` whenever `p ∈ Q.walk.support`
and `p ≠ v`. -/
private lemma exists_isFirstStepFrom {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p v : V}
    (hv : v = Q.fst ∨ v = Q.snd) (hp : p ∈ Q.walk.support) (hpv : p ≠ v) :
    ∃ w : V, IsFirstStepFrom Q p v w := by
  -- Orient `Q` to end at `v`:
  have horient : ∃ (z : V) (q : G.Walk z v),
      q.IsPath ∧
      ((Q.fst = z ∧ Q.snd = v) ∨ (Q.fst = v ∧ Q.snd = z)) ∧
      Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
      (∀ u, u ∈ Q.walk.support ↔ u ∈ q.support) := by
    rcases hv with rfl | rfl
    · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
        congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm, by simp [Walk.support_reverse]⟩
    · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, fun _ => Iff.rfl⟩
  rcases horient with ⟨z, q, hq, hends, hE, hS⟩
  have hpq : p ∈ q.support := (hS p).mp hp
  let qL := q.takeUntil p hpq
  let qR := q.dropUntil p hpq
  have hspec : qL.append qR = q := q.take_spec hpq
  cases hqR : qR with
  | nil =>
    exact absurd (Walk.Nil.eq (hqR ▸ Walk.Nil.nil)) hpv
  | @cons _ w _ hadj qR' =>
    refine ⟨w, z, qL, hadj, qR', ?_, hends, ?_, ?_⟩
    · rwa [← hqR, hspec]
    · rw [hE, ← hqR, hspec]
    · intro u; rw [hS u, ← hqR, hspec]

/-- Same-path injectivity: if `IsFirstStepFrom Q p v₁ w` and `IsFirstStepFrom Q p v₂ w` for the
SAME path `Q`, then `v₁ = v₂`! (Because the two halves of `Q` at `p` are edge-disjoint!) -/
private lemma isFirstStepFrom_same_path_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {Q : PathPiece G} {p v₁ v₂ w : V}
    (h1 : IsFirstStepFrom Q p v₁ w) (h2 : IsFirstStepFrom Q p v₂ w) :
    v₁ = v₂ := by
  by_contra hne
  rcases h1 with ⟨z₁, qL₁, hadj₁, qR₁', hp1, hends1, hE1, _⟩
  rcases h2 with ⟨z₂, qL₂, hadj₂, qR₂', hp2, hends2, hE2, _⟩
  -- Since `v₁ ≠ v₂` and both are in `{Q.fst, Q.snd}`, we have `z₁ = v₂` and `z₂ = v₁`!
  have hz1 : z₁ = v₂ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h1a.symm.trans h2a
    · exact h1b.symm.trans h2b
    · exact absurd (h1a.symm.trans h2a) hne
  -- Both `q₁ := qL₁.append (cons hadj₁ qR₁')` and `q₂ := (qL₂.append (cons hadj₂ qR₂')).reverse`
  -- are simple paths from `z₁ = v₂` to `v₁` with the EXACT SAME edgeSet `Q.walk.toSubgraph.edgeSet`!
  -- Wait: even simpler! In `Q.walk.toSubgraph`, deleting edge `s(p, w)` splits `Q` into two
  -- connected components: `qL₁` (containing `z₁ = v₂` and `p`) and `qR₁'` (containing `w` and `v₁`)!
  -- So `v₁` is reachable from `w` without using `s(p, w)`, AND `v₂` is reachable from `p` without
  -- using `s(p, w)` — wait: `qR₂'` ALSO connects `w` to `v₂` without using `s(p, w)`!
  -- Together `qL₁` (from `v₂` to `p`) + `qR₂'.reverse` (from `v₂` to `w`) + `s(p, w)` would be
  -- impossible because `Q.walk.toSubgraph` is a TREE (acyclic)!!
  -- Even simpler: in `Q.walk.toSubgraph` (which is acyclic since `Q.isPath`), `qL₁` and `qR₂'`
  -- give TWO walks from `v₂` to `p` in `Q.toSubgraph` — one NOT using `s(p, w)` (`qL₁`) and one
  -- USING `s(p, w)` (`(Walk.cons hadj₂ qR₂').reverse`)!
  let Gq := Q.walk.toSubgraph.coe
  -- Lift any walk `r` with `r.edgeSet ⊆ Q.walk.toSubgraph.edgeSet` into `Q.walk.toSubgraph`!
  -- Better yet: in `G`, prove directly that `qL₁.toSubgraph.edgeSet` and `(cons hadj₁ qR₁').toSubgraph.edgeSet`
  -- partition `Q.walk.toSubgraph.edgeSet`, and every walk in `Q.walk.toSubgraph` from `p` starting
  -- with `s(p, w)` MUST stay inside `(cons hadj₁ qR₁')`!
  -- Wait: EVEN SIMPLER (5 lines!!): `q₁.toSubgraph` is the SAME subgraph as `q₂.reverse.toSubgraph`,
  -- and a simple path's walk is UNIQUELY determined by its endpoints and edgeSet!
  have huniq : ∀ {a b : V} (r₁ r₂ : G.Walk a b), r₁.IsPath → r₂.IsPath →
      r₁.toSubgraph.edgeSet = r₂.toSubgraph.edgeSet → r₁ = r₂ := by
    intro a b r₁
    induction r₁ with
    | @nil a =>
      intro r₂ _ _ hEq
      cases r₂ with
      | nil => rfl
      | @cons _ mid _ h r₂' =>
        exfalso
        have hmem : s(a, mid) ∈ (Walk.cons h r₂').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [← hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
    | @cons a mid₁ _ h₁ r₁' ih =>
      intro r₂ hr₁ hr₂ hEq
      cases r₂ with
      | nil =>
        exfalso
        have hmem : s(a, mid₁) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_nil] at hmem
        exact List.not_mem_nil hmem
      | @cons _ mid₂ _ h₂ r₂' =>
        have h1_iff := (Walk.cons_isPath_iff h₁ r₁').mp hr₁
        have h2_iff := (Walk.cons_isPath_iff h₂ r₂').mp hr₂
        have hmem2 : s(a, mid₂) ∈ (Walk.cons h₁ r₁').toSubgraph.edgeSet := by
          rw [hEq, Walk.mem_edges_toSubgraph, Walk.edges_cons]; exact List.mem_cons_self
        rw [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons] at hmem2
        have hmid : mid₁ = mid₂ := by
          rcases hmem2 with heq | hmem_r1'
          · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h.symm
            · exact absurd h h₁.ne
          · exfalso; exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hmem_r1')
        subst hmid
        have hEq' : r₁'.toSubgraph.edgeSet = r₂'.toSubgraph.edgeSet := by
          ext e
          have hnot1 : s(a, mid₁) ∉ r₁'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h1_iff.2 (Walk.fst_mem_support_of_mem_edges r₁' hm)
          have hnot2 : s(a, mid₁) ∉ r₂'.toSubgraph.edgeSet := by
            intro hm; rw [Walk.mem_edges_toSubgraph] at hm
            exact h2_iff.2 (Walk.fst_mem_support_of_mem_edges r₂' hm)
          have hce1 : (Walk.cons h₁ r₁').toSubgraph.edgeSet = insert s(a, mid₁) r₁'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hce2 : (Walk.cons h₂ r₂').toSubgraph.edgeSet = insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            ext x; simp only [Walk.mem_edges_toSubgraph, Walk.edges_cons, List.mem_cons, Set.mem_insert_iff]
          have hmem_iff : e ∈ insert s(a, mid₁) r₁'.toSubgraph.edgeSet ↔
              e ∈ insert s(a, mid₁) r₂'.toSubgraph.edgeSet := by
            rw [← hce1, ← hce2, hEq]
          by_cases he : e = s(a, mid₁)
          · subst he; exact iff_of_false hnot1 hnot2
          · simpa [Set.mem_insert_iff, he] using hmem_iff
        exact congrArg (Walk.cons h₁) (ih r₂' h1_iff.1 h2_iff.1 hEq')
  subst hz1
  have hz2 : z₂ = v₁ := by
    rcases hends1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hends2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact absurd (h1b.symm.trans h2b) hne
    · exact h2b.symm.trans h1b
    · exact h2a.symm.trans h1a
    · exact absurd (h1a.symm.trans h2a) hne
  subst hz2
  have hEq_walks : qL₁.append (Walk.cons hadj₁ qR₁') =
      (qL₂.append (Walk.cons hadj₂ qR₂')).reverse := by
    apply huniq _ _ hp1 hp2.reverse
    rw [Walk.toSubgraph_reverse, ← hE1, ← hE2]
  have h1_edges := hp1.isTrail.edges_nodup
  rw [Walk.edges_append, List.nodup_append] at h1_edges
  have hp_in_q1 : p ∈ (qL₁.append (Walk.cons hadj₁ qR₁')).support := by
    rw [Walk.support_append]; exact List.mem_append_left _ (Walk.end_mem_support qL₁)
  have htake1 : (qL₁.append (Walk.cons hadj₁ qR₁')).takeUntil p hp_in_q1 = qL₁ :=
    takeUntil_append_left_end qL₁ (Walk.cons hadj₁ qR₁') (Walk.IsPath.of_append_left hp1) hp_in_q1
  have hp_in_q2r : p ∈ (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.support := by
    rw [← hEq_walks]; exact hp_in_q1
  have htake2 : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse.takeUntil p hp_in_q2r =
      (Walk.cons hadj₂ qR₂').reverse := by
    have hr_eq : (qL₂.append (Walk.cons hadj₂ qR₂')).reverse =
        (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse := Walk.reverse_append _ _
    have : ∀ (r : G.Walk z₁ z₂) (hr : r = (Walk.cons hadj₂ qR₂').reverse.append qL₂.reverse)
        (hpr : p ∈ r.support), r.takeUntil p hpr = (Walk.cons hadj₂ qR₂').reverse := by
      intro r hr hpr; subst hr
      exact takeUntil_append_left_end _ _ (Walk.IsPath.of_append_right hp2).reverse hpr
    exact this _ hr_eq hp_in_q2r
  have hqL1_eq : qL₁ = (Walk.cons hadj₂ qR₂').reverse := by
    have : ∀ (r₁ r₂ : G.Walk z₁ z₂) (heq : r₁ = r₂) (h1 : p ∈ r₁.support) (h2 : p ∈ r₂.support),
        r₁.takeUntil p h1 = r₂.takeUntil p h2 := by
      intro r₁ r₂ heq h1 h2; subst heq; rfl
    rw [← htake1, ← htake2]
    exact this _ _ hEq_walks hp_in_q1 hp_in_q2r
  have hmem_qL1 : s(p, w) ∈ qL₁.edges := by
    rw [hqL1_eq, Walk.edges_reverse, List.mem_reverse, Walk.edges_cons]
    exact List.mem_cons_self
  have hmem_qR1 : s(p, w) ∈ (Walk.cons hadj₁ qR₁').edges := List.mem_cons_self
  exact h1_edges.2.2 _ hmem_qL1 _ hmem_qR1 rfl

/-- **Lemma 2 (`flip_half_path`)**:
Given a simple path `Q` with `IsFirstStepFrom Q p y w₁`, `G.Adj p y`, and
`s(p, y) ∉ Q.walk.toSubgraph.edgeSet`, produces a simple path `Q' : PathPiece G` such that:
1. `Q'` has the same vertex set (`∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support`),
2. `Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)})`,
3. `Q'` replaces endpoint `y` by `w₁` while keeping the other endpoint `z` fixed,
4. For the OTHER endpoint `z` of `Q` (with `z ≠ y`), if `IsFirstStepFrom Q p z w₂`, then
   `IsFirstStepFrom Q' p z w₂` STILL HOLDS! -/
private theorem flip_half_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (Q : PathPiece G) {p y w₁ : V}
    (hstep : IsFirstStepFrom Q p y w₁)
    (hpy : G.Adj p y) (hpy_not : s(p, y) ∉ Q.walk.toSubgraph.edgeSet) :
    ∃ (z : V) (Q' : PathPiece G),
      ((Q.fst = z ∧ Q.snd = y) ∨ (Q.fst = y ∧ Q.snd = z)) ∧
      Q'.fst = z ∧ Q'.snd = w₁ ∧
      (∀ u, u ∈ Q'.walk.support ↔ u ∈ Q.walk.support) ∧
      Q'.walk.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) ∧
      (∀ w₂ : V, IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂) := by
  rcases hstep with ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
  have hqL_path : qL.IsPath := hpath.of_append_left
  have hqR_path : (Walk.cons h_pw₁ qR').IsPath := hpath.of_append_right
  have hqR_iff := (Walk.cons_isPath_iff h_pw₁ qR').mp hqR_path
  have hqR'_path : qR'.IsPath := hqR_iff.1
  have hp_not_qR' : p ∉ qR'.support := hqR_iff.2
  -- Build the flipped right half `qR_flip := Walk.cons hpy qR'.reverse : G.Walk p w₁`!
  let qR_flip : G.Walk p w₁ := Walk.cons hpy qR'.reverse
  have hqR_flip_path : qR_flip.IsPath :=
    (Walk.cons_isPath_iff hpy qR'.reverse).mpr ⟨hqR'_path.reverse, by simpa [Walk.support_reverse] using hp_not_qR'⟩
  have hnd_orig := hpath.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd_orig
  have hdisj_sup : qL.support.Disjoint qR_flip.support.tail := by
    intro u huL huR
    simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at huR
    exact hnd_orig.2.2 u huL u (by simpa [Walk.support_cons] using huR) rfl
  let q' : G.Walk z w₁ := qL.append qR_flip
  have hq'_path : q'.IsPath := isPath_append_of_disjoint hqL_path hqR_flip_path hdisj_sup
  have hzw₁ : z ≠ w₁ := by
    intro h; subst h
    have hw1_in_tail : z ∈ qR_flip.support.tail := by
      simp only [qR_flip, Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse]
      exact Walk.start_mem_support qR'
    exact hdisj_sup (Walk.start_mem_support qL) hw1_in_tail
  let Q' : PathPiece G := ⟨z, w₁, q', hq'_path, hzw₁⟩
  -- Edge set identity:
  have hq'_edges : q'.toSubgraph.edgeSet = insert s(p, y) (Q.walk.toSubgraph.edgeSet \ {s(p, w₁)}) := by
    have hnd_e := hpath.isTrail.edges_nodup
    rw [Walk.edges_append, Walk.edges_cons, List.nodup_append] at hnd_e
    have hpw1_not_qL : s(p, w₁) ∉ qL.edges :=
      fun hm => hnd_e.2.2 _ hm _ List.mem_cons_self rfl
    have hpw1_not_qR' : s(p, w₁) ∉ qR'.edges := (List.nodup_cons.mp hnd_e.2.1).1
    ext e
    rw [hE]
    simp only [q', qR_flip, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Walk.mem_edges_toSubgraph, Walk.edges_append, Walk.edges_cons, Walk.edges_reverse,
      List.mem_append, List.mem_cons, List.mem_reverse]
    constructor
    · rintro (hL | rfl | hR)
      · exact Or.inr ⟨Or.inl hL, fun heq => hpw1_not_qL (heq ▸ hL)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inr hR), fun heq => hpw1_not_qR' (heq ▸ hR)⟩
    · rintro (rfl | ⟨hL | rfl | hR, hne⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hL
      · exact absurd rfl hne
      · exact Or.inr (Or.inr hR)
  -- Support identity:
  have hq'_sup : ∀ u, u ∈ q'.support ↔ u ∈ Q.walk.support := by
    intro u
    rw [hS u]
    simp only [q', qR_flip, Walk.support_append, Walk.support_cons, List.tail_cons,
      Walk.support_reverse, List.mem_append, List.mem_reverse]
  refine ⟨z, Q', hends, rfl, rfl, hq'_sup, hq'_edges, ?_⟩
  -- Property 4: `IsFirstStepFrom Q p z w₂ → IsFirstStepFrom Q' p z w₂`!
  intro w₂ hstep2
  have hpz : p ≠ z := (isFirstStepFrom_ne hstep2).2
  -- Since `p ≠ z`, `qL.reverse : G.Walk p z` is non-nil: write `qL.reverse = Walk.cons h_pz₁ qL'`!
  cases hqLr : qL.reverse with
  | nil => exact absurd (Walk.Nil.eq (hqLr ▸ Walk.Nil.nil)) hpz
  | @cons _ z₁ _ h_pz₁ qL' =>
    -- Show `IsFirstStepFrom Q p z z₁` holds (so `w₂ = z₁` by uniqueness, or actually `IsFirstStepFrom`
    -- is uniquely determined by `Q, p, z` since `s(p, w₂)` is the unique edge of `qL` at `p`!)
    have hrev_orig : (qL.append (Walk.cons h_pw₁ qR')).reverse =
        (Walk.cons h_pw₁ qR').reverse.append (Walk.cons h_pz₁ qL') := by
      rw [Walk.reverse_append, hqLr]
    have hrev_new : q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL') := by
      dsimp only [q']; rw [Walk.reverse_append, hqLr]
    -- Show `w₂ = z₁`! Since `IsFirstStepFrom Q p z w₂` gives `s(p, w₂) ∈ Q.walk.toSubgraph.edgeSet`,
    -- and `p` has only TWO incident edges in `Q.walk.toSubgraph`: `s(p, w₁)` (in `qR`) and `s(p, z₁)` (in `qL`)!
    have hw2_eq : w₂ = z₁ := by
      have hm2 := isFirstStepFrom_edge_mem hstep2
      rw [hE, Walk.mem_edges_toSubgraph, ← List.mem_reverse, ← Walk.edges_reverse, hrev_orig] at hm2
      -- Look at `s(p, w₂) ∈ (qR.reverse.append (cons h_pz₁ qL')).edges`:
      -- It CANNOT be `s(p, w₁)` (else `IsFirstStepFrom Q p y w₁` and `IsFirstStepFrom Q p z w₁` would
      -- force `y = z`, contradicting `Q.ne_ends`!)
      have hne_yz : y ≠ z := by
        rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Q.ne_ends.symm
        · exact Q.ne_ends
      have hw2_ne_w1 : w₂ ≠ w₁ := by
        intro heq; subst heq
        have hstep1 : IsFirstStepFrom Q p y w₂ := ⟨z, qL, h_pw₁, qR', hpath, hends, hE, hS⟩
        exact hne_yz (isFirstStepFrom_same_path_eq hstep1 hstep2)
      -- Every edge incident to `p` in `qL.append (cons h_pw₁ qR')` is either `s(p, w₁)` or `s(p, z₁)`!
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse,
        Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hm2
      rcases hm2 with (heq | hm_qR') | (heq | hm_qL')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h hw2_ne_w1
        · exact absurd h h_pw₁.ne
      · exfalso; exact hp_not_qR' (Walk.fst_mem_support_of_mem_edges qR' hm_qR')
      · simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
        rcases heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd h h_pz₁.ne
      · exfalso
        have hqL_rev_path : (Walk.cons h_pz₁ qL').IsPath := hqLr ▸ hqL_path.reverse
        exact ((Walk.cons_isPath_iff h_pz₁ qL').mp hqL_rev_path).2
          (Walk.fst_mem_support_of_mem_edges qL' hm_qL')
    subst hw2_eq
    -- Now `q'.reverse = qR_flip.reverse.append (Walk.cons h_pz₁ qL')` directly witnesses `IsFirstStepFrom Q' p z w₂`!
    refine ⟨w₁, qR_flip.reverse, h_pz₁, qL', ?_, Or.inr ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [← hrev_new]; exact hq'_path.reverse
    · change q'.toSubgraph.edgeSet = _
      rw [← hrev_new, Walk.toSubgraph_reverse]
    · intro u
      change u ∈ q'.support ↔ _
      rw [← hrev_new, Walk.support_reverse, List.mem_reverse]

/- ## 3. Lemma 3: Inductive Chain Absorption (`absorb_chain`) -/

/-- **Lemma 3 (`absorb_chain`)**:
Given a pairwise edge-disjoint path list `L`, pivot `p : V`, a `Nodup` chain `w : Fin (m + 1) → V`
in `V \ {p}` with `s(p, w 0) ∈ G.edgeSet \ edgeUnion L`, and indices `idx : Fin (m + 1) → Fin L.length`
satisfying the pivot-chain invariant:
- for all `i`, `w i` is an endpoint of `L[idx i]`,
- for `i < m`, `IsFirstStepFrom (L[idx i]) p (w i) (w (i + 1))`,
- for `i = m`, `p ∉ (L[idx m]).walk.support`,
there exists `L' : List (PathPiece G)` with `L'.length = L.length`, `PairwiseEdgeDisj L'`,
`edgeUnion L' = insert s(p, w 0) (edgeUnion L)`, `endCount L' p = endCount L p + 1`,
`endCount L' (w 0) = endCount L (w 0) - 1`, and `endCount L' v = endCount L v` for all `v ∉ {p, w 0}`! -/
private theorem absorb_chain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (m : ℕ) :
    ∀ (L : List (PathPiece G)) (_hL : PairwiseEdgeDisj L)
      (p : V) (w : Fin (m + 1) → V) (idx : Fin (m + 1) → Fin L.length),
      Function.Injective w →
      (∀ i, w i ≠ p) →
      G.Adj p (w 0) →
      s(p, w 0) ∉ edgeUnion L →
      (∀ i : Fin (m + 1), w i = (L[idx i]).fst ∨ w i = (L[idx i]).snd) →
      (∀ (i : Fin m), IsFirstStepFrom (L[idx i.castSucc]) p (w i.castSucc) (w i.succ)) →
      p ∉ (L[idx (Fin.last m)]).walk.support →
      ∃ L' : List (PathPiece G),
        L'.length = L.length ∧
        PairwiseEdgeDisj L' ∧
        edgeUnion L' = insert s(p, w 0) (edgeUnion L) ∧
        endCount L' p = endCount L p + 1 ∧
        endCount L' (w 0) + 1 = endCount L (w 0) ∧
        (∀ v : V, v ≠ p → v ≠ w 0 → endCount L' v = endCount L v) := by
  induction m with
  | zero =>
    intro L hL p w idx _ hne_p hadj hnot hends _ hp_not
    -- Base case `m = 0`: extend `Q := L[idx 0]` by the single edge `s(w 0, p)`!
    let i0 : Fin L.length := idx 0
    let Q : PathPiece G := L[i0.val]
    have hQ_end : w 0 = Q.fst ∨ w 0 = Q.snd := hends 0
    have hp_not_Q : p ∉ Q.walk.support := hp_not
    -- Orient `Q` to end at `w 0`:
    have horient_gen : ∀ (Q : PathPiece G) (x : V), (x = Q.fst ∨ x = Q.snd) → p ∉ Q.walk.support →
        ∃ (z : V) (q : G.Walk z x),
          q.IsPath ∧
          ((Q.fst = z ∧ Q.snd = x) ∨ (Q.fst = x ∧ Q.snd = z)) ∧
          Q.walk.toSubgraph.edgeSet = q.toSubgraph.edgeSet ∧
          p ∉ q.support := by
      intro Q x hx hpnot
      rcases hx with rfl | rfl
      · exact ⟨Q.snd, Q.walk.reverse, Q.isPath.reverse, Or.inr ⟨rfl, rfl⟩,
          congrArg Subgraph.edgeSet (Walk.toSubgraph_reverse Q.walk).symm,
          by simpa [Walk.support_reverse] using hpnot⟩
      · exact ⟨Q.fst, Q.walk, Q.isPath, Or.inl ⟨rfl, rfl⟩, rfl, hpnot⟩
    rcases horient_gen Q (w 0) hQ_end hp_not_Q with ⟨z, q, hq, hQ_ends, hQ_edge, hp_not_q⟩
    have hext := extend_path_by_fresh_vertex q hq hadj.symm hp_not_q
    have hzp : z ≠ p := fun h => hp_not_q (h ▸ Walk.start_mem_support q)
    let Q' : PathPiece G := ⟨z, p, q.concat hadj.symm, hext.1, hzp⟩
    have hQ'_edge : Q'.walk.toSubgraph.edgeSet = insert s(p, w 0) Q.walk.toSubgraph.edgeSet := by
      change (q.concat hadj.symm).toSubgraph.edgeSet = _
      rw [hext.2.2, ← hQ_edge, Sym2.eq_swap]
    let L' := L.set i0.val Q'
    have hL'_disj : PairwiseEdgeDisj L' := by
      apply pairwiseEdgeDisj_set hL i0 Q'
      intro j hji
      rw [hQ'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
    have hL'_union : edgeUnion L' = insert s(p, w 0) (edgeUnion L) := by
      rw [edgeUnion_set L i0 Q' hL, hQ'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff]
      have hQ_sub : Q.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ : e ∈ Q.walk.toSubgraph.edgeSet
      · have heL := hQ_sub heQ
        tauto
      · tauto
    have hQ_iff : ∀ v : V, (v = Q.fst ∨ v = Q.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q.ne_ends
      · rw [← h1, ← h2]; exact Q.ne_ends.symm
    refine ⟨L', List.length_set, hL'_disj, hL'_union, ?_, ?_, ?_⟩
    · have hc := endCount_set L i0 Q' p
      have h1 : ¬(p = Q.fst ∨ p = Q.snd) := by rw [hQ_iff]; push Not; exact ⟨hzp.symm, (hne_p 0).symm⟩
      have h2 : p = Q'.fst ∨ p = Q'.snd := Or.inr rfl
      change endCount L' p + (if p = Q.fst ∨ p = Q.snd then 1 else 0) =
        endCount L p + (if p = Q'.fst ∨ p = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · have hc := endCount_set L i0 Q' (w 0)
      have h1 : w 0 = Q.fst ∨ w 0 = Q.snd := (hQ_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q'.fst ∨ w 0 = Q'.snd) := by
        push Not; exact ⟨hne_zw0.symm, hne_p 0⟩
      change endCount L' (w 0) + (if w 0 = Q.fst ∨ w 0 = Q.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q'.fst ∨ w 0 = Q'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc
      omega
    · intro v hvp hvw0
      have hc := endCount_set L i0 Q' v
      have hiff : (v = Q.fst ∨ v = Q.snd) ↔ (v = Q'.fst ∨ v = Q'.snd) := by
        rw [hQ_iff]; simp only [Q', hvw0, hvp, or_false]
      change endCount L' v + (if v = Q.fst ∨ v = Q.snd then 1 else 0) =
        endCount L v + (if v = Q'.fst ∨ v = Q'.snd then 1 else 0) at hc
      by_cases hvz : v = Q.fst ∨ v = Q.snd
      · have hvz' := hiff.mp hvz
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
      · have hvz' : ¬(v = Q'.fst ∨ v = Q'.snd) := fun h => hvz (hiff.mpr h)
        simp only [hvz, hvz', ↓reduceIte] at hc; omega
  | succ m ih =>
    intro L hL p w idx hw_inj hne_p hadj hnot hends hsteps hp_not
    -- Inductive step `m + 1 ≥ 1`: apply `flip_half_path` to `Q₀ := L[idx 0]`!
    let i0 : Fin L.length := idx 0
    let Q₀ : PathPiece G := L[i0.val]
    have h01_fin : (0 : Fin (m + 2)) ≠ 1 := by intro h; have := congrArg Fin.val h; simp at this
    have hne_01 : w 0 ≠ w 1 := fun h => h01_fin (hw_inj h)
    have hstep0 : IsFirstStepFrom Q₀ p (w 0) (w 1) := hsteps 0
    have hnot_Q0 : s(p, w 0) ∉ Q₀.walk.toSubgraph.edgeSet :=
      fun hm => hnot (Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hm⟩)
    obtain ⟨z, Q₀', hQ0_ends, hQ0'_fst, hQ0'_snd, hQ0'_sup, hQ0'_edge, hQ0'_other⟩ :=
      flip_half_path Q₀ hstep0 hadj hnot_Q0
    let L₁ : List (PathPiece G) := L.set i0.val Q₀'
    have hL₁_len : L₁.length = L.length := List.length_set
    have hpw1_in_Q0 : s(p, w 1) ∈ Q₀.walk.toSubgraph.edgeSet := isFirstStepFrom_edge_mem hstep0
    have hL₁_disj : PairwiseEdgeDisj L₁ := by
      apply pairwiseEdgeDisj_set hL i0 Q₀'
      intro j hji
      rw [hQ0'_edge, Set.disjoint_insert_left]
      refine ⟨?_, ?_⟩
      · intro hm
        exact hnot (Set.mem_iUnion₂.mpr ⟨L[j.val], List.getElem_mem j.isLt, hm⟩)
      · have hd : Disjoint Q₀.walk.toSubgraph.edgeSet (L[j.val]).walk.toSubgraph.edgeSet := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
          · exact List.pairwise_iff_getElem.mp hL i0.val j.val i0.isLt j.isLt hlt
          · exact (List.pairwise_iff_getElem.mp hL j.val i0.val j.isLt i0.isLt hgt).symm
        exact hd.mono_left Set.sdiff_subset
    have hne_edge_10 : s(p, w 1) ≠ s(p, w 0) := by
      intro h
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨_, h'⟩ | ⟨h', _⟩
      · exact hne_01 h'.symm
      · exact absurd h' (hne_p 0).symm
    have hL₁_union : edgeUnion L₁ = insert s(p, w 0) (edgeUnion L \ {s(p, w 1)}) := by
      rw [edgeUnion_set L i0 Q₀' hL, hQ0'_edge]
      ext e
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hQ0_sub : Q₀.walk.toSubgraph.edgeSet ⊆ edgeUnion L :=
        fun x hx => Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hx⟩
      by_cases heQ0 : e ∈ Q₀.walk.toSubgraph.edgeSet
      · have heL := hQ0_sub heQ0
        by_cases he1 : e = s(p, w 1)
        · subst he1
          constructor
          · rintro ((h0 | ⟨_, hne⟩) | ⟨_, hnq⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
            · exact absurd heQ0 hnq
          · rintro (h0 | ⟨_, hne⟩)
            · exact absurd h0 hne_edge_10
            · exact absurd rfl hne
        · exact ⟨fun _ => Or.inr ⟨heL, he1⟩, fun _ => Or.inl (Or.inr ⟨heQ0, he1⟩)⟩
      · by_cases he1 : e = s(p, w 1)
        · subst he1; exact absurd hpw1_in_Q0 heQ0
        · constructor
          · rintro ((h0 | ⟨hQ, _⟩) | ⟨hL', _⟩)
            · exact Or.inl h0
            · exact absurd hQ heQ0
            · exact Or.inr ⟨hL', he1⟩
          · rintro (h0 | ⟨hL', _⟩)
            · exact Or.inl (Or.inl h0)
            · exact Or.inr ⟨hL', heQ0⟩
    have hpw1_adj : G.Adj p (w 1) := Q₀.walk.toSubgraph.adj_sub hpw1_in_Q0
    have hpw1_not_L1 : s(p, w 1) ∉ edgeUnion L₁ := by
      rw [hL₁_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      rintro (heq | ⟨_, hne⟩)
      · exact hne_edge_10 heq
      · exact hne rfl
    let idx' : Fin (m + 1) → Fin L₁.length := fun i => ⟨(idx i.succ).val, by rw [hL₁_len]; exact (idx i.succ).isLt⟩
    let w' : Fin (m + 1) → V := fun i => w i.succ
    have hne_w0_w : ∀ i : Fin (m + 1), w i.succ ≠ w 0 :=
      fun i h => absurd (hw_inj h) (Fin.succ_ne_zero i)
    have hget_fin : ∀ {a b : Fin L.length}, a = b → L[a.val]'a.isLt = L[b.val]'b.isLt := by
      intro a b h; cases h; rfl
    have hidx'_get : ∀ i : Fin (m + 1),
        (idx i.succ = i0 ∧ L₁[idx' i] = Q₀' ∧ w i.succ = z) ∨
        (idx i.succ ≠ i0 ∧ L₁[idx' i] = L[idx i.succ]) := by
      intro i
      by_cases hi : idx i.succ = i0
      · left
        have hval : (idx i.succ).val = i0.val := congrArg Fin.val hi
        have hget : L₁[idx' i] = Q₀' := by
          change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) = Q₀'
          simp [hval]
        have hwz : w i.succ = z := by
          have hend := hends i.succ
          have hgetL : L[idx i.succ] = Q₀ := hget_fin hi
          rw [hgetL] at hend
          rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2] at hend
            exact hend.resolve_right (hne_w0_w i)
          · rw [h1, h2] at hend
            exact hend.resolve_left (hne_w0_w i)
        exact ⟨hi, hget, hwz⟩
      · right
        refine ⟨hi, ?_⟩
        change (L.set i0.val Q₀')[(idx i.succ).val]'(by rw [List.length_set]; exact (idx i.succ).isLt) =
          L[(idx i.succ).val]
        exact List.getElem_set_ne (Fin.val_ne_of_ne hi).symm _
    have h_ih_ends : ∀ i : Fin (m + 1),
        w' i = (L₁[idx' i]).fst ∨ w' i = (L₁[idx' i]).snd := by
      intro i
      rcases hidx'_get i with ⟨_, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget, hQ0'_fst]; exact Or.inl hwz
      · rw [hget]; exact hends i.succ
    have h_ih_steps : ∀ i : Fin m,
        IsFirstStepFrom (L₁[idx' i.castSucc]) p (w' i.castSucc) (w' i.succ) := by
      intro i
      have hstep_i : IsFirstStepFrom (L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt)
          p (w i.succ.castSucc) (w i.succ.succ) := hsteps i.succ
      have hcs : i.castSucc.succ = i.succ.castSucc := (Fin.succ_castSucc i).symm
      have hL_cs : L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt =
          L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt :=
        hget_fin (congrArg idx hcs)
      have hw_cs : w i.castSucc.succ = w i.succ.castSucc := congrArg w hcs
      rcases hidx'_get i.castSucc with ⟨hi, hget, hwz⟩ | ⟨_, hget⟩
      · rw [hget]
        change IsFirstStepFrom Q₀' p (w i.castSucc.succ) (w i.succ.succ)
        rw [hwz]
        apply hQ0'_other
        rw [← hwz]
        have hgetL : L[(idx i.succ.castSucc).val]'(idx i.succ.castSucc).isLt = Q₀ :=
          hL_cs.symm.trans (hget_fin hi)
        rw [hgetL, ← hw_cs] at hstep_i
        exact hstep_i
      · rw [hget]
        change IsFirstStepFrom (L[(idx i.castSucc.succ).val]'(idx i.castSucc.succ).isLt)
          p (w i.castSucc.succ) (w i.succ.succ)
        rw [hL_cs, hw_cs]
        exact hstep_i
    have h_ih_not : p ∉ (L₁[idx' (Fin.last m)]).walk.support := by
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      have hL_last : L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt =
          L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt :=
        hget_fin (congrArg idx hlast)
      rcases hidx'_get (Fin.last m) with ⟨hi, hget, _⟩ | ⟨_, hget⟩
      · rw [hget]
        intro hm
        have hm0 := (hQ0'_sup p).mp hm
        have hgetL : L[(idx (Fin.last (m + 1))).val]'(idx (Fin.last (m + 1))).isLt = Q₀ :=
          hL_last.symm.trans (hget_fin hi)
        rw [← hgetL] at hm0
        exact hp_not hm0
      · rw [hget]
        change p ∉ (L[(idx (Fin.last m).succ).val]'(idx (Fin.last m).succ).isLt).walk.support
        rw [hL_last]; exact hp_not
    obtain ⟨L₂, hL₂_len, hL₂_disj, hL₂_union, hL₂_p, hL₂_w1, hL₂_other⟩ :=
      ih L₁ hL₁_disj p w' idx'
        (fun a b h => Fin.succ_injective _ (hw_inj h))
        (fun i => hne_p i.succ)
        hpw1_adj
        hpw1_not_L1
        h_ih_ends
        h_ih_steps
        h_ih_not
    have hQ0_iff : ∀ v : V, (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = z ∨ v = w 0) := by
      intro v
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2]; exact or_comm
    have hQ0'_iff : ∀ v : V, (v = Q₀'.fst ∨ v = Q₀'.snd) ↔ (v = z ∨ v = w 1) := by
      intro v; rw [hQ0'_fst, hQ0'_snd]
    have hne_zw0 : z ≠ w 0 := by
      rcases hQ0_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← h1, ← h2]; exact Q₀.ne_ends
      · rw [← h1, ← h2]; exact Q₀.ne_ends.symm
    have hne_zw1 : z ≠ w 1 := by rw [← hQ0'_fst, ← hQ0'_snd]; exact Q₀'.ne_ends
    have hend1_w0 : endCount L₁ (w 0) + 1 = endCount L (w 0) := by
      have hc := endCount_set L i0 Q₀' (w 0)
      have h1 : w 0 = Q₀.fst ∨ w 0 = Q₀.snd := (hQ0_iff _).mpr (Or.inr rfl)
      have h2 : ¬(w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd) := by
        rw [hQ0'_iff]; push Not; exact ⟨hne_zw0.symm, hne_01⟩
      change endCount L₁ (w 0) + (if w 0 = Q₀.fst ∨ w 0 = Q₀.snd then 1 else 0) =
        endCount L (w 0) + (if w 0 = Q₀'.fst ∨ w 0 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_w1 : endCount L₁ (w 1) = endCount L (w 1) + 1 := by
      have hc := endCount_set L i0 Q₀' (w 1)
      have h1 : ¬(w 1 = Q₀.fst ∨ w 1 = Q₀.snd) := by
        rw [hQ0_iff]; push Not; exact ⟨hne_zw1.symm, hne_01.symm⟩
      have h2 : w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd := (hQ0'_iff _).mpr (Or.inr rfl)
      change endCount L₁ (w 1) + (if w 1 = Q₀.fst ∨ w 1 = Q₀.snd then 1 else 0) =
        endCount L (w 1) + (if w 1 = Q₀'.fst ∨ w 1 = Q₀'.snd then 1 else 0) at hc
      simp only [h1, h2, ↓reduceIte] at hc; omega
    have hend1_other : ∀ v : V, v ≠ w 0 → v ≠ w 1 → endCount L₁ v = endCount L v := by
      intro v hv0 hv1
      have hc := endCount_set L i0 Q₀' v
      have hiff : (v = Q₀.fst ∨ v = Q₀.snd) ↔ (v = Q₀'.fst ∨ v = Q₀'.snd) := by
        rw [hQ0_iff, hQ0'_iff]; simp [hv0, hv1]
      change endCount L₁ v + (if v = Q₀.fst ∨ v = Q₀.snd then 1 else 0) =
        endCount L v + (if v = Q₀'.fst ∨ v = Q₀'.snd then 1 else 0) at hc
      by_cases hv : v = Q₀.fst ∨ v = Q₀.snd
      · have hv' := hiff.mp hv
        simp only [hv, hv', ↓reduceIte] at hc; omega
      · have hv' : ¬(v = Q₀'.fst ∨ v = Q₀'.snd) := fun h => hv (hiff.mpr h)
        simp only [hv, hv', ↓reduceIte] at hc; omega
    refine ⟨L₂, hL₂_len.trans hL₁_len, hL₂_disj, ?_, ?_, ?_, ?_⟩
    · rw [hL₂_union, hL₁_union]
      ext e
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      have hpw1_in_L : s(p, w 1) ∈ edgeUnion L :=
        Set.mem_iUnion₂.mpr ⟨Q₀, List.getElem_mem i0.isLt, hpw1_in_Q0⟩
      by_cases he : e = s(p, w 1)
      · subst he; exact ⟨fun _ => Or.inr hpw1_in_L, fun _ => Or.inl rfl⟩
      · constructor
        · rintro (h1 | h0 | ⟨hL', _⟩)
          · exact absurd h1 he
          · exact Or.inl h0
          · exact Or.inr hL'
        · rintro (h0 | hL')
          · exact Or.inr (Or.inl h0)
          · exact Or.inr (Or.inr ⟨hL', he⟩)
    · rw [hL₂_p, hend1_other p (hne_p 0).symm (hne_p 1).symm]
    · rw [hL₂_other (w 0) (hne_p 0) hne_01, hend1_w0]
    · intro v hvp hv0
      by_cases hv1 : v = w 1
      · subst hv1
        have h1 : endCount L₂ (w 1) + 1 = endCount L₁ (w 1) := hL₂_w1
        omega
      · rw [hL₂_other v hvp hv1, hend1_other v hv0 hv1]

/- ## 4. Lemma 4: Existence of a Pivot Chain (`exists_pivot_chain`) & Single-Edge Absorption -/

/-- **Lemma 4 (`absorb_uncovered_edge`)**:
Given a pairwise edge-disjoint path list `L`, pivot `p : V`, uncovered edge `s(p, y) ∈ G.edgeSet \ edgeUnion L`,
and `∀ v ≠ p, 1 ≤ endCount L v`, there exists `L' : List (PathPiece G)` absorbing `s(p, y)` with
`L'.length = L.length`, `endCount L' p = endCount L p + 1`, `endCount L' y + 1 = endCount L y`,
and all other `endCount`s unchanged! -/
private theorem absorb_uncovered_edge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L)
    (p y : V) (hpy : G.Adj p y) (hnot : s(p, y) ∉ edgeUnion L)
    (hend_pos : ∀ v : V, v ≠ p → 1 ≤ endCount L v) :
    ∃ L' : List (PathPiece G),
      L'.length = L.length ∧
      PairwiseEdgeDisj L' ∧
      edgeUnion L' = insert s(p, y) (edgeUnion L) ∧
      endCount L' p = endCount L p + 1 ∧
      endCount L' y + 1 = endCount L y ∧
      (∀ v : V, v ≠ p → v ≠ y → endCount L' v = endCount L v) := by
  classical
  -- Step 1: For each `v : {u : V // u ≠ p}`, pick an index `idx v : Fin L.length` with `v` an endpoint!
  have hex_idx : ∀ v : {u : V // u ≠ p}, ∃ i : Fin L.length,
      v.val = (L[i.val]).fst ∨ v.val = (L[i.val]).snd := by
    intro v
    have hpos : 0 < L.countP (fun P => decide (v.val = P.fst ∨ v.val = P.snd)) := by
      have := hend_pos v.val v.property; unfold endCount at this; omega
    obtain ⟨P, hPL, hPv⟩ := List.countP_pos_iff.mp hpos
    rw [List.mem_iff_getElem] at hPL
    rcases hPL with ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, of_decide_eq_true hPv⟩
  choose idx hidx using hex_idx
  -- Step 2: Define partial-injective map `step : {u : V // u ≠ p} → Option {u : V // u ≠ p}`!
  have hex_step : ∀ v : {u : V // u ≠ p},
      ∃ o : Option {u : V // u ≠ p},
        (o = none ∧ p ∉ (L[idx v]).walk.support) ∨
        (∃ w : {u : V // u ≠ p}, o = some w ∧ IsFirstStepFrom (L[idx v]) p v.val w.val) := by
    intro v
    by_cases hp : p ∈ (L[idx v]).walk.support
    · obtain ⟨w, hw⟩ := exists_isFirstStepFrom (L[idx v]) (hidx v) hp v.property.symm
      have hwp : w ≠ p := (isFirstStepFrom_ne hw).1.symm
      exact ⟨some ⟨w, hwp⟩, Or.inr ⟨⟨w, hwp⟩, rfl, hw⟩⟩
    · exact ⟨none, Or.inl ⟨rfl, hp⟩⟩
  choose step hstep using hex_step
  -- Step 3: Prove `y ∉ range step` and partial-injectivity of `step`!
  let y₀ : {u : V // u ≠ p} := ⟨y, hpy.ne.symm⟩
  have hy_not_range : ∀ v, step v ≠ some y₀ := by
    intro v h
    rcases hstep v with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
    · rw [hnone] at h; cases h
    · rw [hsome] at h
      have hwy : w = y₀ := Option.some.inj h
      rw [hwy] at hfs
      exact hnot (Set.mem_iUnion₂.mpr ⟨L[idx v], List.getElem_mem (idx v).isLt, isFirstStepFrom_edge_mem hfs⟩)
  have hstep_inj : ∀ v₁ v₂ w, step v₁ = some w → step v₂ = some w → v₁ = v₂ := by
    intro v₁ v₂ w h1 h2
    rcases hstep v₁ with ⟨hnone, _⟩ | ⟨w₁, hs1, hfs1⟩
    · rw [hnone] at h1; cases h1
    · rcases hstep v₂ with ⟨hnone, _⟩ | ⟨w₂, hs2, hfs2⟩
      · rw [hnone] at h2; cases h2
      · rw [hs1] at h1; rw [hs2] at h2
        have hw1 : w₁ = w := Option.some.inj h1
        have hw2 : w₂ = w := Option.some.inj h2
        subst hw1; subst hw2
        by_cases hidx_eq : idx v₁ = idx v₂
        · have hget : L[idx v₁] = L[idx v₂] := by
            have : ∀ {a b : Fin L.length}, a = b → L[a.val] = L[b.val] := by
              intro a b hab; cases hab; rfl
            exact this hidx_eq
          rw [hget] at hfs1
          exact Subtype.ext (isFirstStepFrom_same_path_eq hfs1 hfs2)
        · exfalso
          have hm1 := isFirstStepFrom_edge_mem hfs1
          have hm2 := isFirstStepFrom_edge_mem hfs2
          have hd : Disjoint (L[idx v₁]).walk.toSubgraph.edgeSet (L[idx v₂]).walk.toSubgraph.edgeSet := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hidx_eq) with hlt | hgt
            · exact List.pairwise_iff_getElem.mp hL (idx v₁).val (idx v₂).val (idx v₁).isLt (idx v₂).isLt hlt
            · exact (List.pairwise_iff_getElem.mp hL (idx v₂).val (idx v₁).val (idx v₂).isLt (idx v₁).isLt hgt).symm
          exact Set.disjoint_left.mp hd hm1 hm2
  -- Step 4: Iterate `step` from `y₀`: `iter 0 = some y₀`, `iter (k + 1) = (iter k).bind step`!
  let iter : ℕ → Option {u : V // u ≠ p} := fun k => Nat.rec (some y₀) (fun _ acc => acc.bind step) k
  have hiter_inj : ∀ i j u, iter i = some u → iter j = some u → i = j := by
    intro i
    induction i with
    | zero =>
      intro j u hi hj
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hi).symm
        subst hu
        change (iter j').bind step = some y₀ at hj
        cases hprev : iter j' with
        | none => rw [hprev] at hj; simp at hj
        | some v => rw [hprev] at hj; exact hy_not_range v hj
    | succ i' ih =>
      intro j u hi hj
      cases j with
      | zero =>
        exfalso
        have hu : u = y₀ := (Option.some.inj hj).symm
        subst hu
        change (iter i').bind step = some y₀ at hi
        cases hprev : iter i' with
        | none => rw [hprev] at hi; simp at hi
        | some v => rw [hprev] at hi; exact hy_not_range v hi
      | succ j' =>
        change (iter i').bind step = some u at hi
        change (iter j').bind step = some u at hj
        cases h1 : iter i' with
        | none => rw [h1] at hi; simp at hi
        | some v₁ =>
          cases h2 : iter j' with
          | none => rw [h2] at hj; simp at hj
          | some v₂ =>
            rw [h1] at hi; rw [h2] at hj
            have hv : v₁ = v₂ := hstep_inj v₁ v₂ u hi hj
            subst hv
            exact congrArg Nat.succ (ih j' v₁ h1 h2)
  have hex_none : ∃ k : ℕ, iter k = none := by
    refine Classical.byContradiction fun hall => ?_
    push Not at hall
    let N := Fintype.card {u : V // u ≠ p}
    have hsome : ∀ i : Fin (N + 1), ∃ u, iter i.val = some u :=
      fun i => Option.ne_none_iff_exists'.mp (hall i.val)
    choose val hval using hsome
    have hlt : Fintype.card {u : V // u ≠ p} < Fintype.card (Fin (N + 1)) := by simp [N]
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt val hlt
    have : a.val = b.val := hiter_inj a.val b.val (val a) (hval a) (heq ▸ hval b)
    exact hab (Fin.ext this)
  let kmin := @Nat.find (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_spec : iter kmin = none :=
    @Nat.find_spec (fun n => iter n = none) (Classical.decPred _) hex_none
  have hkmin_pos : 0 < kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    rw [hk0] at hkmin_spec
    cases hkmin_spec
  let m := kmin - 1
  have hm_succ : m + 1 = kmin := by omega
  have hsome_le : ∀ i : Fin (m + 1), ∃ u : {u : V // u ≠ p}, iter i.val = some u := by
    intro i
    have hlt : i.val < kmin := by omega
    exact Option.ne_none_iff_exists'.mp
      (@Nat.find_min (fun n => iter n = none) (Classical.decPred _) hex_none i.val hlt)
  choose chain hchain using hsome_le
  have hchain0 : (chain 0).val = y := by
    have h0 := hchain 0
    have : chain 0 = y₀ := (Option.some.inj h0).symm
    exact congrArg Subtype.val this
  have habs := absorb_chain m L hL p (fun i => (chain i).val) (fun i => idx (chain i))
    (fun a b h => Fin.ext (hiter_inj a.val b.val (chain a) (hchain a) (Subtype.ext h ▸ hchain b)))
    (fun i => (chain i).property)
    (hchain0.symm ▸ hpy)
    (hchain0.symm ▸ hnot)
    (fun i => hidx (chain i))
    (by
      intro i
      have h1 := hchain i.castSucc
      rw [Fin.val_castSucc] at h1
      have h2 := hchain i.succ
      have hbind : (iter i.val).bind step = some (chain i.succ) := h2
      rw [h1] at hbind
      simp only [Option.bind_some] at hbind
      rcases hstep (chain i.castSucc) with ⟨hnone, _⟩ | ⟨w, hsome, hfs⟩
      · rw [hnone] at hbind; cases hbind
      · rw [hsome] at hbind
        have hw : w = chain i.succ := Option.some.inj hbind
        rwa [← hw])
    (by
      have hm_eq := hchain (Fin.last m)
      rw [Fin.val_last] at hm_eq
      have hlast_none : (iter m).bind step = none := by
        change iter (m + 1) = none; rw [hm_succ]; exact hkmin_spec
      rw [hm_eq] at hlast_none
      simp only [Option.bind_some] at hlast_none
      rcases hstep (chain (Fin.last m)) with ⟨_, hp_not⟩ | ⟨w, hsome, _⟩
      · exact hp_not
      · rw [hsome] at hlast_none; cases hlast_none)
  rw [hchain0] at habs
  exact habs

/- ## 5. Lovász's (1968) All-Odd-Degree Theorem (`lovasz_all_odd`) & `g ≤ 1` Corollary! -/

/-- **Lovász's (1968) All-Odd-Degree Theorem (List/PathPiece form):**
Every finite simple graph `G` in which every vertex has odd degree decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L v = 1` for every `v : V`! -/
private theorem lovasz_all_odd_list {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      (∀ v : V, endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = m → (∀ v : V, Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = Fintype.card V / 2 ∧
        (∀ v : V, endCount L v = 1) from
    this G.edgeFinset.card G rfl hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ hm hodd
    by_cases hacyc : G.IsAcyclic
    · obtain ⟨L, hL, hend, hlen⟩ := forest_path_decomp G hacyc
      have hodd_all : oddVerts G = Finset.univ := by
        ext v; simp [oddVerts, hodd v]
      refine ⟨L, hL, ?_, fun v => by simp [hend v, hodd v]⟩
      rw [hlen, hodd_all, Finset.card_univ]
    · -- `G` contains a simple cycle `c : G.Walk v₀ v₀`!
      rw [SimpleGraph.IsAcyclic] at hacyc
      push Not at hacyc
      rcases hacyc with ⟨v₀, c, hc⟩
      -- Delete `c.toSubgraph.edgeSet` from `G`: still all-odd, strictly fewer edges!
      let G' := delEdges G c.toSubgraph.edgeSet
      have hG'_le : G' ≤ G := delEdges_le G _
      have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
        intro v
        have hrel := degree_delEdges_subgraph G c.toSubgraph v
        have hev := even_incEdges_of_isCycle hc v
        rcases hodd v with ⟨a, ha⟩
        rcases hev with ⟨b, hb⟩
        change (G'.degree v) + (incEdges c.toSubgraph v).card = G.degree v at hrel
        exact ⟨a - b, by omega⟩
      have hG'_lt : G'.edgeFinset.card < m := by
        rw [← hm]
        exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(v₀, c.snd))
          (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
      obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := ih G'.edgeFinset.card hG'_lt G' rfl hG'_odd
      -- Map `L₀'` into `G`:
      let L₀ : List (PathPiece G) :=
        L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
      have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
      have hL₀_disj : PairwiseEdgeDisj L₀ := hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
      have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
        rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
        ext e
        simp only [Set.mem_image]
        constructor
        · rintro ⟨e₀, he₀, rfl⟩
          have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
            induction e₀ using Sym2.ind with | _ a b => rfl
          rwa [heq]
        · intro he
          refine ⟨e, he, ?_⟩
          induction e using Sym2.ind with | _ a b => rfl
      have hL₀_end : ∀ v : V, endCount L₀ v = 1 := by
        intro v
        have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
        exact h.trans (hL₀'_end v)
      let r := c.length
      have hr3 : 3 ≤ r := hc.three_le_length
      have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
          s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
        intro i j hi hj hij
        have hnd := hc.isTrail.edges_nodup
        have hlen_e : c.edges.length = r := Walk.length_edges c
        have hgi : c.edges[i]'(by omega) = s(c.getVert i, c.getVert (i + 1)) :=
          getElem_edges_eq_mk c i (by omega)
        have hgj : c.edges[j]'(by omega) = s(c.getVert j, c.getVert (j + 1)) :=
          getElem_edges_eq_mk c j (by omega)
        rw [← hgi, ← hgj]
        exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
      have hce_in_c : ∀ i : ℕ, i < r → s(c.getVert i, c.getVert (i + 1)) ∈ c.toSubgraph.edgeSet :=
        fun i hi => c.toSubgraph_adj_getVert hi
      have hstep_loop : ∀ k : ℕ, k ≤ r →
          ∃ L : List (PathPiece G),
            L.length = Fintype.card V / 2 ∧
            PairwiseEdgeDisj L ∧
            edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
              {e : Sym2 V | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
            (if k = 0 ∨ k = r then (∀ v : V, endCount L v = 1)
             else endCount L v₀ = 2 ∧ endCount L (c.getVert k) = 0 ∧
               ∀ v : V, v ≠ v₀ → v ≠ c.getVert k → endCount L v = 1) := by
        intro k
        induction k with
        | zero =>
          intro _
          refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
          · rw [hL₀_union]; ext e; simp
          · simp [hL₀_end]
        | succ k ihk =>
          intro hk_le
          obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
          have hk_lt : k < r := by omega
          have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
          have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
            rw [hLk_union, Set.mem_union]
            rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
            · exact hnotc (hce_in_c k hk_lt)
            · exact hce_distinct k i hk_lt (by omega) (by omega) heq
          have hend_pos : ∀ v : V, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
            intro v hvk
            by_cases hk0 : k = 0
            · simp only [hk0, true_or, ↓reduceIte] at hLk_end
              rw [hLk_end v]
            · have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              by_cases hv0 : v = v₀
              · rw [hv0, hLk_end.1]; omega
              · rw [hLk_end.2.2 v hv0 hvk]
          obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
            absorb_uncovered_edge Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
              hadj_k hnot_k hend_pos
          refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
          · rw [hLk'_union, hLk_union]
            ext e
            simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
            constructor
            · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
              · exact Or.inl hdiff
              · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
            · rintro (hdiff | ⟨i, hi, rfl⟩)
              · exact Or.inr (Or.inl hdiff)
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                · exact Or.inl rfl
          · by_cases hk_last : k + 1 = r
            · simp only [hk_last, or_true, ↓reduceIte]
              have hk0 : k ≠ 0 := by omega
              have hkr : k ≠ r := by omega
              simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
              have hgv_end : c.getVert (k + 1) = v₀ := by rw [hk_last]; exact c.getVert_length
              intro v
              by_cases hvk : v = c.getVert k
              · rw [hvk, hLk'_p, hLk_end.2.1]
              · by_cases hv0 : v = v₀
                · subst hv0
                  have h1 : endCount Lk' (c.getVert (k + 1)) + 1 = endCount Lk (c.getVert (k + 1)) := hLk'_y
                  rw [hgv_end, hLk_end.1] at h1; omega
                · have hv_ne_end : v ≠ c.getVert (k + 1) := fun h => hv0 (h.trans hgv_end)
                  rw [hLk'_other v hvk hv_ne_end, hLk_end.2.2 v hv0 hvk]
            · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
              have hk1_lt : k + 1 < r := by omega
              have hne_k1_v0 : c.getVert (k + 1) ≠ v₀ := by
                intro heq
                have := (hc.getVert_endpoint_iff (le_of_lt hk1_lt)).mp heq
                omega
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hgv0 : c.getVert 0 = v₀ := Walk.getVert_zero c
                rw [hgv0] at hLk'_p hLk'_other
                refine ⟨by rw [hLk'_p, hLk_end v₀], ?_, ?_⟩
                · have h1 := hLk'_y; rw [hLk_end (c.getVert 1)] at h1; omega
                · intro v hv0 hv1; rw [hLk'_other v hv0 hv1, hLk_end v]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hne_k_v0 : c.getVert k ≠ v₀ := by
                  intro heq
                  have := (hc.getVert_endpoint_iff (le_of_lt hk_lt)).mp heq
                  omega
                refine ⟨?_, ?_, ?_⟩
                · rw [hLk'_other v₀ hne_k_v0.symm hne_k1_v0.symm, hLk_end.1]
                · have h1 := hLk'_y
                  rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_v0 hadj_k.ne.symm] at h1
                  omega
                · intro v hv0 hv1
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hv0 hvk]
      obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
      simp only [or_true, ↓reduceIte] at hL_end
      refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end⟩
      rw [hL_union]
      ext e
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
        · exact heG
        · exact c.adj_getVert_succ hi
      · intro heG
        by_cases hec : e ∈ c.toSubgraph.edgeSet
        · right
          induction e using Sym2.ind with | _ a b =>
          rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
          rcases hec with ⟨i, heq, hi⟩
          exact ⟨i, hi, heq.symm⟩
        · exact Or.inl ⟨heG, hec⟩

/-- **Lovász's (1968) All-Odd-Degree Theorem (`Finset G.Subgraph` form — closes `R1.H1`!):** -/
private theorem lovasz_all_odd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hodd : ∀ v : V, Odd (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨L, hL, hlen, _⟩ := lovasz_all_odd_list G hodd
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, hCard.trans (le_of_eq hlen)⟩

/-- **Unconditional `PTree` for EVERY All-Odd-Degree Graph** (plugs directly into `C5BlockExt`)! -/
private theorem pTree_of_all_odd {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hodd : ∀ v : W, Odd (B.degree v)) :
    PTree B := by
  obtain ⟨L, hL, hlen, _⟩ := lovasz_all_odd_list B hodd
  exact pTree_of_all_odd_decomp B hodd hL (le_of_eq hlen)

/- === Brick: c6_even_ext.lean === -/

/-
# Unconditional `g = 1, 2, 3` Path Decompositions & `PTree` Theorems (`C6EvenExt`)

Built on top of `C6AllOdd` (`lovasz_all_odd_list`, `absorb_uncovered_edge`) and `C6MinCE`
(`attachLeaf`, `leaf_attachment_endpoint`):

1. `path_decomp_two_even` (`g = 2`, connected): `n / 2` paths with `endCount a = 2`,
   `endCount b = 0`, and `endCount v = 1` for all `v ∉ {a, b}`.
2. `pTree_of_two_even`: Unconditional `PTree B` for every connected graph with 2 even vertices!
3. `lovasz_one_even_list` & `lovasz_one_even` (`g = 1`, any finite graph): `n / 2` paths with
   `endCount z = 0` and `endCount v = 1` for all `v ≠ z`.
4. `pTree_of_one_even`: Unconditional `PTree B` for every connected graph with 1 even vertex (`n ≥ 2`)!
5. `erdos_583_of_at_most_three_even`: Unconditional Erdős 583 (`≤ ⌈n/2⌉` paths) for every
   connected graph with at most 3 even-degree vertices (`g ≤ 3`)!
-/




/- ## 0. Small List / Path Helpers -/

private lemma getVert_inj_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hgi : p.support[i]'hi' = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have hgj : p.support[j]'hj' = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  exact (List.Nodup.getElem_inj_iff hp.support_nodup).mp (by rw [hgi, hgj, heq])

private lemma endCount_map_eq_zero_of_not_mem_range {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    (L : List (PathPiece G)) {y : W} (hy : ∀ x : V, f x ≠ y) :
    endCount (L.map (PathPiece.map f hf)) y = 0 := by
  induction L with
  | nil => rfl
  | cons P rest ih =>
    rw [List.map_cons, endCount_cons, ih]
    have h1 : y ≠ f P.fst := fun h => hy P.fst h.symm
    have h2 : y ≠ f P.snd := fun h => hy P.snd h.symm
    simp [PathPiece.map, h1, h2]

private lemma pairwiseEdgeDisj_append_iff {V : Type*} {G : SimpleGraph V}
    (L₁ L₂ : List (PathPiece G)) :
    PairwiseEdgeDisj (L₁ ++ L₂) ↔
      PairwiseEdgeDisj L₁ ∧ PairwiseEdgeDisj L₂ ∧
      (∀ P ∈ L₁, ∀ Q ∈ L₂, Disjoint P.walk.toSubgraph.edgeSet Q.walk.toSubgraph.edgeSet) := by
  exact List.pairwise_append

private lemma extract_endpoint_path {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (L : List (PathPiece G)) (hL : PairwiseEdgeDisj L) {z : V} (hz : 1 ≤ endCount L z) :
    ∃ (P : PathPiece G) (L_rest : List (PathPiece G)),
      (z = P.fst ∨ z = P.snd) ∧
      L.length = L_rest.length + 1 ∧
      PairwiseEdgeDisj (P :: L_rest) ∧
      edgeUnion (P :: L_rest) = edgeUnion L ∧
      (∀ v : V, endCount (P :: L_rest) v = endCount L v) := by
  have hpos : 0 < L.countP (fun P => decide (z = P.fst ∨ z = P.snd)) := by
    unfold endCount at hz; omega
  obtain ⟨P, hPL, hPz⟩ := List.countP_pos_iff.mp hpos
  obtain ⟨La, Lb, rfl⟩ := List.append_of_mem hPL
  refine ⟨P, La ++ Lb, of_decide_eq_true hPz, ?_, ?_, ?_, ?_⟩
  · simp; omega
  · have h1 := (pairwiseEdgeDisj_append_iff La (P :: Lb)).mp hL
    have h2 := List.pairwise_cons.mp h1.2.1
    rw [PairwiseEdgeDisj, List.pairwise_cons]
    refine ⟨?_, (pairwiseEdgeDisj_append_iff La Lb).mpr ⟨h1.1, h2.2, fun Q hQ R hR =>
      h1.2.2 Q hQ R (List.mem_cons_of_mem P hR)⟩⟩
    intro Q hQ
    rcases List.mem_append.mp hQ with hQa | hQb
    · exact (h1.2.2 Q hQa P List.mem_cons_self).symm
    · exact h2.1 Q hQb
  · rw [edgeUnion_cons, edgeUnion_append, edgeUnion_append, edgeUnion_cons]
    ext e
    simp only [Set.mem_union]
    tauto
  · intro v
    rw [endCount_cons, endCount_append, endCount_append, endCount_cons]
    omega

/- ## 1. `g = 2`: Unconditional `n / 2` Path Decomposition & `PTree` -/

/-- **`path_decomp_two_even` (`g = 2`):**
For any connected graph `G` whose ONLY two even-degree vertices are `a ≠ b`, `G` decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L a = 2`, `endCount L b = 0`, and
`endCount L v = 1` for every `v ∉ {a, b}`! -/
private theorem path_decomp_two_even {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) {a b : V} (hab : a ≠ b)
    (ha : Even (G.degree a)) (hb : Even (G.degree b))
    (hodd : ∀ v : V, v ≠ a → v ≠ b → Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      endCount L a = 2 ∧
      endCount L b = 0 ∧
      (∀ v : V, v ≠ a → v ≠ b → endCount L v = 1) := by
  classical
  -- Step 1: Pick a simple path `p` from `a` to `b` in `G`.
  obtain ⟨w_ab⟩ := hG a b
  let p := w_ab.toPath.val
  have hp : p.IsPath := w_ab.toPath.property
  have hnil : ¬ p.Nil := fun h => hab (Walk.Nil.eq h)
  have hplen_pos : 1 ≤ p.length := by
    cases p with
    | nil => exact absurd rfl hab
    | cons _ _ => simp
  -- Step 2: Delete `E(p)` from `G` — every vertex has ODD degree in `G'`!
  let G' := delEdges G p.toSubgraph.edgeSet
  have hG'_le : G' ≤ G := delEdges_le G _
  have hG'_odd : ∀ v : V, Odd (G'.degree v) := by
    intro v
    have hrel : G'.degree v + (incEdges p.toSubgraph v).card = G.degree v :=
      degree_delEdges_subgraph G p.toSubgraph v
    by_cases hva : v = a
    · subst hva
      have h1 : (incEdges p.toSubgraph v).card = 1 := card_incEdges_startpoint_of_isPath hp hab
      rcases ha with ⟨k, hk⟩
      have hpos : 1 ≤ G.degree v := by omega
      exact ⟨k - 1, by omega⟩
    · by_cases hvb : v = b
      · subst hvb
        have h1 : (incEdges p.toSubgraph v).card = 1 := card_incEdges_endpoint_of_isPath hp hab
        rcases hb with ⟨k, hk⟩
        have hpos : 1 ≤ G.degree v := by omega
        exact ⟨k - 1, by omega⟩
      · have hev := even_incEdges_of_isPath_of_ne_endpoints hp hva hvb
        rcases hodd v hva hvb with ⟨k, hk⟩
        rcases hev with ⟨r, hr⟩
        exact ⟨k - r, by omega⟩
  -- Step 3: Apply `lovasz_all_odd_list` to `G'` and map into `G`.
  obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_end⟩ := lovasz_all_odd_list G' hG'_odd
  let L₀ : List (PathPiece G) :=
    L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
  have hL₀_len : L₀.length = Fintype.card V / 2 := by simp [L₀, hL₀'_len]
  have hL₀_disj : PairwiseEdgeDisj L₀ :=
    hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
  have hL₀_union : edgeUnion L₀ = G.edgeSet \ p.toSubgraph.edgeSet := by
    rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨e₀, he₀, rfl⟩
      have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
        induction e₀ using Sym2.ind with | _ x y => rfl
      rwa [heq]
    · intro he
      refine ⟨e, he, ?_⟩
      induction e using Sym2.ind with | _ x y => rfl
  have hL₀_end : ∀ v : V, endCount L₀ v = 1 := by
    intro v
    have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
    exact h.trans (hL₀'_end v)
  -- Step 4: Absorb the edges of `p` sequentially from `a` to `b`!
  let r := p.length
  have hpe_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
      s(p.getVert i, p.getVert (i + 1)) ≠ s(p.getVert j, p.getVert (j + 1)) := by
    intro i j hi hj hij
    have hnd := hp.isTrail.edges_nodup
    have hlen_e : p.edges.length = r := Walk.length_edges p
    have hgi : p.edges[i]'(by omega) = s(p.getVert i, p.getVert (i + 1)) :=
      getElem_edges_eq_mk p i (by omega)
    have hgj : p.edges[j]'(by omega) = s(p.getVert j, p.getVert (j + 1)) :=
      getElem_edges_eq_mk p j (by omega)
    rw [← hgi, ← hgj]
    exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hpe_in_p : ∀ i : ℕ, i < r → s(p.getVert i, p.getVert (i + 1)) ∈ p.toSubgraph.edgeSet :=
    fun i hi => p.toSubgraph_adj_getVert hi
  have hne_a : ∀ i : ℕ, 1 ≤ i → i ≤ r → p.getVert i ≠ a := by
    intro i hi1 hir heq
    have h0 : p.getVert 0 = a := Walk.getVert_zero p
    have := getVert_inj_of_isPath hp hir (Nat.zero_le _) (heq.trans h0.symm)
    omega
  have hstep_loop : ∀ k : ℕ, k ≤ r →
      ∃ L : List (PathPiece G),
        L.length = Fintype.card V / 2 ∧
        PairwiseEdgeDisj L ∧
        edgeUnion L = (G.edgeSet \ p.toSubgraph.edgeSet) ∪
          {e : Sym2 V | ∃ i < k, e = s(p.getVert i, p.getVert (i + 1))} ∧
        (if k = 0 then (∀ v : V, endCount L v = 1)
         else endCount L a = 2 ∧ endCount L (p.getVert k) = 0 ∧
           ∀ v : V, v ≠ a → v ≠ p.getVert k → endCount L v = 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
      · rw [hL₀_union]; ext e; simp
      · simp [hL₀_end]
    | succ k ihk =>
      intro hk_le
      obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
      have hk_lt : k < r := by omega
      have hadj_k : G.Adj (p.getVert k) (p.getVert (k + 1)) := p.adj_getVert_succ hk_lt
      have hnot_k : s(p.getVert k, p.getVert (k + 1)) ∉ edgeUnion Lk := by
        rw [hLk_union, Set.mem_union]
        rintro (⟨_, hnotp⟩ | ⟨i, hi, heq⟩)
        · exact hnotp (hpe_in_p k hk_lt)
        · exact hpe_distinct k i hk_lt (by omega) (by omega) heq
      have hend_pos : ∀ v : V, v ≠ p.getVert k → 1 ≤ endCount Lk v := by
        intro v hvk
        by_cases hk0 : k = 0
        · simp only [hk0, ↓reduceIte] at hLk_end
          rw [hLk_end v]
        · simp only [hk0, ↓reduceIte] at hLk_end
          by_cases hva : v = a
          · rw [hva, hLk_end.1]; omega
          · rw [hLk_end.2.2 v hva hvk]
      obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
        absorb_uncovered_edge Lk hLk_disj (p.getVert k) (p.getVert (k + 1))
          hadj_k hnot_k hend_pos
      refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
      · rw [hLk'_union, hLk_union]
        ext e
        simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
          · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
          · exact Or.inl hdiff
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · rintro (hdiff | ⟨i, hi, rfl⟩)
          · exact Or.inr (Or.inl hdiff)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
            · exact Or.inl rfl
      · simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hne_k1_a : p.getVert (k + 1) ≠ a := hne_a (k + 1) (by omega) hk_le
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte] at hLk_end
          have hgv0 : p.getVert 0 = a := Walk.getVert_zero p
          rw [hgv0] at hLk'_p hLk'_other
          refine ⟨by rw [hLk'_p, hLk_end a], ?_, ?_⟩
          · have h1 := hLk'_y; rw [hLk_end (p.getVert 1)] at h1; omega
          · intro v hva hv1; rw [hLk'_other v hva hv1, hLk_end v]
        · simp only [hk0, ↓reduceIte] at hLk_end
          have hne_k_a : p.getVert k ≠ a := hne_a k (by omega) (by omega)
          refine ⟨?_, ?_, ?_⟩
          · rw [hLk'_other a hne_k_a.symm hne_k1_a.symm, hLk_end.1]
          · have h1 := hLk'_y
            rw [hLk_end.2.2 (p.getVert (k + 1)) hne_k1_a hadj_k.ne.symm] at h1
            omega
          · intro v hva hv1
            by_cases hvk : v = p.getVert k
            · rw [hvk, hLk'_p, hLk_end.2.1]
            · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hva hvk]
  obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
  have hr_ne0 : r ≠ 0 := by omega
  simp only [hr_ne0, ↓reduceIte] at hL_end
  have hgv_r : p.getVert r = b := p.getVert_length
  rw [hgv_r] at hL_end
  refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end.1, hL_end.2.1, hL_end.2.2⟩
  rw [hL_union]
  ext e
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
    · exact heG
    · exact p.adj_getVert_succ hi
  · intro heG
    by_cases hep : e ∈ p.toSubgraph.edgeSet
    · right
      induction e using Sym2.ind with | _ x y =>
      rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hep
      rcases hep with ⟨i, heq, hi⟩
      exact ⟨i, hi, heq.symm⟩
    · exact Or.inl ⟨heG, hep⟩

/-- **Unconditional `PTree` for EVERY Connected Graph with Exactly 2 Even-Degree Vertices!** -/
private theorem pTree_of_two_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) {a b : W} (hab : a ≠ b)
    (ha : Even (B.degree a)) (hb : Even (B.degree b))
    (hodd : ∀ v : W, v ≠ a → v ≠ b → Odd (B.degree v)) :
    PTree B := by
  obtain ⟨Lab, hLab, _, hLab_a, hLab_b, hLab_other⟩ :=
    path_decomp_two_even B hB hab ha hb hodd
  obtain ⟨Lba, hLba, _, hLba_b, hLba_a, hLba_other⟩ :=
    path_decomp_two_even B hB hab.symm hb ha (fun v hvb hva => hodd v hva hvb)
  intro y t ht
  have hcard_pos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨y⟩
  -- Helper: bound `∑ v ∈ univ.erase y, dist(endCount L v, t v)` in the 3 cases!
  by_cases hya : y = a
  · subst hya
    by_cases htb : t b ≤ 1
    · refine ⟨Lab, hLab, ?_, ?_⟩
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLab_b]; unfold Nat.dist; omega
                · rw [hLab_other v hvy hvb]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLab_b]; unfold Nat.dist; omega
                · rw [hLab_other v hvy hvb]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        rw [hLab_a]; omega
    · have htb2 : t b = 2 := by have := ht b hab.symm; omega
      refine ⟨Lba, hLba, ?_, ?_⟩
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLba_b, htb2]; simp [Nat.dist]
                · rw [hLba_other v hvb hvy]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        omega
      · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
            Fintype.card W - 1 := by
          calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
              ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                have htv : t v ≤ 2 := ht v hvy
                by_cases hvb : v = b
                · subst hvb; rw [hLba_b, htb2]; simp [Nat.dist]
                · rw [hLba_other v hvb hvy]; unfold Nat.dist; omega
            _ = (Finset.univ.erase y).card := by simp
            _ = Fintype.card W - 1 := by
                rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        rw [hLba_a]; omega
  · by_cases hyb : y = b
    · subst hyb
      by_cases hta : t a ≤ 1
      · refine ⟨Lba, hLba, ?_, ?_⟩
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLba_a]; unfold Nat.dist; omega
                  · rw [hLba_other v hvy hva]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          omega
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lba v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLba_a]; unfold Nat.dist; omega
                  · rw [hLba_other v hvy hva]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          rw [hLba_b]; omega
      · have hta2 : t a = 2 := by have := ht a hab; omega
        refine ⟨Lab, hLab, ?_, ?_⟩
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLab_a, hta2]; simp [Nat.dist]
                  · rw [hLab_other v hva hvy]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          omega
        · have hsum : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v) ≤
              Fintype.card W - 1 := by
            calc ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount Lab v) (t v)
                ≤ ∑ _v ∈ Finset.univ.erase y, 1 := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
                  have htv : t v ≤ 2 := ht v hvy
                  by_cases hva : v = a
                  · subst hva; rw [hLab_a, hta2]; simp [Nat.dist]
                  · rw [hLab_other v hva hvy]; unfold Nat.dist; omega
              _ = (Finset.univ.erase y).card := by simp
              _ = Fintype.card W - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
          rw [hLab_b]; omega
    · -- Case 3: `y ∉ {a, b}`. Both `a, b ∈ univ.erase y`!
      have ha_mem : a ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨Ne.symm hya, Finset.mem_univ _⟩
      have hb_mem : b ∈ (Finset.univ.erase y).erase a :=
        Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨Ne.symm hyb, Finset.mem_univ _⟩⟩
      have hcard_rest : (((Finset.univ.erase y).erase a).erase b).card + 3 = Fintype.card W := by
        rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
            Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ]
        have h3 : 3 ≤ Fintype.card W := by
          have hsub : ({y, a, b} : Finset W).card ≤ Fintype.card W := Finset.card_le_univ _
          have hc3 : ({y, a, b} : Finset W).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hab]
            · simp [hya, hyb]
          omega
        omega
      have hta_le : t a ≤ 2 := ht a (Ne.symm hya)
      have htb_le : t b ≤ 2 := ht b (Ne.symm hyb)
      have hsum_split : ∀ L : List (PathPiece B),
          (∀ v, v ≠ a → v ≠ b → endCount L v = 1) →
          ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L v) (t v) ≤
            Nat.dist (endCount L a) (t a) + Nat.dist (endCount L b) (t b) +
            (((Finset.univ.erase y).erase a).erase b).card := by
        intro L hLo
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem]
        have hrest : ∑ v ∈ ((Finset.univ.erase y).erase a).erase b, Nat.dist (endCount L v) (t v) ≤
            (((Finset.univ.erase y).erase a).erase b).card := by
          calc ∑ v ∈ ((Finset.univ.erase y).erase a).erase b, Nat.dist (endCount L v) (t v)
              ≤ ∑ _v ∈ ((Finset.univ.erase y).erase a).erase b, 1 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hvb : v ≠ b := (Finset.mem_erase.mp hv).1
                have hva : v ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
                have hvy : v ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2).1
                have htv : t v ≤ 2 := ht v hvy
                rw [hLo v hva hvb]; unfold Nat.dist; omega
            _ = (((Finset.univ.erase y).erase a).erase b).card := by simp
        omega
      by_cases hcmp : t b ≤ t a
      · refine ⟨Lab, hLab, ?_, ?_⟩
        · have hs := hsum_split Lab hLab_other
          rw [hLab_a, hLab_b] at hs
          have hd : Nat.dist 2 (t a) + Nat.dist 0 (t b) ≤ 2 := by unfold Nat.dist; omega
          omega
        · have hs := hsum_split Lab hLab_other
          rw [hLab_a, hLab_b] at hs
          have hd : Nat.dist 2 (t a) + Nat.dist 0 (t b) ≤ 2 := by unfold Nat.dist; omega
          rw [hLab_other y hya hyb]; omega
      · refine ⟨Lba, hLba, ?_, ?_⟩
        · have hs := hsum_split Lba (fun v hva hvb => hLba_other v hvb hva)
          rw [hLba_a, hLba_b] at hs
          have hd : Nat.dist 0 (t a) + Nat.dist 2 (t b) ≤ 2 := by unfold Nat.dist; omega
          omega
        · have hs := hsum_split Lba (fun v hva hvb => hLba_other v hvb hva)
          rw [hLba_a, hLba_b] at hs
          have hd : Nat.dist 0 (t a) + Nat.dist 2 (t b) ≤ 2 := by unfold Nat.dist; omega
          rw [hLba_other y hyb hya]; omega

/- ## 2. `g = 1`: Unconditional `lovasz_one_even` & `PTree` -/

/-- **`lovasz_one_even_list` (`g = 1`, List/PathPiece form):**
For ANY finite simple graph `G` with a unique even-degree vertex `z`, `G` decomposes into
`Fintype.card V / 2` edge-disjoint simple paths with `endCount L z = 0` and `endCount L v = 1`
for every `v ≠ z`! -/
private theorem lovasz_one_even_list {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hz : Even (G.degree z)) (hodd : ∀ v : V, v ≠ z → Odd (G.degree v)) :
    ∃ L : List (PathPiece G),
      IsPathListDecomp G L ∧
      L.length = Fintype.card V / 2 ∧
      endCount L z = 0 ∧
      (∀ v : V, v ≠ z → endCount L v = 1) := by
  classical
  suffices ∀ (m : ℕ) {W : Type u} [Fintype W] [DecidableEq W]
      (G : SimpleGraph W) [DecidableRel G.Adj] (z : W),
      G.edgeFinset.card = m →
      Even (G.degree z) →
      (∀ v : W, v ≠ z → Odd (G.degree v)) →
      ∃ L : List (PathPiece G),
        IsPathListDecomp G L ∧
        L.length = Fintype.card W / 2 ∧
        endCount L z = 0 ∧
        (∀ v : W, v ≠ z → endCount L v = 1) from
    this G.edgeFinset.card G z rfl hz hodd
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro W _ _ G _ z hm hz hodd
    by_cases hdeg0 : G.degree z = 0
    · -- Case 1: `z` is isolated! Apply `lovasz_all_odd_list` to `G - z`!
      have hno_adj : ∀ u : W, ¬ G.Adj z u := by
        intro u hu
        have : u ∈ G.neighborFinset z := (mem_neighborFinset G z u).mpr hu
        have hpos : 0 < (G.neighborFinset z).card := Finset.card_pos.mpr ⟨u, this⟩
        rw [card_neighborFinset_eq_degree] at hpos; omega
      let S : Set W := {v | v ≠ z}
      let Gz := G.induce S
      have hGz_odd : ∀ x : S, Odd (Gz.degree x) := by
        intro x
        have hdeg_eq : Gz.degree x = G.degree x.val := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun (y : S) _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro u hu
            rw [mem_neighborFinset] at hu
            have huz : u ≠ z := fun h => hno_adj x.val (h ▸ hu.symm)
            exact ⟨⟨u, huz⟩, (mem_neighborFinset _ _ _).mpr hu, rfl⟩
        rw [hdeg_eq]
        exact hodd x.val x.property
      obtain ⟨L', hL'_dec, hL'_len, hL'_end⟩ := lovasz_all_odd_list Gz hGz_odd
      let f : Gz →g G := indHom G S
      have hf : Function.Injective f := Subtype.val_injective
      let L := L'.map (PathPiece.map f hf)
      have hcard_S : Fintype.card S + 1 = Fintype.card W := by
        have h : Fintype.card S = Fintype.card W - Fintype.card {v : W // v = z} :=
          Fintype.card_subtype_compl (fun v : W => v = z)
        have h1 : Fintype.card {v : W // v = z} = 1 := Fintype.card_unique
        have hpos : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨z⟩
        omega
      have hev_S : Even (Fintype.card S) := by
        have h := even_card_oddVerts Gz
        have hall : oddVerts Gz = Finset.univ := by ext x; simp [oddVerts, hGz_odd x]
        rw [hall, Finset.card_univ] at h
        exact h
      refine ⟨L, ⟨hL'_dec.1.map f hf, ?_⟩, ?_, ?_, ?_⟩
      · rw [edgeUnion_map, hL'_dec.2]
        ext e
        simp only [Set.mem_image]
        induction e using Sym2.ind with | _ a b =>
        constructor
        · rintro ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact he₀
          · exact he₀.symm
        · intro hab
          have haz : a ≠ z := fun h => hno_adj b (h ▸ hab)
          have hbz : b ≠ z := fun h => hno_adj a (h ▸ hab.symm)
          exact ⟨s(⟨a, haz⟩, ⟨b, hbz⟩), hab, rfl⟩
      · rw [List.length_map, hL'_len]
        rcases hev_S with ⟨k, hk⟩; omega
      · exact endCount_map_eq_zero_of_not_mem_range f hf L' (fun x => x.property)
      · intro v hvz
        have h := endCount_map_apply f hf L' ⟨v, hvz⟩
        exact h.trans (hL'_end ⟨v, hvz⟩)
    · by_cases hcyc : ∃ c : G.Walk z z, c.IsCycle
      · -- Case 2: There is a simple cycle `c` through `z`!
        rcases hcyc with ⟨c, hc⟩
        let G' := delEdges G c.toSubgraph.edgeSet
        have hG'_le : G' ≤ G := delEdges_le G _
        have hG'_z : Even (G'.degree z) := by
          have hrel : G'.degree z + (incEdges c.toSubgraph z).card = G.degree z :=
            degree_delEdges_subgraph G c.toSubgraph z
          have hev := even_incEdges_of_isCycle hc z
          rcases hz with ⟨a, ha⟩
          rcases hev with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        have hG'_odd : ∀ v : W, v ≠ z → Odd (G'.degree v) := by
          intro v hvz
          have hrel : G'.degree v + (incEdges c.toSubgraph v).card = G.degree v :=
            degree_delEdges_subgraph G c.toSubgraph v
          have hev := even_incEdges_of_isCycle hc v
          rcases hodd v hvz with ⟨a, ha⟩
          rcases hev with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        have hG'_lt : G'.edgeFinset.card < m := by
          rw [← hm]
          exact card_edgeFinset_delEdges_lt G c.toSubgraph.edgeSet (e := s(z, c.snd))
            (c.adj_snd hc.not_nil) (c.toSubgraph_adj_snd hc.not_nil)
        obtain ⟨L₀', hL₀'_dec, hL₀'_len, hL₀'_z, hL₀'_end⟩ :=
          ih G'.edgeFinset.card hG'_lt G' z rfl hG'_z hG'_odd
        let L₀ : List (PathPiece G) :=
          L₀'.map (PathPiece.map (homLe hG'_le) (homLe_injective hG'_le))
        have hL₀_len : L₀.length = Fintype.card W / 2 := by simp [L₀, hL₀'_len]
        have hL₀_disj : PairwiseEdgeDisj L₀ :=
          hL₀'_dec.1.map (homLe hG'_le) (homLe_injective hG'_le)
        have hL₀_union : edgeUnion L₀ = G.edgeSet \ c.toSubgraph.edgeSet := by
          rw [edgeUnion_map, hL₀'_dec.2, delEdges_edgeSet]
          ext e
          simp only [Set.mem_image]
          constructor
          · rintro ⟨e₀, he₀, rfl⟩
            have heq : Sym2.map (homLe hG'_le) e₀ = e₀ := by
              induction e₀ using Sym2.ind with | _ a b => rfl
            rwa [heq]
          · intro he
            refine ⟨e, he, ?_⟩
            induction e using Sym2.ind with | _ a b => rfl
        have hL₀_z : endCount L₀ z = 0 := by
          have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' z
          exact h.trans hL₀'_z
        have hL₀_end : ∀ v : W, v ≠ z → endCount L₀ v = 1 := by
          intro v hvz
          have h := endCount_map_apply (homLe hG'_le) (homLe_injective hG'_le) L₀' v
          exact h.trans (hL₀'_end v hvz)
        let r := c.length
        have hr3 : 3 ≤ r := hc.three_le_length
        have hce_distinct : ∀ i j : ℕ, i < r → j < r → i ≠ j →
            s(c.getVert i, c.getVert (i + 1)) ≠ s(c.getVert j, c.getVert (j + 1)) := by
          intro i j hi hj hij
          have hnd := hc.isTrail.edges_nodup
          have hlen_e : c.edges.length = r := Walk.length_edges c
          have hgi : c.edges[i]'(by omega) = s(c.getVert i, c.getVert (i + 1)) :=
            getElem_edges_eq_mk c i (by omega)
          have hgj : c.edges[j]'(by omega) = s(c.getVert j, c.getVert (j + 1)) :=
            getElem_edges_eq_mk c j (by omega)
          rw [← hgi, ← hgj]
          exact fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
        have hce_in_c : ∀ i : ℕ, i < r → s(c.getVert i, c.getVert (i + 1)) ∈ c.toSubgraph.edgeSet :=
          fun i hi => c.toSubgraph_adj_getVert hi
        have hstep_loop : ∀ k : ℕ, k ≤ r →
            ∃ L : List (PathPiece G),
              L.length = Fintype.card W / 2 ∧
              PairwiseEdgeDisj L ∧
              edgeUnion L = (G.edgeSet \ c.toSubgraph.edgeSet) ∪
                {e : Sym2 W | ∃ i < k, e = s(c.getVert i, c.getVert (i + 1))} ∧
              (if k = 0 ∨ k = r then (endCount L z = 0 ∧ ∀ v : W, v ≠ z → endCount L v = 1)
               else endCount L z = 1 ∧ endCount L (c.getVert k) = 0 ∧
                 ∀ v : W, v ≠ z → v ≠ c.getVert k → endCount L v = 1) := by
          intro k
          induction k with
          | zero =>
            intro _
            refine ⟨L₀, hL₀_len, hL₀_disj, ?_, ?_⟩
            · rw [hL₀_union]; ext e; simp
            · simp only [true_or, ↓reduceIte]; exact ⟨hL₀_z, hL₀_end⟩
          | succ k ihk =>
            intro hk_le
            obtain ⟨Lk, hLk_len, hLk_disj, hLk_union, hLk_end⟩ := ihk (by omega)
            have hk_lt : k < r := by omega
            have hadj_k : G.Adj (c.getVert k) (c.getVert (k + 1)) := c.adj_getVert_succ hk_lt
            have hnot_k : s(c.getVert k, c.getVert (k + 1)) ∉ edgeUnion Lk := by
              rw [hLk_union, Set.mem_union]
              rintro (⟨_, hnotc⟩ | ⟨i, hi, heq⟩)
              · exact hnotc (hce_in_c k hk_lt)
              · exact hce_distinct k i hk_lt (by omega) (by omega) heq
            have hend_pos : ∀ v : W, v ≠ c.getVert k → 1 ≤ endCount Lk v := by
              intro v hvk
              by_cases hk0 : k = 0
              · subst hk0
                simp only [true_or, ↓reduceIte] at hLk_end
                have hvz : v ≠ z := by rwa [Walk.getVert_zero] at hvk
                rw [hLk_end.2 v hvz]
              · have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                by_cases hvz : v = z
                · rw [hvz, hLk_end.1]
                · rw [hLk_end.2.2 v hvz hvk]
            obtain ⟨Lk', hLk'_len, hLk'_disj, hLk'_union, hLk'_p, hLk'_y, hLk'_other⟩ :=
              absorb_uncovered_edge Lk hLk_disj (c.getVert k) (c.getVert (k + 1))
                hadj_k hnot_k hend_pos
            refine ⟨Lk', hLk'_len.trans hLk_len, hLk'_disj, ?_, ?_⟩
            · rw [hLk'_union, hLk_union]
              ext e
              simp only [Set.mem_insert_iff, Set.mem_union, Set.mem_ofPred_eq]
              constructor
              · rintro (rfl | hdiff | ⟨i, hi, rfl⟩)
                · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
                · exact Or.inl hdiff
                · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
              · rintro (hdiff | ⟨i, hi, rfl⟩)
                · exact Or.inr (Or.inl hdiff)
                · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
                  · exact Or.inr (Or.inr ⟨i, hlt, rfl⟩)
                  · exact Or.inl rfl
            · by_cases hk_last : k + 1 = r
              · simp only [hk_last, or_true, ↓reduceIte]
                have hk0 : k ≠ 0 := by omega
                have hkr : k ≠ r := by omega
                simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                have hgv_end : c.getVert (k + 1) = z := by rw [hk_last]; exact c.getVert_length
                refine ⟨?_, ?_⟩
                · have h1 : endCount Lk' (c.getVert (k + 1)) + 1 = endCount Lk (c.getVert (k + 1)) := hLk'_y
                  rw [hgv_end, hLk_end.1] at h1; omega
                · intro v hvz
                  by_cases hvk : v = c.getVert k
                  · rw [hvk, hLk'_p, hLk_end.2.1]
                  · have hv_ne_end : v ≠ c.getVert (k + 1) := fun h => hvz (h.trans hgv_end)
                    rw [hLk'_other v hvk hv_ne_end, hLk_end.2.2 v hvz hvk]
              · simp only [Nat.succ_ne_zero, hk_last, or_self, ↓reduceIte]
                have hk1_lt : k + 1 < r := by omega
                have hne_k1_z : c.getVert (k + 1) ≠ z := by
                  intro heq
                  have := (hc.getVert_endpoint_iff (le_of_lt hk1_lt)).mp heq
                  omega
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [true_or, ↓reduceIte] at hLk_end
                  have hgv0 : c.getVert 0 = z := Walk.getVert_zero c
                  rw [hgv0] at hLk'_p hLk'_other
                  refine ⟨by rw [hLk'_p, hLk_end.1], ?_, ?_⟩
                  · have h1 := hLk'_y; rw [hLk_end.2 (c.getVert 1) hne_k1_z] at h1; omega
                  · intro v hvz hv1; rw [hLk'_other v hvz hv1, hLk_end.2 v hvz]
                · have hkr : k ≠ r := by omega
                  simp only [hk0, hkr, or_self, ↓reduceIte] at hLk_end
                  have hne_k_z : c.getVert k ≠ z := by
                    intro heq
                    have := (hc.getVert_endpoint_iff (le_of_lt hk_lt)).mp heq
                    omega
                  refine ⟨?_, ?_, ?_⟩
                  · rw [hLk'_other z hne_k_z.symm hne_k1_z.symm, hLk_end.1]
                  · have h1 := hLk'_y
                    rw [hLk_end.2.2 (c.getVert (k + 1)) hne_k1_z hadj_k.ne.symm] at h1
                    omega
                  · intro v hvz hv1
                    by_cases hvk : v = c.getVert k
                    · rw [hvk, hLk'_p, hLk_end.2.1]
                    · rw [hLk'_other v hvk hv1, hLk_end.2.2 v hvz hvk]
        obtain ⟨L, hL_len, hL_disj, hL_union, hL_end⟩ := hstep_loop r le_rfl
        simp only [or_true, ↓reduceIte] at hL_end
        refine ⟨L, ⟨hL_disj, ?_⟩, hL_len, hL_end.1, hL_end.2⟩
        rw [hL_union]
        ext e
        simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨heG, _⟩ | ⟨i, hi, rfl⟩)
          · exact heG
          · exact c.adj_getVert_succ hi
        · intro heG
          by_cases hec : e ∈ c.toSubgraph.edgeSet
          · right
            induction e using Sym2.ind with | _ a b =>
            rw [Subgraph.mem_edgeSet, Walk.toSubgraph_adj_iff] at hec
            rcases hec with ⟨i, heq, hi⟩
            exact ⟨i, hi, heq.symm⟩
          · exact Or.inl ⟨heG, hec⟩
      · -- Case 3: `G.degree z ≥ 2` and NO simple cycle of `G` contains `z`!
        have hdeg_ge2 : 2 ≤ G.degree z := by rcases hz with ⟨k, hk⟩; omega
        have hcard_nbr : 1 < (G.neighborFinset z).card := by
          rw [card_neighborFinset_eq_degree]; omega
        obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha₁₂⟩ := Finset.one_lt_card.mp hcard_nbr
        have ha₁ : G.Adj z a₁ := (mem_neighborFinset G z a₁).mp ha₁_mem
        have ha₂ : G.Adj z a₂ := (mem_neighborFinset G z a₂).mp ha₂_mem
        let Sz : Set W := {v | v ≠ z}
        let Gz := G.induce Sz
        -- No two distinct neighbors of `z` are reachable in `G - z`!
        have hno_reach : ∀ {b₁ b₂ : W}, G.Adj z b₁ → G.Adj z b₂ → b₁ ≠ b₂ →
            ∀ (hb₁z : b₁ ≠ z) (hb₂z : b₂ ≠ z), ¬ Gz.Reachable ⟨b₁, hb₁z⟩ ⟨b₂, hb₂z⟩ := by
          intro b₁ b₂ hb₁ hb₂ hb₁₂ hb₁z hb₂z hreach
          obtain ⟨w⟩ := hreach
          let p := w.toPath.val
          have hp : p.IsPath := w.toPath.property
          let q := p.map (indHom G Sz)
          have hq : q.IsPath := hp.map Subtype.val_injective
          have hz_not_q : z ∉ q.support := by
            rw [Walk.support_map, List.mem_map]
            rintro ⟨x, _, hxz⟩
            exact x.property hxz
          have hcl := close_path_by_fresh_vertex q hq hb₁₂ hz_not_q hb₁ hb₂.symm
          exact hcyc ⟨_, hcl.1⟩
        let K₁ : Set W := {v | ∃ h : v ≠ z, Gz.Reachable ⟨a₁, ha₁.ne'⟩ ⟨v, h⟩}
        let K₂ : Set W := {v | ∃ h : v ≠ z, Gz.Reachable ⟨a₂, ha₂.ne'⟩ ⟨v, h⟩}
        have ha₁_K₁ : a₁ ∈ K₁ := ⟨ha₁.ne', Reachable.refl _⟩
        have ha₂_K₂ : a₂ ∈ K₂ := ⟨ha₂.ne', Reachable.refl _⟩
        have hz_not_K₁ : z ∉ K₁ := fun ⟨h, _⟩ => h rfl
        have hz_not_K₂ : z ∉ K₂ := fun ⟨h, _⟩ => h rfl
        have hdisj_K₁₂ : ∀ v, ¬(v ∈ K₁ ∧ v ∈ K₂) := by
          rintro v ⟨⟨hvz, h1⟩, ⟨_, h2⟩⟩
          exact hno_reach ha₁ ha₂ ha₁₂ ha₁.ne' ha₂.ne' (h1.trans h2.symm)
        have hz_nbr_K₁ : ∀ v ∈ K₁, G.Adj z v → v = a₁ := by
          rintro v ⟨hvz, h1⟩ hadj
          by_contra hne
          exact hno_reach ha₁ hadj (Ne.symm hne) ha₁.ne' hvz h1
        have hz_nbr_K₂ : ∀ v ∈ K₂, G.Adj z v → v = a₂ := by
          rintro v ⟨hvz, h2⟩ hadj
          by_contra hne
          exact hno_reach ha₂ hadj (Ne.symm hne) ha₂.ne' hvz h2
        have hK₁_closed : ∀ u ∈ K₁, ∀ v : W, G.Adj u v → v = z ∨ v ∈ K₁ := by
          rintro u ⟨huz, hu1⟩ v huv
          by_cases hvz : v = z
          · exact Or.inl hvz
          · right
            exact ⟨hvz, hu1.trans (Adj.reachable (show Gz.Adj ⟨u, huz⟩ ⟨v, hvz⟩ from huv))⟩
        have hK₂_closed : ∀ u ∈ K₂, ∀ v : W, G.Adj u v → v = z ∨ v ∈ K₂ := by
          rintro u ⟨huz, hu2⟩ v huv
          by_cases hvz : v = z
          · exact Or.inl hvz
          · right
            exact ⟨hvz, hu2.trans (Adj.reachable (show Gz.Adj ⟨u, huz⟩ ⟨v, hvz⟩ from huv))⟩
        -- Define the three induced subgraphs `H₁ = G[K₁ ∪ {z}]`, `H₂ = G[K₂ ∪ {z}]`, `H₃ = G[V \ (K₁ ∪ K₂)]`!
        let S₁ : Set W := K₁ ∪ {z}
        let S₂ : Set W := K₂ ∪ {z}
        let S₃ : Set W := {v | v ∉ K₁ ∧ v ∉ K₂}
        let H₁ := G.induce S₁
        let H₂ := G.induce S₂
        let H₃ := G.induce S₃
        have hH₁_odd : ∀ x : S₁, Odd (H₁.degree x) := by
          intro x
          rcases x.property with hxK | hxz
          · have hdeg : H₁.degree x = G.degree x.val := by
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun (y : S₁) _ => y.val) ?_ ?_ ?_
              · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [mem_neighborFinset] at hv
                have hvS₁ : v ∈ S₁ := by
                  rcases hK₁_closed x.val hxK v hv with rfl | hvK
                  · exact Or.inr rfl
                  · exact Or.inl hvK
                exact ⟨⟨v, hvS₁⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
            rw [hdeg]
            exact hodd x.val (fun h => hz_not_K₁ (h ▸ hxK))
          · have hxz' : x.val = z := hxz
            have hdeg : H₁.degree x = 1 := by
              rw [← card_neighborFinset_eq_degree]
              have heq : H₁.neighborFinset x = {⟨a₁, Or.inl ha₁_K₁⟩} := by
                ext y
                simp only [mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hy
                  have hy' : G.Adj z y.val := hxz' ▸ hy
                  apply Subtype.ext
                  rcases y.property with hyK | hyz
                  · exact hz_nbr_K₁ y.val hyK hy'
                  · exfalso; exact G.loopless.irrefl z (hyz ▸ hy')
                · intro hy; rw [hy]; exact show G.Adj x.val a₁ from hxz'.symm ▸ ha₁
              rw [heq, Finset.card_singleton]
            rw [hdeg]; exact ⟨0, rfl⟩
        have hH₂_odd : ∀ x : S₂, Odd (H₂.degree x) := by
          intro x
          rcases x.property with hxK | hxz
          · have hdeg : H₂.degree x = G.degree x.val := by
              rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
              refine Finset.card_bij (fun (y : S₂) _ => y.val) ?_ ?_ ?_
              · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [mem_neighborFinset] at hv
                have hvS₂ : v ∈ S₂ := by
                  rcases hK₂_closed x.val hxK v hv with rfl | hvK
                  · exact Or.inr rfl
                  · exact Or.inl hvK
                exact ⟨⟨v, hvS₂⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
            rw [hdeg]
            exact hodd x.val (fun h => hz_not_K₂ (h ▸ hxK))
          · have hxz' : x.val = z := hxz
            have hdeg : H₂.degree x = 1 := by
              rw [← card_neighborFinset_eq_degree]
              have heq : H₂.neighborFinset x = {⟨a₂, Or.inl ha₂_K₂⟩} := by
                ext y
                simp only [mem_neighborFinset, Finset.mem_singleton]
                constructor
                · intro hy
                  have hy' : G.Adj z y.val := hxz' ▸ hy
                  apply Subtype.ext
                  rcases y.property with hyK | hyz
                  · exact hz_nbr_K₂ y.val hyK hy'
                  · exfalso; exact G.loopless.irrefl z (hyz ▸ hy')
                · intro hy; rw [hy]; exact show G.Adj x.val a₂ from hxz'.symm ▸ ha₂
              rw [heq, Finset.card_singleton]
            rw [hdeg]; exact ⟨0, rfl⟩
        let z₃ : S₃ := ⟨z, ⟨hz_not_K₁, hz_not_K₂⟩⟩
        have hH₃_z : Even (H₃.degree z₃) := by
          have hdeg : H₃.degree z₃ + 2 = G.degree z := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            have hbi : (H₃.neighborFinset z₃).card = ((G.neighborFinset z) \ {a₁, a₂}).card := by
              refine Finset.card_bij (fun (y : S₃) _ => y.val) ?_ ?_ ?_
              · intro y hy
                rw [mem_neighborFinset] at hy
                rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
                refine ⟨hy, ?_⟩
                rintro (h1 | h2)
                · exact y.property.1 (h1.symm ▸ ha₁_K₁)
                · exact y.property.2 (h2.symm ▸ ha₂_K₂)
              · intro y₁ _ y₂ _ h; exact Subtype.ext h
              · intro v hv
                rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton] at hv
                have hvS₃ : v ∈ S₃ := by
                  refine ⟨fun hK1 => hv.2 (Or.inl (hz_nbr_K₁ v hK1 hv.1)),
                          fun hK2 => hv.2 (Or.inr (hz_nbr_K₂ v hK2 hv.1))⟩
                exact ⟨⟨v, hvS₃⟩, (mem_neighborFinset _ _ _).mpr hv.1, rfl⟩
            rw [hbi, Finset.card_sdiff_of_subset]
            · rw [Finset.card_pair ha₁₂]
              have : 2 ≤ (G.neighborFinset z).card := by rw [card_neighborFinset_eq_degree]; omega
              omega
            · intro v hv
              simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact ha₁_mem
              · exact ha₂_mem
          rcases hz with ⟨k, hk⟩
          exact ⟨k - 1, by omega⟩
        have hH₃_odd : ∀ x : S₃, x ≠ z₃ → Odd (H₃.degree x) := by
          intro x hxz
          have hxz_val : x.val ≠ z := fun h => hxz (Subtype.ext h)
          have hdeg : H₃.degree x = G.degree x.val := by
            rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
            refine Finset.card_bij (fun (y : S₃) _ => y.val) ?_ ?_ ?_
            · intro y hy; rw [mem_neighborFinset] at hy ⊢; exact hy
            · intro y₁ _ y₂ _ h; exact Subtype.ext h
            · intro v hv
              rw [mem_neighborFinset] at hv
              have hvS₃ : v ∈ S₃ := by
                refine ⟨fun hvK1 => ?_, fun hvK2 => ?_⟩
                · rcases hK₁_closed v hvK1 x.val hv.symm with h | h
                  · exact hxz_val h
                  · exact x.property.1 h
                · rcases hK₂_closed v hvK2 x.val hv.symm with h | h
                  · exact hxz_val h
                  · exact x.property.2 h
              exact ⟨⟨v, hvS₃⟩, (mem_neighborFinset _ _ _).mpr hv, rfl⟩
          rw [hdeg]
          exact hodd x.val hxz_val
        have hH₃_lt : H₃.edgeFinset.card < m := by
          rw [← hm]
          have hsub : H₃.edgeFinset.image (Sym2.map Subtype.val) ⊂ G.edgeFinset := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨s(z, a₁), mem_edgeFinset.mpr ha₁, ?_⟩
              rw [Finset.mem_image]
              rintro ⟨e, _, heq⟩
              induction e using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨_, hya⟩ | ⟨hxa, _⟩
              · exact y.property.1 (hya ▸ ha₁_K₁)
              · exact x.property.1 (hxa ▸ ha₁_K₁)
            · intro e he
              rw [Finset.mem_image] at he
              rcases he with ⟨e₀, he₀, rfl⟩
              rw [mem_edgeFinset] at he₀ ⊢
              induction e₀ using Sym2.ind with | _ x y =>
              exact he₀
          have hcard_img : (H₃.edgeFinset.image (Sym2.map Subtype.val)).card = H₃.edgeFinset.card :=
            Finset.card_image_of_injective _ (sym2_map_injective Subtype.val_injective)
          rw [← hcard_img]
          exact Finset.card_lt_card hsub
        -- Solve `H₁`, `H₂` by `lovasz_all_odd_list` and `H₃` by `ih`!
        obtain ⟨L₁, hL₁_dec, hL₁_len, hL₁_end⟩ := lovasz_all_odd_list H₁ hH₁_odd
        obtain ⟨L₂, hL₂_dec, hL₂_len, hL₂_end⟩ := lovasz_all_odd_list H₂ hH₂_odd
        obtain ⟨L₃, hL₃_dec, hL₃_len, hL₃_z, hL₃_end⟩ :=
          ih H₃.edgeFinset.card hH₃_lt H₃ z₃ rfl hH₃_z hH₃_odd
        -- Extract the unique path `P₁` in `L₁` ending at `z` and `P₂` in `L₂` ending at `z`!
        let z₁ : S₁ := ⟨z, Or.inr rfl⟩
        let z₂ : S₂ := ⟨z, Or.inr rfl⟩
        obtain ⟨P₁, L₁_r, hP₁_z, hL₁_r_len, hL₁_r_disj, hL₁_r_union, hL₁_r_end⟩ :=
          extract_endpoint_path L₁ hL₁_dec.1 (by rw [hL₁_end z₁])
        obtain ⟨P₂, L₂_r, hP₂_z, hL₂_r_len, hL₂_r_disj, hL₂_r_union, hL₂_r_end⟩ :=
          extract_endpoint_path L₂ hL₂_dec.1 (by rw [hL₂_end z₂])
        -- Map `P₁`, `L₁_r`, `P₂`, `L₂_r`, `L₃` into `G`!
        let f₁ : H₁ →g G := indHom G S₁
        let f₂ : H₂ →g G := indHom G S₂
        let f₃ : H₃ →g G := indHom G S₃
        have hf₁ : Function.Injective f₁ := Subtype.val_injective
        have hf₂ : Function.Injective f₂ := Subtype.val_injective
        have hf₃ : Function.Injective f₃ := Subtype.val_injective
        -- Orient `P₁` in `H₁` to walk from `u₁` (`≠ z₁`) to `z₁`, and `P₂` in `H₂` from `z₂` to `u₂` (`≠ z₂`)!
        have hP₁_or : ∃ (u₁ : S₁) (q₁ : H₁.Walk u₁ z₁), q₁.IsPath ∧ u₁ ≠ z₁ ∧
            ((P₁.fst = u₁ ∧ P₁.snd = z₁) ∨ (P₁.fst = z₁ ∧ P₁.snd = u₁)) ∧
            q₁.toSubgraph.edgeSet = P₁.walk.toSubgraph.edgeSet := by
          have haux : ∀ (P : PathPiece H₁), z₁ = P.fst ∨ z₁ = P.snd →
              ∃ (u₁ : S₁) (q₁ : H₁.Walk u₁ z₁), q₁.IsPath ∧ u₁ ≠ z₁ ∧
                ((P.fst = u₁ ∧ P.snd = z₁) ∨ (P.fst = z₁ ∧ P.snd = u₁)) ∧
                q₁.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
            rintro ⟨fst, snd, walk, isPath, ne_ends⟩ (rfl | rfl)
            · exact ⟨snd, walk.reverse, isPath.reverse, ne_ends.symm, Or.inr ⟨rfl, rfl⟩,
                by rw [Walk.toSubgraph_reverse]⟩
            · exact ⟨fst, walk, isPath, ne_ends, Or.inl ⟨rfl, rfl⟩, rfl⟩
          exact haux P₁ hP₁_z
        have hP₂_or : ∃ (u₂ : S₂) (q₂ : H₂.Walk z₂ u₂), q₂.IsPath ∧ u₂ ≠ z₂ ∧
            ((P₂.fst = z₂ ∧ P₂.snd = u₂) ∨ (P₂.fst = u₂ ∧ P₂.snd = z₂)) ∧
            q₂.toSubgraph.edgeSet = P₂.walk.toSubgraph.edgeSet := by
          have haux : ∀ (P : PathPiece H₂), z₂ = P.fst ∨ z₂ = P.snd →
              ∃ (u₂ : S₂) (q₂ : H₂.Walk z₂ u₂), q₂.IsPath ∧ u₂ ≠ z₂ ∧
                ((P.fst = z₂ ∧ P.snd = u₂) ∨ (P.fst = u₂ ∧ P.snd = z₂)) ∧
                q₂.toSubgraph.edgeSet = P.walk.toSubgraph.edgeSet := by
            rintro ⟨fst, snd, walk, isPath, ne_ends⟩ (rfl | rfl)
            · exact ⟨snd, walk, isPath, ne_ends.symm, Or.inl ⟨rfl, rfl⟩, rfl⟩
            · exact ⟨fst, walk.reverse, isPath.reverse, ne_ends, Or.inr ⟨rfl, rfl⟩,
                by rw [Walk.toSubgraph_reverse]⟩
          exact haux P₂ hP₂_z
        rcases hP₁_or with ⟨u₁, q₁, hq₁, hu₁_ne, hP₁_ends, hq₁_edge⟩
        rcases hP₂_or with ⟨u₂, q₂, hq₂, hu₂_ne, hP₂_ends, hq₂_edge⟩
        have hu₁_K₁ : u₁.val ∈ K₁ := by
          rcases u₁.property with h | h
          · exact h
          · have h' : u₁.val = z₁.val := h
            exact absurd (Subtype.ext h') hu₁_ne
        have hu₂_K₂ : u₂.val ∈ K₂ := by
          rcases u₂.property with h | h
          · exact h
          · have h' : u₂.val = z₂.val := h
            exact absurd (Subtype.ext h') hu₂_ne
        have hu₁₂_ne : u₁.val ≠ u₂.val := fun h => hdisj_K₁₂ u₁.val ⟨hu₁_K₁, h ▸ hu₂_K₂⟩
        -- Glue `q₁.map f₁` and `q₂.map f₂` at `z` into a single simple path `P₁₂` in `G`!
        let q₁G : G.Walk u₁.val z := q₁.map f₁
        let q₂G : G.Walk z u₂.val := q₂.map f₂
        have hq₁G : q₁G.IsPath := hq₁.map hf₁
        have hq₂G : q₂G.IsPath := hq₂.map hf₂
        have hdisj_sup : q₁G.support.Disjoint q₂G.support.tail := by
          intro v hv1 hv2
          change v ∈ (q₁.map f₁).support at hv1
          rw [Walk.support_map, List.mem_map] at hv1
          rcases hv1 with ⟨x₁, _, rfl⟩
          have hv2_sup : x₁.val ∈ (q₂.map f₂).support := List.mem_of_mem_tail hv2
          have hv2_ne_z : x₁.val ≠ z := by
            intro hxz
            have hnd := hq₂G.support_nodup
            cases hsup : q₂G.support with
            | nil => exact absurd hsup (Walk.support_ne_nil q₂G)
            | cons hd tl =>
              have hhd : hd = z := by
                have h := Walk.head_support q₂G
                simp only [hsup, List.head_cons] at h
                exact h
              rw [hsup, List.nodup_cons] at hnd
              rw [hsup, List.tail_cons] at hv2
              exact hnd.1 (hhd ▸ hxz ▸ hv2)
          rw [Walk.support_map, List.mem_map] at hv2_sup
          rcases hv2_sup with ⟨x₂, _, hx₂_eq⟩
          have hx1K : x₁.val ∈ K₁ := x₁.property.resolve_right hv2_ne_z
          have hx2v : x₂.val = x₁.val := hx₂_eq
          have hx2K : x₁.val ∈ K₂ := by
            rw [← hx2v]
            exact x₂.property.resolve_right (fun h => hv2_ne_z (hx2v.symm.trans h))
          exact hdisj_K₁₂ x₁.val ⟨hx1K, hx2K⟩
        let q₁₂ : G.Walk u₁.val u₂.val := q₁G.append q₂G
        have hq₁₂ : q₁₂.IsPath := isPath_append_of_disjoint hq₁G hq₂G hdisj_sup
        let P₁₂ : PathPiece G := ⟨u₁.val, u₂.val, q₁₂, hq₁₂, hu₁₂_ne⟩
        have hP₁₂_edge : P₁₂.walk.toSubgraph.edgeSet =
            (Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet) := by
          have h1 : q₁G.toSubgraph.edgeSet = Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet := by
            change (q₁.map f₁).toSubgraph.edgeSet = _
            rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, hq₁_edge]
          have h2 : q₂G.toSubgraph.edgeSet = Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet := by
            change (q₂.map f₂).toSubgraph.edgeSet = _
            rw [Walk.toSubgraph_map, Subgraph.edgeSet_map, hq₂_edge]
          change (q₁G.append q₂G).toSubgraph.edgeSet = _
          rw [Walk.toSubgraph_append, Subgraph.edgeSet_sup, h1, h2]
        -- Helper: edges of `H₁, H₂, H₃` mapped into `G` are pairwise disjoint and partition `G.edgeSet`!
        let E₁ : Set (Sym2 W) := Sym2.map f₁ '' H₁.edgeSet
        let E₂ : Set (Sym2 W) := Sym2.map f₂ '' H₂.edgeSet
        let E₃ : Set (Sym2 W) := Sym2.map f₃ '' H₃.edgeSet
        have hE₁_mem : ∀ {a b : W}, s(a, b) ∈ E₁ → (a ∈ K₁ ∨ b ∈ K₁) := by
          rintro a b ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          have hxy : x ≠ y := H₁.ne_of_adj he₀
          have h1 : x.val ∈ K₁ ∨ y.val ∈ K₁ := by
            rcases x.property with hx | hx
            · exact Or.inl hx
            · rcases y.property with hy | hy
              · exact Or.inr hy
              · exfalso; exact hxy (Subtype.ext (hx.trans hy.symm))
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h1
          · exact h1.symm
        have hE₁_sub_S₁ : ∀ {a b : W}, s(a, b) ∈ E₁ → a ∈ S₁ ∧ b ∈ S₁ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hE₂_mem : ∀ {a b : W}, s(a, b) ∈ E₂ → (a ∈ K₂ ∨ b ∈ K₂) := by
          rintro a b ⟨e₀, he₀, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          have hxy : x ≠ y := H₂.ne_of_adj he₀
          have h2 : x.val ∈ K₂ ∨ y.val ∈ K₂ := by
            rcases x.property with hx | hx
            · exact Or.inl hx
            · rcases y.property with hy | hy
              · exact Or.inr hy
              · exfalso; exact hxy (Subtype.ext (hx.trans hy.symm))
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact h2
          · exact h2.symm
        have hE₂_sub_S₂ : ∀ {a b : W}, s(a, b) ∈ E₂ → a ∈ S₂ ∧ b ∈ S₂ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hE₃_sub_S₃ : ∀ {a b : W}, s(a, b) ∈ E₃ → a ∈ S₃ ∧ b ∈ S₃ := by
          rintro a b ⟨e₀, _, heq⟩
          induction e₀ using Sym2.ind with | _ x y =>
          simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨x.property, y.property⟩
          · exact ⟨y.property, x.property⟩
        have hdisj_E12 : Disjoint E₁ E₂ := by
          rw [Set.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with | _ a b =>
          rcases hE₁_mem he1 with haK | hbK
          · rcases (hE₂_sub_S₂ he2).1 with haK2 | rfl
            · exact hdisj_K₁₂ a ⟨haK, haK2⟩
            · exact hz_not_K₁ haK
          · rcases (hE₂_sub_S₂ he2).2 with hbK2 | rfl
            · exact hdisj_K₁₂ b ⟨hbK, hbK2⟩
            · exact hz_not_K₁ hbK
        have hdisj_E13 : Disjoint E₁ E₃ := by
          rw [Set.disjoint_left]
          intro e he1 he3
          induction e using Sym2.ind with | _ a b =>
          rcases hE₁_mem he1 with haK | hbK
          · exact (hE₃_sub_S₃ he3).1.1 haK
          · exact (hE₃_sub_S₃ he3).2.1 hbK
        have hdisj_E23 : Disjoint E₂ E₃ := by
          rw [Set.disjoint_left]
          intro e he2 he3
          induction e using Sym2.ind with | _ a b =>
          rcases hE₂_mem he2 with haK | hbK
          · exact (hE₃_sub_S₃ he3).1.2 haK
          · exact (hE₃_sub_S₃ he3).2.2 hbK
        -- Assemble `L := P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G)`!
        let L₁_G := L₁_r.map (PathPiece.map f₁ hf₁)
        let L₂_G := L₂_r.map (PathPiece.map f₂ hf₂)
        let L₃_G := L₃.map (PathPiece.map f₃ hf₃)
        let L : List (PathPiece G) := P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G)
        have hsub_P1 : Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet ⊆ E₁ :=
          Set.image_mono (fun e he => P₁.walk.toSubgraph.edgeSet_subset he)
        have hsub_P2 : Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet ⊆ E₂ :=
          Set.image_mono (fun e he => P₂.walk.toSubgraph.edgeSet_subset he)
        have hsub_L1 : ∀ Q ∈ L₁_G, Q.walk.toSubgraph.edgeSet ⊆ E₁ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hsub_L2 : ∀ Q ∈ L₂_G, Q.walk.toSubgraph.edgeSet ⊆ E₂ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hsub_L3 : ∀ Q ∈ L₃_G, Q.walk.toSubgraph.edgeSet ⊆ E₃ := by
          intro Q hQ
          rcases List.mem_map.mp hQ with ⟨Q', _, rfl⟩
          rw [PathPiece.map_edgeSet]
          exact Set.image_mono (fun e he => Q'.walk.toSubgraph.edgeSet_subset he)
        have hL₁_r_pair := List.pairwise_cons.mp hL₁_r_disj
        have hL₂_r_pair := List.pairwise_cons.mp hL₂_r_disj
        refine ⟨L, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · -- `PairwiseEdgeDisj L`
          rw [PairwiseEdgeDisj, List.pairwise_cons]
          refine ⟨?_, ?_⟩
          · intro Q hQ
            rw [hP₁₂_edge, Set.disjoint_union_left]
            rcases List.mem_append.mp hQ with hQ12 | hQ3
            · rcases List.mem_append.mp hQ12 with hQ1 | hQ2
              · rcases List.mem_map.mp hQ1 with ⟨Q', hQ', rfl⟩
                refine ⟨?_, hdisj_E12.symm.mono hsub_P2 (hsub_L1 _ hQ1)⟩
                rw [PathPiece.map_edgeSet]
                exact Set.disjoint_image_of_injective (sym2_map_injective hf₁) (hL₁_r_pair.1 Q' hQ')
              · rcases List.mem_map.mp hQ2 with ⟨Q', hQ', rfl⟩
                refine ⟨hdisj_E12.mono hsub_P1 (hsub_L2 _ hQ2), ?_⟩
                rw [PathPiece.map_edgeSet]
                exact Set.disjoint_image_of_injective (sym2_map_injective hf₂) (hL₂_r_pair.1 Q' hQ')
            · exact ⟨hdisj_E13.mono hsub_P1 (hsub_L3 _ hQ3),
                     hdisj_E23.mono hsub_P2 (hsub_L3 _ hQ3)⟩
          · change PairwiseEdgeDisj (L₁_G ++ L₂_G ++ L₃_G)
            rw [pairwiseEdgeDisj_append_iff, pairwiseEdgeDisj_append_iff]
            refine ⟨⟨(show PairwiseEdgeDisj L₁_r from hL₁_r_pair.2).map f₁ hf₁,
              (show PairwiseEdgeDisj L₂_r from hL₂_r_pair.2).map f₂ hf₂,
              fun P hP Q hQ => hdisj_E12.mono (hsub_L1 P hP) (hsub_L2 Q hQ)⟩,
              hL₃_dec.1.map f₃ hf₃, ?_⟩
            intro P hP Q hQ
            rcases List.mem_append.mp hP with hP1 | hP2
            · exact hdisj_E13.mono (hsub_L1 P hP1) (hsub_L3 Q hQ)
            · exact hdisj_E23.mono (hsub_L2 P hP2) (hsub_L3 Q hQ)
        · -- `edgeUnion L = G.edgeSet`
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              edgeUnion_cons, edgeUnion_append, edgeUnion_append, hP₁₂_edge]
          have hu1 : (Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ edgeUnion L₁_G = E₁ := by
            rw [show L₁_G = L₁_r.map (PathPiece.map f₁ hf₁) from rfl, edgeUnion_map,
                ← Set.image_union, ← edgeUnion_cons, hL₁_r_union, hL₁_dec.2]
          have hu2 : (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet) ∪ edgeUnion L₂_G = E₂ := by
            rw [show L₂_G = L₂_r.map (PathPiece.map f₂ hf₂) from rfl, edgeUnion_map,
                ← Set.image_union, ← edgeUnion_cons, hL₂_r_union, hL₂_dec.2]
          have hu3 : edgeUnion L₃_G = E₃ := by
            rw [show L₃_G = L₃.map (PathPiece.map f₃ hf₃) from rfl, edgeUnion_map, hL₃_dec.2]
          have hunion_eq :
              ((Sym2.map f₁ '' P₁.walk.toSubgraph.edgeSet) ∪ (Sym2.map f₂ '' P₂.walk.toSubgraph.edgeSet)) ∪
              (edgeUnion L₁_G ∪ edgeUnion L₂_G ∪ edgeUnion L₃_G) = E₁ ∪ E₂ ∪ E₃ := by
            rw [← hu1, ← hu2, ← hu3]
            ac_rfl
          rw [hunion_eq]
          ext e
          simp only [Set.mem_union]
          induction e using Sym2.ind with | _ a b =>
          constructor
          · rintro ((⟨e₀, he₀, heq⟩ | ⟨e₀, he₀, heq⟩) | ⟨e₀, he₀, heq⟩)
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
            · induction e₀ using Sym2.ind with | _ x y =>
              simp only [Sym2.map_mk, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he₀
              · exact he₀.symm
          · intro hab
            by_cases ha1 : a ∈ K₁
            · left; left
              have hbS1 : b ∈ S₁ := by
                rcases hK₁_closed a ha1 b hab with rfl | hb1
                · exact Or.inr rfl
                · exact Or.inl hb1
              exact ⟨s(⟨a, Or.inl ha1⟩, ⟨b, hbS1⟩), hab, rfl⟩
            · by_cases hb1 : b ∈ K₁
              · left; left
                have haS1 : a ∈ S₁ := by
                  rcases hK₁_closed b hb1 a hab.symm with rfl | ha1'
                  · exact Or.inr rfl
                  · exact Or.inl ha1'
                exact ⟨s(⟨a, haS1⟩, ⟨b, Or.inl hb1⟩), hab, rfl⟩
              · by_cases ha2 : a ∈ K₂
                · left; right
                  have hbS2 : b ∈ S₂ := by
                    rcases hK₂_closed a ha2 b hab with rfl | hb2
                    · exact Or.inr rfl
                    · exact Or.inl hb2
                  exact ⟨s(⟨a, Or.inl ha2⟩, ⟨b, hbS2⟩), hab, rfl⟩
                · by_cases hb2 : b ∈ K₂
                  · left; right
                    have haS2 : a ∈ S₂ := by
                      rcases hK₂_closed b hb2 a hab.symm with rfl | ha2'
                      · exact Or.inr rfl
                      · exact Or.inl ha2'
                    exact ⟨s(⟨a, haS2⟩, ⟨b, Or.inl hb2⟩), hab, rfl⟩
                  · right
                    exact ⟨s(⟨a, ⟨ha1, ha2⟩⟩, ⟨b, ⟨hb1, hb2⟩⟩), hab, rfl⟩
        · -- `L.length = Fintype.card W / 2`
          have hlen_L : L.length = 1 + L₁_r.length + L₂_r.length + L₃.length := by
            simp [L, L₁_G, L₂_G, L₃_G]; omega
          have hev1 : Even (Fintype.card S₁) := by
            have h := even_card_oddVerts H₁
            have hall : oddVerts H₁ = Finset.univ := by ext x; simp [oddVerts, hH₁_odd x]
            rw [hall, Finset.card_univ] at h; exact h
          have hev2 : Even (Fintype.card S₂) := by
            have h := even_card_oddVerts H₂
            have hall : oddVerts H₂ = Finset.univ := by ext x; simp [oddVerts, hH₂_odd x]
            rw [hall, Finset.card_univ] at h; exact h
          have hcard_sum : Fintype.card S₁ + Fintype.card S₂ + Fintype.card S₃ = Fintype.card W + 2 := by
            have hc1 : Fintype.card S₁ = (Finset.univ.filter (fun v : W => v ∈ S₁)).card := by
              rw [Fintype.card_subtype]
            have hc2 : Fintype.card S₂ = (Finset.univ.filter (fun v : W => v ∈ S₂)).card := by
              rw [Fintype.card_subtype]
            have hc3 : Fintype.card S₃ = (Finset.univ.filter (fun v : W => v ∈ S₃)).card := by
              rw [Fintype.card_subtype]
            let F₁ := Finset.univ.filter (fun v : W => v ∈ K₁)
            let F₂ := Finset.univ.filter (fun v : W => v ∈ K₂)
            let F₃ := Finset.univ.filter (fun v : W => v ∈ S₃)
            have hc3' : Fintype.card S₃ = F₃.card := hc3
            have hS1_eq : Finset.univ.filter (fun v : W => v ∈ S₁) = insert z F₁ := by
              ext v; simp [S₁, F₁]
            have hS2_eq : Finset.univ.filter (fun v : W => v ∈ S₂) = insert z F₂ := by
              ext v; simp [S₂, F₂]
            have hz1 : z ∉ F₁ := by simp [F₁, hz_not_K₁]
            have hz2 : z ∉ F₂ := by simp [F₂, hz_not_K₂]
            have hd12 : Disjoint F₁ F₂ := by
              rw [Finset.disjoint_left]; intro v h1 h2
              exact hdisj_K₁₂ v ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
            have hd12_3 : Disjoint (F₁ ∪ F₂) F₃ := by
              rw [Finset.disjoint_left]; intro v h12 h3
              have h3' := (Finset.mem_filter.mp h3).2
              rcases Finset.mem_union.mp h12 with h1 | h2
              · exact h3'.1 (Finset.mem_filter.mp h1).2
              · exact h3'.2 (Finset.mem_filter.mp h2).2
            have huniv : F₁ ∪ F₂ ∪ F₃ = Finset.univ := by
              ext v
              simp only [Finset.mem_union, F₁, F₂, F₃, Finset.mem_filter, Finset.mem_univ,
                true_and, S₃, iff_true]
              by_cases h1 : v ∈ K₁
              · exact Or.inl (Or.inl h1)
              · by_cases h2 : v ∈ K₂
                · exact Or.inl (Or.inr h2)
                · exact Or.inr ⟨h1, h2⟩
            rw [hc1, hc2, hc3', hS1_eq, hS2_eq,
                Finset.card_insert_of_notMem hz1, Finset.card_insert_of_notMem hz2]
            have htot : F₁.card + F₂.card + F₃.card = Fintype.card W := by
              rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd12_3,
                  huniv, Finset.card_univ]
            omega
          have hpos1 : 2 ≤ Fintype.card S₁ := by
            have h1 : ({z₁, ⟨a₁, Or.inl ha₁_K₁⟩} : Finset S₁).card ≤ Fintype.card S₁ :=
              Finset.card_le_univ _
            have hne : z₁ ≠ ⟨a₁, Or.inl ha₁_K₁⟩ := fun h => ha₁.ne (congrArg Subtype.val h)
            rw [Finset.card_pair hne] at h1; exact h1
          have hpos2 : 2 ≤ Fintype.card S₂ := by
            have h2 : ({z₂, ⟨a₂, Or.inl ha₂_K₂⟩} : Finset S₂).card ≤ Fintype.card S₂ :=
              Finset.card_le_univ _
            have hne : z₂ ≠ ⟨a₂, Or.inl ha₂_K₂⟩ := fun h => ha₂.ne (congrArg Subtype.val h)
            rw [Finset.card_pair hne] at h2; exact h2
          rcases hev1 with ⟨k₁, hk₁⟩
          rcases hev2 with ⟨k₂, hk₂⟩
          omega
        · -- `endCount L z = 0`
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              endCount_cons, endCount_append, endCount_append]
          have hz_not_P12 : ¬(z = P₁₂.fst ∨ z = P₁₂.snd) := by
            push Not
            exact ⟨fun h => hz_not_K₁ (h ▸ hu₁_K₁), fun h => hz_not_K₂ (h ▸ hu₂_K₂)⟩
          have hz_L1 : endCount L₁_G z = 0 := by
            have h1 := endCount_map_apply f₁ hf₁ L₁_r z₁
            have h2 := hL₁_r_end z₁
            rw [endCount_cons, hL₁_end z₁] at h2
            have hp1 : z₁ = P₁.fst ∨ z₁ = P₁.snd := hP₁_z
            simp only [hp1, ↓reduceIte] at h2
            change endCount L₁_G z = endCount L₁_r z₁ at h1
            omega
          have hz_L2 : endCount L₂_G z = 0 := by
            have h1 := endCount_map_apply f₂ hf₂ L₂_r z₂
            have h2 := hL₂_r_end z₂
            rw [endCount_cons, hL₂_end z₂] at h2
            have hp2 : z₂ = P₂.fst ∨ z₂ = P₂.snd := hP₂_z
            simp only [hp2, ↓reduceIte] at h2
            change endCount L₂_G z = endCount L₂_r z₂ at h1
            omega
          have hz_L3 : endCount L₃_G z = 0 := by
            have h1 := endCount_map_apply f₃ hf₃ L₃ z₃
            change endCount L₃_G z = endCount L₃ z₃ at h1
            rw [h1, hL₃_z]
          simp [hz_not_P12, hz_L1, hz_L2, hz_L3]
        · -- `∀ v ≠ z, endCount L v = 1`
          intro v hvz
          rw [show L = P₁₂ :: (L₁_G ++ L₂_G ++ L₃_G) from rfl,
              endCount_cons, endCount_append, endCount_append]
          by_cases hv1 : v ∈ K₁
          · have hv_not_S2 : ∀ x : S₂, f₂ x ≠ v := by
              intro x hx
              rcases x.property with hxK2 | hxz
              · exact hdisj_K₁₂ v ⟨hv1, hx ▸ hxK2⟩
              · exact hvz (hx.symm.trans hxz)
            have hv_not_S3 : ∀ x : S₃, f₃ x ≠ v := fun x hx =>
              x.property.1 ((show x.val = v from hx).symm ▸ hv1)
            have he2 : endCount L₂_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₂ hf₂ L₂_r hv_not_S2
            have he3 : endCount L₃_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₃ hf₃ L₃ hv_not_S3
            let v₁ : S₁ := ⟨v, Or.inl hv1⟩
            have he1 : endCount L₁_G v = endCount L₁_r v₁ := endCount_map_apply f₁ hf₁ L₁_r v₁
            have htot1 := hL₁_r_end v₁
            rw [endCount_cons, hL₁_end v₁] at htot1
            have hv_ne_u2 : v ≠ u₂.val := fun h => hdisj_K₁₂ v ⟨hv1, h ▸ hu₂_K₂⟩
            have hp1_iff : (v₁ = P₁.fst ∨ v₁ = P₁.snd) ↔ v = u₁.val := by
              rcases hP₁_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
                have hne : v₁ ≠ z₁ := fun h => hvz (congrArg Subtype.val h)
                simp [hne, Subtype.ext_iff, v₁]
              · rw [h1, h2]
                have hne : v₁ ≠ z₁ := fun h => hvz (congrArg Subtype.val h)
                simp [hne, Subtype.ext_iff, v₁]
            rw [he1, he2, he3]
            by_cases hvu : v = u₁.val
            · have hp1 : v₁ = P₁.fst ∨ v₁ = P₁.snd := hp1_iff.mpr hvu
              simp only [hp1, ↓reduceIte] at htot1
              simp [P₁₂, hvu]; omega
            · have hp1 : ¬(v₁ = P₁.fst ∨ v₁ = P₁.snd) := fun h => hvu (hp1_iff.mp h)
              simp only [hp1, ↓reduceIte] at htot1
              simp [P₁₂, hvu, hv_ne_u2]; omega
          · by_cases hv2 : v ∈ K₂
            · have hv_not_S1 : ∀ x : S₁, f₁ x ≠ v := by
                intro x hx
                rcases x.property with hxK1 | hxz
                · exact hv1 (hx ▸ hxK1)
                · exact hvz (hx.symm.trans hxz)
              have hv_not_S3 : ∀ x : S₃, f₃ x ≠ v := fun x hx =>
                x.property.2 ((show x.val = v from hx).symm ▸ hv2)
              have he1 : endCount L₁_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₁ hf₁ L₁_r hv_not_S1
              have he3 : endCount L₃_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₃ hf₃ L₃ hv_not_S3
              let v₂ : S₂ := ⟨v, Or.inl hv2⟩
              have he2 : endCount L₂_G v = endCount L₂_r v₂ := endCount_map_apply f₂ hf₂ L₂_r v₂
              have htot2 := hL₂_r_end v₂
              rw [endCount_cons, hL₂_end v₂] at htot2
              have hv_ne_u1 : v ≠ u₁.val := fun h => hv1 (h ▸ hu₁_K₁)
              have hp2_iff : (v₂ = P₂.fst ∨ v₂ = P₂.snd) ↔ v = u₂.val := by
                rcases hP₂_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h1, h2]
                  have hne : v₂ ≠ z₂ := fun h => hvz (congrArg Subtype.val h)
                  simp [hne, Subtype.ext_iff, v₂]
                · rw [h1, h2]
                  have hne : v₂ ≠ z₂ := fun h => hvz (congrArg Subtype.val h)
                  simp [hne, Subtype.ext_iff, v₂]
              rw [he1, he2, he3]
              by_cases hvu : v = u₂.val
              · have hp2 : v₂ = P₂.fst ∨ v₂ = P₂.snd := hp2_iff.mpr hvu
                simp only [hp2, ↓reduceIte] at htot2
                simp [P₁₂, hvu]; omega
              · have hp2 : ¬(v₂ = P₂.fst ∨ v₂ = P₂.snd) := fun h => hvu (hp2_iff.mp h)
                simp only [hp2, ↓reduceIte] at htot2
                simp [P₁₂, hv_ne_u1, hvu]; omega
            · -- `v ∈ S₃ \ {z}`!
              have hv_not_S1 : ∀ x : S₁, f₁ x ≠ v := by
                intro x hx
                rcases x.property with hxK1 | hxz
                · exact hv1 (hx ▸ hxK1)
                · exact hvz (hx.symm.trans hxz)
              have hv_not_S2 : ∀ x : S₂, f₂ x ≠ v := by
                intro x hx
                rcases x.property with hxK2 | hxz
                · exact hv2 (hx ▸ hxK2)
                · exact hvz (hx.symm.trans hxz)
              have he1 : endCount L₁_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₁ hf₁ L₁_r hv_not_S1
              have he2 : endCount L₂_G v = 0 := endCount_map_eq_zero_of_not_mem_range f₂ hf₂ L₂_r hv_not_S2
              let v₃ : S₃ := ⟨v, ⟨hv1, hv2⟩⟩
              have hv₃_ne : v₃ ≠ z₃ := fun h => hvz (congrArg Subtype.val h)
              have he3 : endCount L₃_G v = 1 :=
                (endCount_map_apply f₃ hf₃ L₃ v₃).trans (hL₃_end v₃ hv₃_ne)
              have hv_ne_u1 : v ≠ u₁.val := fun h => hv1 (h ▸ hu₁_K₁)
              have hv_ne_u2 : v ≠ u₂.val := fun h => hv2 (h ▸ hu₂_K₂)
              simp [P₁₂, hv_ne_u1, hv_ne_u2, he1, he2, he3]

/-- **`lovasz_one_even` (`Finset G.Subgraph` form):** -/
private theorem lovasz_one_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V) (hz : Even (G.degree z)) (hodd : ∀ v : V, v ≠ z → Odd (G.degree v)) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, Erdos583.IsPathSubgraph H) ∧
      IsDecomposition G D ∧
      D.card ≤ Fintype.card V / 2 := by
  classical
  obtain ⟨L, hL, hlen, _, _⟩ := lovasz_one_even_list G z hz hodd
  obtain ⟨D, hP, hDec, hCard⟩ := hL.toFinset_decomp
  exact ⟨D, hP, hDec, hCard.trans (le_of_eq hlen)⟩

/-- **Unconditional `PTree` for EVERY Connected Graph with 1 Even-Degree Vertex (`n ≥ 2`)!** -/
private theorem pTree_of_one_even {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj]
    (hB : B.Connected) (hcard2 : 2 ≤ Fintype.card W)
    (z : W) (hz : Even (B.degree z)) (hodd : ∀ v : W, v ≠ z → Odd (B.degree v)) :
    PTree B := by
  obtain ⟨L, hL, hlen, _, _⟩ := lovasz_one_even_list B z hz hodd
  have hodd_many : Fintype.card W - 1 ≤ (oddVerts B).card := by
    have hsub : Finset.univ.erase z ⊆ oddVerts B := by
      intro v hv
      rw [Finset.mem_erase] at hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd v hv.1⟩
    calc Fintype.card W - 1
        = (Finset.univ.erase z).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      _ ≤ (oddVerts B).card := Finset.card_le_card hsub
  exact pTree_of_at_most_one_even_decomp B hB hcard2 hodd_many hL (le_of_eq hlen)


/- === Tuple-list bridge to PTree === -/

private lemma pTree_of_tuple_spec {k : ℕ} {B : SimpleGraph (Fin k)}
    (hspec : ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1) :
    PTree B := by
  intro y t ht
  let t' : Fin k → ℕ := fun v => if v = y then 0 else t v
  have ht' : ∀ v : Fin k, t' v ≤ 2 := by
    intro v
    by_cases hvy : v = y
    · simp [t', hvy]
    · simp [t', hvy]; exact ht v hvy
  obtain ⟨L, hvalid, hpair, hunion, hS1, hS2⟩ := hspec y t' ht'
  have hlift : ∀ (M : List (Fin k × Fin k × B.Subgraph)),
      (∀ x ∈ M, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) →
      ∃ L' : List (PathPiece B), L'.map (fun P => (P.fst, P.snd, P.walk.toSubgraph)) = M := by
    intro M
    induction M with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons x rest ih =>
      intro hv
      obtain ⟨hne, p, hp, hsub⟩ := hv x List.mem_cons_self
      obtain ⟨rest', hrest'⟩ := ih (fun z hz => hv z (List.mem_cons_of_mem x hz))
      refine ⟨⟨x.1, x.2.1, p, hp, hne⟩ :: rest', ?_⟩
      simp only [List.map_cons, hsub, hrest']
  obtain ⟨L', hL'_map⟩ := hlift L hvalid
  have hdisj : PairwiseEdgeDisj L' := by
    rw [← hL'_map, List.pairwise_map] at hpair
    exact hpair
  have hedge : edgeUnion L' = B.edgeSet := by
    rw [← hunion, ← hL'_map]
    ext e
    simp only [edgeUnion, Set.mem_iUnion, List.mem_map, exists_prop]
    constructor
    · rintro ⟨P, hPL', he⟩
      exact ⟨(P.fst, P.snd, P.walk.toSubgraph), ⟨P, hPL', rfl⟩, he⟩
    · rintro ⟨x, ⟨P, hPL', rfl⟩, he⟩
      exact ⟨P, hPL', he⟩
  have hend : ∀ v : Fin k, endCount L' v = L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) := by
    intro v
    rw [← hL'_map, List.countP_map]
    unfold endCount
    congr 1
    funext P
    simp only [Function.comp_apply]
    by_cases h : v = P.fst ∨ v = P.snd
    · have h' : P.fst = v ∨ P.snd = v := h.imp Eq.symm Eq.symm
      simp [h, h']
    · have h' : ¬(P.fst = v ∨ P.snd = v) := fun h'' => h (h''.imp Eq.symm Eq.symm)
      simp [h, h']
  have hsum_eq : ∑ v ∈ Finset.univ.erase y, Nat.dist (endCount L' v) (t v) =
      ∑ v ∈ Finset.univ.erase y, Int.natAbs ((L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v)) : ℤ) - (t' v : ℤ)) := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvy : v ≠ y := (Finset.mem_erase.mp hv).1
    rw [hend v]
    simp only [t', hvy, ↓reduceIte]
    unfold Nat.dist
    omega
  refine ⟨L', ⟨hdisj, hedge⟩, ?_, ?_⟩
  · rw [Fintype.card_fin, hsum_eq]; exact hS1
  · rw [Fintype.card_fin, hend y, hsum_eq]; exact hS2

end Helpers

def H1 : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    5 ≤ k →
    B.Connected →
    (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
    3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
    (∃ v : Fin k, 3 ≤ B.degree v) →
    (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
    (∀ v : Fin k, B.degree v ≤ 5) →
    ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1

def H2 : Prop :=
  ∀ (k : ℕ) (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
    5 ≤ k →
    B.Connected →
    (∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected) →
    3 ≤ (Finset.univ.filter (fun v : Fin k => Even (B.degree v))).card →
    (∃ v : Fin k, 3 ≤ B.degree v) →
    (Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b) →
    (∃ v : Fin k, 6 ≤ B.degree v) →
    ∀ (y : Fin k) (t : Fin k → ℕ), (∀ v, t v ≤ 2) →
      ∃ L : List (Fin k × Fin k × B.Subgraph),
        (∀ x ∈ L, x.1 ≠ x.2.1 ∧ ∃ p : B.Walk x.1 x.2.1, p.IsPath ∧ p.toSubgraph = x.2.2) ∧
        L.Pairwise (fun x y => Disjoint x.2.2.edgeSet y.2.2.edgeSet) ∧
        (⋃ x ∈ L, x.2.2.edgeSet) = B.edgeSet ∧
        let e (v : Fin k) : ℕ := L.countP (fun x => decide (x.1 = v ∨ x.2.1 = v))
        let S : ℕ := ∑ v ∈ Finset.univ.erase y, Int.natAbs ((e v : ℤ) - (t v : ℤ))
        S + 1 ≤ k ∧ e y + S ≤ k + 1

theorem main : H1 → H2 → type_of% @Erdos583.erdos_583 := by
  intro hH1 hH2
  suffices hTwoConn : ∀ (k : ℕ) (B : SimpleGraph (Fin k)), IsTwoConnected B → PTree B by
    exact fun {V} _ G hG => erdos_583_of_pTree_twoConnected hTwoConn G hG
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro B h2c
    classical
    have hk3 : 3 ≤ k := by simpa [Fintype.card_fin] using h2c.1
    by_cases hk_eq3 : k = 3
    · subst hk_eq3
      exact pTree_of_card_three B (Fintype.card_fin 3) h2c
    · by_cases hk_eq4 : k = 4
      · subst hk_eq4
        exact pTree_of_card_four B h2c
      · have hk5 : 5 ≤ k := by omega
        let E := Finset.univ.filter (fun v : Fin k => Even (B.degree v))
        have hmemE : ∀ v : Fin k, v ∈ E ↔ Even (B.degree v) := fun v => by simp [E]
        by_cases hE_lt3 : E.card < 3
        · have hcases : E.card = 0 ∨ E.card = 1 ∨ E.card = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · have hodd : ∀ v : Fin k, Odd (B.degree v) := fun v =>
              Nat.not_even_iff_odd.mp fun hv =>
                Finset.notMem_empty v (Finset.card_eq_zero.mp h0 ▸ (hmemE v).mpr hv)
            exact pTree_of_all_odd B hodd
          · obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
            have hz : Even (B.degree z) :=
              (hmemE z).mp (hz_eq ▸ Finset.mem_singleton_self z)
            have hodd : ∀ v : Fin k, v ≠ z → Odd (B.degree v) := fun v hvz =>
              Nat.not_even_iff_odd.mp fun hv =>
                hvz (Finset.mem_singleton.mp (hz_eq ▸ (hmemE v).mpr hv))
            exact pTree_of_one_even B h2c.2.1 (by simp; omega) z hz hodd
          · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
            have ha : Even (B.degree a) :=
              (hmemE a).mp (hab_eq ▸ Finset.mem_insert_self a {b})
            have hb : Even (B.degree b) :=
              (hmemE b).mp (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
            have hodd : ∀ v : Fin k, v ≠ a → v ≠ b → Odd (B.degree v) := fun v hva hvb =>
              Nat.not_even_iff_odd.mp fun hv => by
                have hm : v ∈ ({a, b} : Finset (Fin k)) := hab_eq ▸ (hmemE v).mpr hv
                simp [hva, hvb] at hm
            exact pTree_of_two_even B h2c.2.1 hab ha hb hodd
        · have h3ev : 3 ≤ E.card := by omega
          by_cases hmax2 : ∀ v : Fin k, B.degree v ≤ 2
          · exact pTree_of_two_connected_max_deg_le_two B h2c hmax2
          · have hex3 : ∃ v : Fin k, 3 ≤ B.degree v := by
              push Not at hmax2
              rcases hmax2 with ⟨v, hv⟩
              exact ⟨v, by omega⟩
            by_cases hseries : Odd k → ∀ w a b : Fin k, B.degree w = 2 → B.Adj w a → B.Adj w b → a ≠ b → B.Adj a b
            · have h2c_del : ∀ v : Fin k, (B.induce {x : Fin k | x ≠ v}).Connected := h2c.2.2
              by_cases hmax5 : ∀ v : Fin k, B.degree v ≤ 5
              · exact pTree_of_tuple_spec (hH1 k B hk5 h2c.2.1 h2c_del h3ev hex3 hseries hmax5)
              · have hex6 : ∃ v : Fin k, 6 ≤ B.degree v := by
                  push Not at hmax5
                  rcases hmax5 with ⟨v, hv⟩
                  exact ⟨v, by omega⟩
                exact pTree_of_tuple_spec (hH2 k B hk5 h2c.2.1 h2c_del h3ev hex3 hseries hex6)
            · push Not at hseries
              rcases hseries with ⟨hodd_k, w, a, b, hdeg_w, hwa, hwb, hab, hnab⟩
              exact pTree_series_odd_fin hodd_k hk5 B h2c w hdeg_w a b hwa hwb hab hnab (ih (k - 1) (by omega))

end OMA.R_Erdos583_erdos_583_R2
