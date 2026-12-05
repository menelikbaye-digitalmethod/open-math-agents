import FormalConjectures.ErdosProblems.«184»

/-!
A shorter proof of the Erdős–Gallai logarithmic decomposition bound.

Reused from the incumbent: the greedy long-cycle argument as a whole; the theorem `E` (a longest path has an endpoint
of degree at most `k` when no cycle is longer than `k`, with the same closing of a path to a cycle; delete that vertex
and recurse); the verification that a cycle and a single edge satisfy `IsCycleOrEdge`; the disjointness argument for
inserting a subgraph; the potential `log (m + 1)` with its estimate through `log x ≤ x - 1`; the bound
`m < n ^ 2` through `choose`.

New here: instead of a recursion over the remaining graph, take an edge-disjoint family `D` of cycles and edges that
minimises `#D + 3 n log (uncovered + 1)`. If an edge is uncovered, minimality bounds every further cycle or edge by
`uncovered / (2 n)`, and `E` contradicts this. `E` works on a fixed vertex type, removes the edges from the endpoint
to the first `k` path vertices, and shrinks a finite set that contains the support. The induction over induced
subgraphs, the separate logarithm lemma and the extra imports are gone.
-/

open Finset SimpleGraph Erdos184 Walk
open scoped Classical

theorem E {V} (k) (F : SimpleGraph V) (X : Finset V) (c : F.support ⊆ X) (T : 1 ≤ k) [Finite V]
    (h : ∀ {v} (p : F.Walk v v), p.IsCycle → p.length ≤ k) : F.edgeSet.ncard ≤ k * #X := by
  by_contra! l
  obtain ⟨⟨a, b⟩, e⟩ := (Set.ncard_pos).1 (pos_of_gt l)
  have ⟨u, _, p, P, M⟩ := @exists_isPath_forall_isPath_length_le_length _ F ⟨a⟩ _
  let A := (s(u, p.getVert <| · + 1)) '' Set.Iio k
  have j := card_erase_lt_of_mem (c ⟨_, p.adj_snd (not_nil_iff_lt_length.2 (M _ _ _ (.of_adj e)))⟩)
  have g := Set.ncard_le_ncard_sdiff_add_ncard F.edgeSet A
  have q : A.ncard ≤ k := (Set.ncard_image_le).trans (by simp)
  rw [← edgeSet_deleteEdges] at g
  nlinarith [E k (F.deleteEdges A) (X.erase u) (fun x ⟨y, w⟩ => by
    have ⟨r, w⟩ := deleteEdges_adj.1 w
    refine mem_erase.2 ⟨?_, c ⟨y, r⟩⟩
    rintro rfl
    obtain ⟨_ | i, rfl, _⟩ := mem_support_iff_exists_getVert.1 (by_contra fun t => by simpa using M _ _ (.cons r.symm p) (P.cons t))
    · simp at r
    have : k ≤ i := not_lt.1 fun t => w ⟨i, t, rfl⟩
    have := h (.cons r.symm (p.take (i + 1))) (isCycle_iff_isPath_tail_and_le_length.2
        ⟨by simpa using P.take _, by simp; omega⟩)
    simp at this; omega) T fun p Q => by simpa using h _ (Q.mapLe (deleteEdges_le A))]
termination_by #X
decreasing_by exact j

theorem OMA.solution : type_of% @Erdos184.erdos_184.variants.n_log_n := by
  refine ⟨_, (Asymptotics.isBigO_refl _ _).const_mul_left 6, fun {V} _ _ G => ?_⟩
  set n := Fintype.card V
  let U (D : Finset G.Subgraph) := G.edgeSet \ ⋃ H ∈ D, H.edgeSet
  obtain ⟨D, ⟨x, y⟩, M⟩ := Set.exists_min_image {D : Finset G.Subgraph | (∀ H ∈ D, IsCycleOrEdge H.coe) ∧ (D : Set G.Subgraph).PairwiseDisjoint (·.edgeSet)}
    (fun D => #D + 3 * n * Real.log ((U D).ncard + 1)) (Set.toFinite _) ⟨∅, by simp⟩
  have R : U D = ∅ := Set.subset_empty_iff.1 <| by
    rintro ⟨a, b⟩ t
    have s : G.Adj a b := t.1
    have h := Fintype.card_pos_iff.2 ⟨a⟩
    have L (H : G.Subgraph) (z : IsCycleOrEdge H.coe) (w : H.edgeSet ⊆ U D) : H.edgeSet.ncard ≤ (U D).ncard / (n * 2) := by
      refine (Nat.le_div_iff_mul_le (by omega)).2 (Nat.lt_succ_iff.1 ?_)
      have o := M (insert H D) ⟨by simpa [z] using x, coe_insert H D ▸ y.insert fun J j _ =>
        Set.disjoint_left.2 fun e f g => (w f).2 (Set.mem_biUnion j g)⟩
      have q := Set.ncard_sdiff_add_ncard_of_subset w
      rw [show U D \ _ = U (insert H D) by simp [U, Set.sdiff_sdiff, Set.union_comm]] at q
      have c := @Real.log_le_sub_one_of_pos (((U (insert H D)).ncard + 1) / ((U D).ncard + 1)) (by positivity)
      rw [Real.log_div (by positivity) (by positivity)] at c
      field_simp at c
      have g := card_insert_le H D
      rify at q g ⊢
      nlinarith [mul_le_mul_of_nonneg_left c n.cast_nonneg]
    have : (U D).ncard ≤ _ * n := edgeSet_deleteEdges (⋃ H ∈ D, H.edgeSet) ▸ E _ (G.deleteEdges _) univ (by simp) (by
      simpa using L (G.subgraphOfAdj s) (.inr (by
        have := (IsTree.coe_subgraphOfAdj s).card_edgeFinset
        simp [card_pair s.ne] at this; convert this)) (by simpa using t)) fun p q => by
          have Q := q.mapLe (deleteEdges_le _)
          have := L (Walk.toSubgraph _) (.inl ⟨(toSubgraph_connected _).coe, fun w => by simpa [Subgraph.degree, -toSubgraph_map] using Q.ncard_neighborSet_toSubgraph_eq_two (by simpa using w.2)⟩) fun e => by simpa [U] using p.edges_subset_edgeSet (e := e)
          rwa [edgeSet_toSubgraph, ← coe_edges_toFinset, Set.ncard_coe_finset, List.toFinset_card_of_nodup Q.edges_nodup, length_edges, length_map] at this
    nlinarith [(Set.ncard_pos).2 ⟨_, t⟩, Nat.div_mul_le_self (U D).ncard (n * 2)]
  refine ⟨D, x, ⟨y, (Set.iUnion₂_subset fun H _ => H.edgeSet_subset).antisymm (Set.sdiff_eq_empty.1 R)⟩, ?_⟩
  have o := M ∅ (by simp)
  obtain h | h := eq_or_ne n 0
  · simp_all
  have t := Real.log_le_log (by positivity) (mod_cast G.card_edgeFinset_le_card_choose_two.trans_lt (Nat.choose_lt_pow h le_rfl) : (#G.edgeFinset + 1 : ℝ) ≤ n ^ 2)
  simp [R] at o
  rw [← Set.ncard_coe_finset, coe_edgeFinset] at t
  simp [U] at o t
  nlinarith [mul_le_mul_of_nonneg_left t n.cast_nonneg]
