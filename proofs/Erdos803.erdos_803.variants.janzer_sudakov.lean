import FormalConjectures.ErdosProblems.«803»

/-!
A graph with `n log n` edges and `n` large has a matching on exactly `2 (k + 1)` vertices. It is
1-balanced, has an edge, and its order depends only on `k`, so a small `c` finishes the proof.

Reused from the incumbent: the overall strategy (a bounded matching as the balanced subgraph, with
`D = 1` and `c` chosen from the fixed order), the induction on the size of the matching by adding one
edge with `Subgraph.IsMatching.sup` and `subgraphOfAdj`, the count showing that some edge avoids the
vertices of the current matching (edges meeting `S` lie in the image of `S ×ˢ univ`), the filter for
`log n`, degree one via the `existsUnique_adj` lemma, and the positivity of the number of edges.
-/

open Filter SimpleGraph Subgraph Set

theorem OMA.solution : type_of% @Erdos803.erdos_803.variants.janzer_sudakov := by
  classical
  refine ⟨1, fun k => (exists_pos_mul_lt one_pos ?_).imp fun c h => ⟨h.1, ?_⟩⟩
  swap
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (2 * k), eventually_gt_atTop 0] with n l p G e
  have P : ∀ t ≤ k + 1, ∃ H : G.Subgraph, H.IsMatching ∧ H.verts.ncard = 2 * t :=
    Nat.rec (fun _ => ⟨⊥, by simp [IsMatching]⟩) fun t i q => by
    let ⟨H, m, s⟩ := i (by omega)
    obtain ⟨⟨u, v⟩, a, b⟩ := exists_mem_notMem_of_ncard_lt_ncard
      (s := Sym2.mk.uncurry '' H.verts ×ˢ univ) (t := G.edgeSet) ((ncard_image_le).trans_lt (by
        simp [ncard_prod, s] at l q ⊢
        rify at p q ⊢
        nlinarith))
    have z : Disjoint H.verts {u, v} := disjoint_left.2 fun x h j =>
      let ⟨y, q⟩ := Sym2.mem_iff.2 j
      b ⟨(x, y), ⟨h, ⟨⟩⟩, q.symm⟩
    exact ⟨_, m.sup (.subgraphOfAdj a) (by apply z.mono <;> apply support_subset_verts),
      (ncard_union_eq z).trans (by simp [s, Adj.ne a]; rfl)⟩
  let ⟨H, m, s⟩ := P _ le_rfl
  let ⟨u, i⟩ := nonempty_of_ncard_ne_zero (s := H.verts) (by omega)
  let ⟨v, w, _⟩ := m i
  have : Nonempty H.verts := ⟨u, i⟩
  have r (x) {_ : Fintype (H.coe.neighborSet x)} : H.coe.degree x = 1 :=
    (coe_degree ..).trans (degree_eq_one_iff_existsUnique_adj.2 (m x.2))
  refine ⟨H, by omega, by simp [IsBalanced, maxDegree, minDegree, r, Finset.image_const], ?_⟩
  rw [s, mul_rotate]
  exact h.2.le.trans (Nat.one_le_cast.2 ((ncard_pos (toFinite H.edgeSet)).2 ⟨s(u, v), w⟩))
