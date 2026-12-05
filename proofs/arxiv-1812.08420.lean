import OMAStatements.S_arxiv_1812_08420

-- Disproof of arxiv-1812.08420 (Conjecture 3 of Dailly, Foucaud, and Hansberg)
-- Credit: @carterleffen

/-!
# Disproof of the strengthened Murty–Simon bound for non-bipartite diameter-2-critical graphs

We refute `OMA.S_arxiv_1812_08420.main` (Conjecture 3 of Dailly, Foucaud, and Hansberg,
arXiv:1812.08420) by constructing an explicit 12-vertex, 32-edge non-bipartite
diameter-2-critical graph `counterG` on `Fin 12`:

* `counterG` has 12 vertices, so it is not isomorphic to the 6-vertex graph `H5`.
* `counterG` contains the triangle `0 - 1 - 6 - 0`, so it is not bipartite.
* Every pair of vertices lies at distance at most 2, and `0` and `3` are non-adjacent,
  so `counterG.diam = 2`.
* Deleting any of the 32 edges destroys the unique path of length at most 2 between an
  explicit witness pair `(u, v)`, raising the extended diameter to at least 3 and hence
  forcing the diameter to differ from 2 (whether the deleted graph stays connected or
  becomes disconnected).
* Finally, `32 ≤ counterG.edgeFinset.card`, contradicting the conjectured upper bound
  `(12 - 1)^2 / 4 + 1 = 31`.
-/

namespace OMA.Disproof_arxiv_1812_08420

open SimpleGraph

/-- Upper-triangular adjacency predicate for the 12-vertex, 32-edge counterexample. -/
private def adjLt : ℕ → ℕ → Bool
  | 0, 1 | 0, 2 | 0, 6 | 0, 10 | 0, 11 => true
  | 1, 5 | 1, 6 | 1, 8 | 1, 9 | 1, 10 => true
  | 2, 3 | 2, 6 | 2, 9 => true
  | 3, 4 | 3, 6 | 3, 7 | 3, 11 => true
  | 4, 5 | 4, 7 | 4, 11 => true
  | 5, 6 | 5, 7 | 5, 8 | 5, 10 | 5, 11 => true
  | 6, 7 | 6, 9 | 6, 11 => true
  | 7, 8 | 7, 9 => true
  | 8, 9 => true
  | 10, 11 => true
  | _, _ => false

/-- Symmetric irreflexive Boolean adjacency matrix of `counterG`. -/
private def adj (u v : Fin 12) : Bool :=
  if u.val < v.val then adjLt u.val v.val
  else if v.val < u.val then adjLt v.val u.val
  else false

private lemma adj_symm (u v : Fin 12) : adj u v = adj v u := by
  simp only [adj]
  split_ifs <;> first | rfl | omega

private lemma adj_loopless (u : Fin 12) : adj u u = false := by
  simp [adj]

/-- The 12-vertex, 32-edge non-bipartite diameter-2-critical counterexample graph. -/
private def counterG : SimpleGraph (Fin 12) where
  Adj u v := adj u v = true
  symm := ⟨fun u v h => by rw [adj_symm u v] at h; exact h⟩
  loopless := ⟨fun u h => by rw [adj_loopless u] at h; exact Bool.false_ne_true h⟩

/-- Adjacency predicate after deleting the undirected edge `{a, b}`. -/
private def adjDel (a b x y : Fin 12) : Bool :=
  adj x y && !((x == a && y == b) || (x == b && y == a))

/-- For each edge `{a, b}` with `a < b`, a non-adjacent witness pair `(u, v)` whose unique
path of length 2 uses `{a, b}`. -/
private def critPairLt : ℕ → ℕ → Fin 12 × Fin 12
  | 0, 1 | 1, 8 => (0, 8)
  | 0, 2 | 0, 10 => (2, 10)
  | 0, 6 | 6, 7 => (0, 7)
  | 0, 11 | 4, 11 => (0, 4)
  | 1, 5 | 4, 5 => (1, 4)
  | 1, 6 | 3, 6 => (1, 3)
  | 1, 9 | 1, 10 => (9, 10)
  | 2, 3 | 3, 4 => (2, 4)
  | 2, 6 | 5, 6 => (2, 5)
  | 2, 9 | 8, 9 => (2, 8)
  | 3, 7 | 7, 8 => (3, 8)
  | 3, 11 | 10, 11 => (3, 10)
  | 4, 7 | 7, 9 => (4, 9)
  | 5, 7 | 5, 10 => (7, 10)
  | 5, 8 | 5, 11 => (8, 11)
  | 6, 9 | 6, 11 => (9, 11)
  | _, _ => (0, 0)

private def critPair (a b : Fin 12) : Fin 12 × Fin 12 :=
  if a.val ≤ b.val then critPairLt a.val b.val else critPairLt b.val a.val

/-- Enumeration of the 32 ordered edges `(a, b)` with `a < b` in lexicographic order. -/
private def edgePairs (i : Fin 32) : Fin 12 × Fin 12 :=
  match i.val with
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 6)
  | 3 => (0, 10)
  | 4 => (0, 11)
  | 5 => (1, 5)
  | 6 => (1, 6)
  | 7 => (1, 8)
  | 8 => (1, 9)
  | 9 => (1, 10)
  | 10 => (2, 3)
  | 11 => (2, 6)
  | 12 => (2, 9)
  | 13 => (3, 4)
  | 14 => (3, 6)
  | 15 => (3, 7)
  | 16 => (3, 11)
  | 17 => (4, 5)
  | 18 => (4, 7)
  | 19 => (4, 11)
  | 20 => (5, 6)
  | 21 => (5, 7)
  | 22 => (5, 8)
  | 23 => (5, 10)
  | 24 => (5, 11)
  | 25 => (6, 7)
  | 26 => (6, 9)
  | 27 => (6, 11)
  | 28 => (7, 8)
  | 29 => (7, 9)
  | 30 => (8, 9)
  | _ => (10, 11)

private def edgeKey (p : Fin 12 × Fin 12) : ℕ :=
  12 * p.1.val + p.2.val

private lemma edgePairs_lt : ∀ i : Fin 32, (edgePairs i).1 < (edgePairs i).2 := by
  decide

private lemma edgePairs_adj : ∀ i : Fin 32, adj (edgePairs i).1 (edgePairs i).2 = true := by
  decide

private lemma edgePairs_key_lt_succ :
    ∀ i : Fin 31, edgeKey (edgePairs i.castSucc) < edgeKey (edgePairs i.succ) := by
  decide

private lemma edgePairs_strictMono : StrictMono (fun i : Fin 32 => edgeKey (edgePairs i)) :=
  Fin.strictMono_iff_lt_succ.mpr edgePairs_key_lt_succ

private lemma counterG_card_edges_ge [DecidableRel counterG.Adj] :
    32 ≤ counterG.edgeFinset.card := by
  let f : Fin 32 → Sym2 (Fin 12) := fun i => s((edgePairs i).1, (edgePairs i).2)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hpair : edgePairs i = edgePairs j := by
      rcases Sym2.eq_iff.mp hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · have hi := edgePairs_lt i
        have hj := edgePairs_lt j
        rw [h1, h2] at hi
        exact (lt_asymm hi hj).elim
    exact edgePairs_strictMono.injective (congrArg edgeKey hpair)
  have hf_sub : Finset.univ.image f ⊆ counterG.edgeFinset := by
    refine Finset.image_subset_iff.mpr fun i _ => ?_
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact edgePairs_adj i
  calc
    32 = (Finset.univ : Finset (Fin 32)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ counterG.edgeFinset.card := Finset.card_le_card hf_sub

private lemma two_le_edist_of_ne_of_not_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) : (2 : ℕ∞) ≤ G.edist u v := by
  exact Order.add_one_le_of_lt (lt_of_not_ge fun h =>
    (G.edist_le_one_iff_adj_or_eq.mp h).elim hnadj hne)

private lemma three_le_edist_of_no_short_path {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hn2 : ∀ w : V, ¬ (G.Adj u w ∧ G.Adj w v)) : (3 : ℕ∞) ≤ G.edist u v := by
  change (2 : ℕ∞) + 1 ≤ G.edist u v
  apply Order.add_one_le_of_lt
  apply SimpleGraph.two_lt_edist_iff.mpr
  refine ⟨hne, hnadj, Set.eq_empty_of_forall_notMem fun w hw => ?_⟩
  exact hn2 w ⟨hw.1, hw.2.symm⟩

private lemma diam_ne_two_of_three_le_ediam {V : Type*} {G : SimpleGraph V}
    (h : (3 : ℕ∞) ≤ G.ediam) : G.diam ≠ 2 := by
  intro hdiam
  have hediam : G.ediam = 2 := (ENat.toNat_eq_iff (by decide : 2 ≠ 0)).mp hdiam
  norm_num [hediam] at h

private lemma adj_diam_le_two :
    ∀ u v : Fin 12,
      u = v ∨ adj u v = true ∨ ∃ w : Fin 12, adj u w = true ∧ adj w v = true := by
  decide

private lemma counterG_diam_eq_two : counterG.diam = 2 := by
  have hediam : counterG.ediam = 2 := by
    apply le_antisymm
    · refine SimpleGraph.ediam_le_of_edist_le fun u v => ?_
      rcases adj_diam_le_two u v with rfl | huv | ⟨w, huw, hwv⟩
      · simp
      · have hle := SimpleGraph.edist_le (SimpleGraph.Walk.cons (G := counterG) huv .nil)
        exact le_trans hle (by change (1 : ℕ∞) ≤ 2; exact one_le_two)
      · exact SimpleGraph.edist_le
          (SimpleGraph.Walk.cons (G := counterG) huw (SimpleGraph.Walk.cons hwv .nil))
    · refine le_trans ?_ (SimpleGraph.edist_le_ediam (G := counterG) (u := 0) (v := 3))
      exact two_le_edist_of_ne_of_not_adj (by decide) (show ¬ adj 0 3 = true by decide)
  rw [SimpleGraph.diam, hediam]
  rfl

private lemma crit_check :
    ∀ a b : Fin 12, adj a b = true →
      (critPair a b).1 ≠ (critPair a b).2 ∧
      adj (critPair a b).1 (critPair a b).2 = false ∧
      ∀ w : Fin 12, ¬ (adjDel a b (critPair a b).1 w = true ∧
        adjDel a b w (critPair a b).2 = true) := by
  decide

private lemma adjDel_of_deleteEdges_adj {a b x y : Fin 12}
    (h : (counterG.deleteEdges {s(a, b)}).Adj x y) : adjDel a b x y = true := by
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
  simp only [adjDel, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨h.1, by tauto⟩

private lemma counterG_isDiameter2Critical :
    OMA.S_arxiv_1812_08420.IsDiameter2Critical counterG := by
  refine ⟨counterG_diam_eq_two, fun e he => ?_⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : adj a b = true := he
    obtain ⟨hne, hnadj, hn2⟩ := crit_check a b hab
    set G' := counterG.deleteEdges {s(a, b)}
    have h3 : (3 : ℕ∞) ≤ G'.ediam := by
      refine le_trans ?_
        (SimpleGraph.edist_le_ediam (G := G') (u := (critPair a b).1) (v := (critPair a b).2))
      refine three_le_edist_of_no_short_path hne ?_ ?_
      · intro h
        rw [SimpleGraph.deleteEdges_adj] at h
        have htrue : adj (critPair a b).1 (critPair a b).2 = true := h.1
        rw [hnadj] at htrue
        exact Bool.false_ne_true htrue
      · rintro w ⟨h1, h2⟩
        exact hn2 w ⟨adjDel_of_deleteEdges_adj h1, adjDel_of_deleteEdges_adj h2⟩
    exact diam_ne_two_of_three_le_ediam h3

private lemma counterG_not_isBipartite : ¬ counterG.IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (show adj 0 1 = true by decide)
  have h16 : c 1 ≠ c 6 := c.valid (show adj 1 6 = true by decide)
  have h06 : c 0 ≠ c 6 := c.valid (show adj 0 6 = true by decide)
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  have h6 := (c 6).isLt
  have h01' : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have h16' : (c 1).val ≠ (c 6).val := fun h => h16 (Fin.ext h)
  have h06' : (c 0).val ≠ (c 6).val := fun h => h06 (Fin.ext h)
  omega

private lemma counterG_iso_H5_isEmpty :
    IsEmpty (counterG ≃g OMA.S_arxiv_1812_08420.H5) := by
  refine ⟨fun e => ?_⟩
  have hcard := Fintype.card_congr e.toEquiv
  simp at hcard

theorem disproof_aux : ¬ (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    OMA.S_arxiv_1812_08420.IsDiameter2Critical G → ¬ G.IsBipartite →
    IsEmpty (G ≃g OMA.S_arxiv_1812_08420.H5) →
    G.edgeFinset.card ≤ (Fintype.card V - 1) ^ 2 / 4 + 1) := by
  intro hmain
  let _ : DecidableRel counterG.Adj := fun u v => inferInstanceAs (Decidable (adj u v = true))
  have hle := hmain (Fin 12) counterG
    counterG_isDiameter2Critical
    counterG_not_isBipartite
    counterG_iso_H5_isEmpty
  have hcard : 32 ≤ counterG.edgeFinset.card := counterG_card_edges_ge
  have hbound : (Fintype.card (Fin 12) - 1) ^ 2 / 4 + 1 = 31 := by decide
  omega

end OMA.Disproof_arxiv_1812_08420

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1812_08420.main) :=
  OMA.Disproof_arxiv_1812_08420.disproof_aux
