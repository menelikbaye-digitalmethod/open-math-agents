import OMAStatements.S_mo_444965

namespace MO444965

open SimpleGraph

abbrev V := Fin 12

def leftEnds : Fin 3 → V × V := ![(0, 1), (1, 2), (2, 0)]

def rightEnds : Fin 7 → V × V :=
  ![(0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 0)]

def leftEdge (i : Fin 3) : Sym2 V := s((leftEnds i).1, (leftEnds i).2)

def rightEdge (j : Fin 7) : Sym2 V := s((rightEnds j).1, (rightEnds j).2)

def allEdges : Finset (Sym2 V) :=
  Finset.univ.image leftEdge ∪ Finset.univ.image rightEdge ∪ {s(0,9), s(0,10), s(0,11)}

def cutEdges (p : Fin 3 × Fin 7) : Finset (Sym2 V) :=
  (allEdges.erase (leftEdge p.1)).erase (rightEdge p.2)

def graph : SimpleGraph V := fromEdgeSet (allEdges : Set (Sym2 V))

def tree (p : Fin 3 × Fin 7) : SimpleGraph V :=
  fromEdgeSet (cutEdges p : Set (Sym2 V))

def selectedAdj (p : Fin 3 × Fin 7) (a b : V) : Bool :=
  decide (s(a,b) ∈ cutEdges p ∧ a ≠ b)

theorem tree_adj_iff (p : Fin 3 × Fin 7) (a b : V) :
    (tree p).Adj a b ↔ selectedAdj p a b = true := by
  simp [tree, fromEdgeSet_adj, selectedAdj]

private def rightVertex (k : ℕ) : V := if k = 0 ∨ k = 7 then 0 else Fin.ofNat 12 (k + 2)

private def parent (p : Fin 3 × Fin 7) (v : V) : V :=
  if v = 0 then 0
  else if v.val ≤ 2 then
    if v.val ≤ p.1.val then Fin.ofNat 12 (v.val - 1)
    else if v.val = 2 then 0 else Fin.ofNat 12 (v.val + 1)
  else if v.val ≤ 8 then
    let k := v.val - 2
    if k ≤ p.2.val then rightVertex (k - 1) else rightVertex (k + 1)
  else 0

private def depth (p : Fin 3 × Fin 7) (v : V) : ℕ :=
  if v = 0 then 0
  else if v.val ≤ 2 then
    if v.val ≤ p.1.val then v.val else 3 - v.val
  else if v.val ≤ 8 then
    let k := v.val - 2
    if k ≤ p.2.val then k else 7 - k
  else 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem parent_check :
    ∀ (p : Fin 3 × Fin 7) (v : V), v ≠ 0 →
      selectedAdj p v (parent p v) = true ∧ depth p (parent p v) < depth p v := by
  decide +kernel

private theorem tree_connected (p : Fin 3 × Fin 7) : (tree p).Connected := by
  have h (k : ℕ) : ∀ v : V, depth p v = k → (tree p).Reachable v 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hzero : v = 0
      · subst v
        exact Reachable.refl _
      · obtain ⟨ha, hl⟩ := parent_check p v hzero
        have e : (tree p).Adj v (parent p v) := (tree_adj_iff p v (parent p v)).mpr ha
        exact e.reachable.trans (ih (depth p (parent p v)) (hv ▸ hl) _ rfl)
  exact ⟨fun u v => (h (depth p u) u rfl).trans (h (depth p v) v rfl).symm⟩

private theorem cut_subset (p : Fin 3 × Fin 7) : cutEdges p ⊆ allEdges := by
  exact Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)

private theorem tree_le (p : Fin 3 × Fin 7) : tree p ≤ graph :=
  fromEdgeSet_mono (cut_subset p)

theorem graph_connected : graph.Connected := (tree_connected (0, 0)).mono (tree_le (0, 0))

private theorem no_loops : ∀ v : V, s(v,v) ∉ allEdges := by decide +kernel

private theorem card_cut : ∀ p : Fin 3 × Fin 7, (cutEdges p).card = 11 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem cut_inj :
    ∀ p q : Fin 3 × Fin 7, cutEdges p = cutEdges q → p = q := by
  decide +kernel

open Classical

private theorem no_diagonal : ∀ e ∈ allEdges, ¬ (e : Sym2 V).IsDiag := by
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    intro h hdiag
    obtain rfl := Sym2.mk_isDiag_iff.mp hdiag
    exact no_loops a h

private theorem edgeSet_of_edges (F : Finset (Sym2 V)) (hF : F ⊆ allEdges) :
    (fromEdgeSet (F : Set (Sym2 V))).edgeSet = (F : Set (Sym2 V)) := by
  ext e
  simp only [edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe, Sym2.mem_diagSet]
  exact ⟨And.left, fun he => ⟨he, no_diagonal e (hF he)⟩⟩

private theorem graph_edges : graph.edgeFinset = allEdges := by
  ext e
  rw [mem_edgeFinset]
  change e ∈ (fromEdgeSet (allEdges : Set (Sym2 V))).edgeSet ↔ e ∈ allEdges
  rw [edgeSet_of_edges allEdges (fun _ h => h)]
  rfl

private theorem tree_edges (p : Fin 3 × Fin 7) : (tree p).edgeFinset = cutEdges p := by
  ext e
  rw [mem_edgeFinset]
  change e ∈ (fromEdgeSet (cutEdges p : Set (Sym2 V))).edgeSet ↔ e ∈ cutEdges p
  rw [edgeSet_of_edges (cutEdges p) (cut_subset p)]
  rfl

private theorem tree_isTree (p : Fin 3 × Fin 7) : (tree p).IsTree := by
  classical
  refine isTree_iff_connected_and_card.mpr ⟨tree_connected p, ?_⟩
  rw [Nat.card_eq_fintype_card, card_edgeSet, tree_edges, card_cut]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin]

theorem tree_injective : Function.Injective tree := by
  classical
  intro p q h
  exact cut_inj p q (by simpa only [tree_edges] using congrArg (fun G : SimpleGraph V => G.edgeFinset) h)

private theorem missing_left {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ j : Fin 3, leftEdge j ∉ T.edgeFinset := by
  classical
  by_contra! h
  have ha : ∀ j : Fin 3, T.Adj (leftEnds j).1 (leftEnds j).2 :=
    fun j => by simpa only [leftEdge, mem_edgeSet] using mem_edgeFinset.mp (h j)
  let c : T.Walk (0 : V) 0 := .cons (ha 0) (.cons (ha 1) (.cons (ha 2) .nil))
  apply hT.isAcyclic c
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.isPath_def]
    change ([1, 2, 0] : List V).Nodup
    decide +kernel
  · change 3 ≤ 3
    decide

private theorem missing_right {T : SimpleGraph V} (hT : T.IsTree) :
    ∃ j : Fin 7, rightEdge j ∉ T.edgeFinset := by
  classical
  by_contra! h
  have ha : ∀ j : Fin 7, T.Adj (rightEnds j).1 (rightEnds j).2 :=
    fun j => by simpa only [rightEdge, mem_edgeSet] using mem_edgeFinset.mp (h j)
  let c : T.Walk (0 : V) 0 :=
    .cons (ha 0) (.cons (ha 1) (.cons (ha 2) (.cons (ha 3)
      (.cons (ha 4) (.cons (ha 5) (.cons (ha 6) .nil))))))
  apply hT.isAcyclic c
  apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [Walk.isPath_def]
    change ([3, 4, 5, 6, 7, 8, 0] : List V).Nodup
    decide +kernel
  · change 3 ≤ 7
    decide

theorem trees_eq : OMA.S_mo_444965.trees graph = Finset.univ.image tree := by
  classical
  ext T
  simp only [OMA.S_mo_444965.trees, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨i, hi⟩ := missing_left ht
    obtain ⟨j, hj⟩ := missing_right ht
    have hsub : T.edgeFinset ⊆ cutEdges (i,j) := by
      intro e he
      have heG : e ∈ allEdges := graph_edges ▸ edgeFinset_mono h he
      exact Finset.mem_erase.mpr
        ⟨fun h => hj (h ▸ he), Finset.mem_erase.mpr ⟨fun h => hi (h ▸ he), heG⟩⟩
    have hc : (cutEdges (i,j)).card ≤ T.edgeFinset.card := by
      rw [card_cut]
      have hh := ht.card_edgeFinset
      rw [Fintype.card_fin] at hh
      omega
    refine ⟨(i,j), ?_⟩
    apply edgeFinset_inj.mp
    rw [tree_edges]
    exact (Finset.eq_of_subset_of_card_le hsub hc).symm
  · rintro ⟨p, -, rfl⟩
    exact ⟨tree_le p, tree_isTree p⟩

end MO444965

namespace MO444965
open OMA.S_mo_444965 Finset
open scoped BigOperators

private def color (v : Fin 12) : ℤ := if 9 ≤ v.val then 1 else -1

private def rootNeighbor (p : Fin 3 × Fin 7) (v : Fin 12) : Bool :=
  decide (9 ≤ v.val ∨ (v = 1 ∧ p.1 ≠ 0) ∨ (v = 2 ∧ p.1 ≠ 2) ∨
    (v = 3 ∧ p.2 ≠ 0) ∨ (v = 8 ∧ p.2 ≠ 6))

private def rationalDegree (p : Fin 3 × Fin 7) : ℚ :=
  ((Finset.univ.filter (fun v : Fin 12 => rootNeighbor p v = true)).card : ℚ)

private def rationalSignSum (p : Fin 3 × Fin 7) : ℚ :=
  ∑ v ∈ (Finset.univ.filter (fun v : Fin 12 => rootNeighbor p v = true)), (color v : ℚ)

private theorem totalSignSum :
    ∑ p : Fin 3 × Fin 7, rationalSignSum p = -1 := by decide +kernel

private theorem totalSignAverage :
    ∑ p : Fin 3 × Fin 7, rationalSignSum p / rationalDegree p = 3 / 35 := by decide +kernel

private theorem contradictInequality
    (graph : SimpleGraph (Fin 12)) (tree : Fin 3 × Fin 7 → SimpleGraph (Fin 12))
    (hconn : graph.Connected) (hinj : Function.Injective tree)
    (htrees : trees graph = @Finset.image _ _ (Classical.decEq _) tree Finset.univ)
    (hadj : ∀ p v, (tree p).Adj 0 v ↔ rootNeighbor p v = true)
    (h : type_of% @OMA.S_mo_444965.main) : False := by
  classical
  have hfilter (p : Fin 3 × Fin 7) :
      (Finset.univ.filter (fun v : Fin 12 => (tree p).Adj 0 v)) =
        Finset.univ.filter (fun v => rootNeighbor p v = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadj]
  have hdegree (p : Fin 3 × Fin 7) : D (tree p) 0 = (rationalDegree p : ℝ) := by
    unfold D rationalDegree
    rw [hfilter, Rat.cast_natCast]
  have hsign (p : Fin 3 × Fin 7) : S color (tree p) 0 = (rationalSignSum p : ℝ) := by
    unfold S rationalSignSum
    rw [hfilter]
    push_cast
    rfl
  have hcard : (trees graph).card = 21 := by
    rw [htrees, Finset.card_image_of_injective _ hinj]
    decide
  have hfirst : E graph (fun T => S color T 0) = -1 / 21 := by
    unfold E
    rw [hcard, htrees, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hsign]
    norm_num [← Rat.cast_sum, totalSignSum]
  have hsecond : E graph (fun T => S color T 0 / D T 0) = (3 / 35) / 21 := by
    unfold E
    rw [hcard, htrees, Finset.sum_image (fun _ _ _ _ h => hinj h)]
    simp_rw [hsign, hdegree]
    have hq : (∑ p : Fin 3 × Fin 7,
        (rationalSignSum p : ℝ) / (rationalDegree p : ℝ)) = 3 / 35 := by
      calc
        _ = ((∑ p : Fin 3 × Fin 7, rationalSignSum p / rationalDegree p : ℚ) : ℝ) := by
          push_cast <;> rfl
        _ = 3 / 35 := by rw [totalSignAverage]; norm_num
    rw [hq]
    norm_num
  have hcolors : ∀ v, color v = 1 ∨ color v = -1 := by
    intro v
    simp only [color]
    split <;> simp
  have h0 := h (Fin 12) graph hconn 0 color hcolors
  rw [hfirst, hsecond] at h0
  norm_num at h0

end MO444965

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem selectedRootNeighbors : ∀ p v,
    MO444965.selectedAdj p 0 v = MO444965.rootNeighbor p v := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444965.main) := by
  intro h
  apply MO444965.contradictInequality MO444965.graph MO444965.tree
    MO444965.graph_connected MO444965.tree_injective MO444965.trees_eq _ h
  intro p v
  rw [MO444965.tree_adj_iff, selectedRootNeighbors]
