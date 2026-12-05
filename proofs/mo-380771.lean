import OMAStatements.S_mo_380771

namespace OMA.S_mo_380771

open SimpleGraph

private def edgeAt : Fin 6 → Sym2 (Fin 4) :=
  ![s(0, 1), s(0, 2), s(0, 3), s(1, 2), s(1, 3), s(2, 3)]

private def maskEdges (m : Fin 64) : Finset (Sym2 (Fin 4)) :=
  (Finset.univ.filter fun i : Fin 6 => m.val.testBit i).image edgeAt

private def graphOf (m : Fin 64) : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet (maskEdges m : Set (Sym2 (Fin 4)))

private instance (m : Fin 64) : DecidableRel (graphOf m).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromEdgeSet
    (maskEdges m : Set (Sym2 (Fin 4)))).Adj)

private theorem orderedEdges : ∀ i : Fin 6, ¬(edgeAt i).IsDiag := by decide

private theorem graph_edges (m : Fin 64) :
    (graphOf m).edgeSet = (maskEdges m : Set (Sym2 (Fin 4))) := by
  rw [graphOf, SimpleGraph.edgeSet_fromEdgeSet, sdiff_eq_left]
  refine Set.disjoint_left.mpr fun e he hd => ?_
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact orderedEdges i hd

private theorem edge_index (e : Sym2 (Fin 4)) (he : ¬ e.IsDiag) :
    ∃ i : Fin 6, edgeAt i = e := by
  revert he
  induction e using Sym2.inductionOn with
  | _ u v =>
    exact (by decide : ∀ a b : Fin 4, ¬s(a, b).IsDiag → ∃ i : Fin 6, edgeAt i = s(a, b)) u v

private def encodeMask (bits : Fin 6 → Bool) : Fin 64 :=
  Fin.ofNat 64 (∑ i : Fin 6, if bits i then 2 ^ (i : ℕ) else 0)

set_option maxHeartbeats 2000000 in
private theorem encodeMask_bit :
    ∀ (bits : Fin 6 → Bool) (i : Fin 6), (encodeMask bits).val.testBit i = bits i := by
  decide

private theorem graphOf_surjective (G : SimpleGraph (Fin 4)) : ∃ m : Fin 64, graphOf m = G := by
  classical
  let bits : Fin 6 → Bool := fun i => decide (edgeAt i ∈ G.edgeSet)
  refine ⟨encodeMask bits, ?_⟩
  rw [← SimpleGraph.edgeSet_inj, graph_edges]
  ext e
  change e ∈ maskEdges (encodeMask bits) ↔ e ∈ G.edgeSet
  simp only [maskEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    encodeMask_bit]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact of_decide_eq_true hi
  · intro he
    obtain ⟨i, rfl⟩ := edge_index e (G.not_isDiag_of_mem_edgeSet he)
    exact ⟨i, decide_eq_true he, rfl⟩

private def weightNat (e : Sym2 (Fin 4)) : ℕ :=
  if e = edgeAt 0 then 1 else
  if e = edgeAt 1 then 5 else
  if e = edgeAt 2 then 4 else
  if e = edgeAt 3 then 3 else
  if e = edgeAt 4 then 8 else 3

private noncomputable def weight (e : Sym2 (Fin 4)) : ℝ := weightNat e

private def maskCost (m : Fin 64) : ℕ := ∑ e ∈ maskEdges m, weightNat e

private theorem graph_cost (m : Fin 64) :
    totalWeight weight (graphOf m) = (maskCost m : ℝ) := by
  unfold totalWeight weight maskCost
  rw [Nat.cast_sum]
  congr 1
  apply Finset.coe_injective
  rw [Set.Finite.coe_toFinset, graph_edges]

private theorem graph_edgeCount (m : Fin 64) :
    Nat.card (graphOf m).edgeSet = (maskEdges m).card := by
  simp [graph_edges]

-- Each three-edge mask is labeled by a representative and a relabeling from it.
-- The representatives 7, 41, and 11 are the optimal star, optimal path, and a triangle.
private def representative (m : Fin 64) : Fin 64 × (Fin 4 → Fin 4) :=
  match m.val with
  | 7 => (7, ![0, 1, 2, 3])
  | 13 => (41, ![2, 1, 0, 3])
  | 14 => (41, ![1, 2, 0, 3])
  | 19 => (41, ![2, 0, 1, 3])
  | 21 => (11, ![0, 1, 3, 2])
  | 22 => (41, ![1, 3, 0, 2])
  | 25 => (7, ![1, 0, 2, 3])
  | 26 => (41, ![0, 2, 1, 3])
  | 28 => (41, ![0, 3, 1, 2])
  | 35 => (41, ![1, 0, 2, 3])
  | 37 => (41, ![1, 0, 3, 2])
  | 38 => (11, ![0, 2, 3, 1])
  | 41 => (41, ![0, 1, 2, 3])
  | 42 => (7, ![2, 0, 1, 3])
  | 44 => (41, ![0, 3, 2, 1])
  | 49 => (41, ![0, 1, 3, 2])
  | 50 => (41, ![0, 2, 3, 1])
  | 52 => (7, ![3, 0, 1, 2])
  | 56 => (11, ![1, 2, 3, 0])
  | _ => (11, ![0, 1, 2, 3])

set_option maxHeartbeats 3000000 in
private theorem representative_valid :
    ∀ m : Fin 64, (maskEdges m).card = 3 →
      let r := (representative m).1
      let f := (representative m).2
      (r = 7 ∨ r = 41 ∨ r = 11) ∧
      (∀ a b : Fin 4, f a = f b → a = b) ∧
      (∀ a b : Fin 4, (graphOf m).Adj (f a) (f b) ↔ (graphOf r).Adj a b) ∧
      (r = 11 ∨ m = r ∨ maskCost r < maskCost m) := by
  decide

private theorem star_tree : (graphOf 7).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨?_, ?_⟩
  · decide
  · rw [graph_edgeCount, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

private theorem path_tree : (graphOf 41).IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨?_, ?_⟩
  · decide
  · rw [graph_edgeCount, Nat.card_eq_fintype_card, Fintype.card_fin]
    decide

private theorem triangle_not_tree : ¬ (graphOf 11).IsTree := by
  intro h
  exact (by decide : ¬ (graphOf 11).Connected) h.connected

private theorem star_path_not_iso : ¬ Nonempty (graphOf 7 ≃g graphOf 41) := by
  rintro ⟨f⟩
  have starCenter : ∀ a : Fin 4, a ≠ 0 → (graphOf 7).Adj 0 a := by decide
  have pathMissing : ∀ a : Fin 4, ∃ b : Fin 4, b ≠ a ∧ ¬ (graphOf 41).Adj a b := by decide
  obtain ⟨b, hne, hb⟩ := pathMissing (f 0)
  obtain ⟨a, rfl⟩ := f.toEquiv.surjective b
  exact hb (f.map_adj_iff.mpr (starCenter a (fun ha => hne (congrArg f ha))))

private theorem classifyTree {T : SimpleGraph (Fin 4)} (ht : T.IsTree) :
    ∃ r : Fin 64, (r = 7 ∨ r = 41) ∧ Nonempty (graphOf r ≃g T) ∧
      (T = graphOf r ∨ totalWeight weight (graphOf r) < totalWeight weight T) := by
  obtain ⟨m, rfl⟩ := graphOf_surjective T
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [graph_edgeCount] at hcard
  have hfour : Nat.card (Fin 4) = 4 := by simp
  rw [hfour] at hcard
  obtain ⟨hr, hinj, hadj, hcost⟩ := representative_valid m (by omega)
  let r := (representative m).1
  have f : graphOf r ≃g graphOf m :=
    { toEquiv := Equiv.ofBijective _ (Function.Injective.bijective_of_finite hinj)
      map_rel_iff' := hadj _ _ }
  have hrTriangle : r ≠ 11 := by
    intro h
    have ht' := f.isTree_iff.mpr ht
    exact triangle_not_tree (h ▸ ht')
  have hrShape : r = 7 ∨ r = 41 := by
    rcases hr with hs | hp | hc
    · exact Or.inl hs
    · exact Or.inr hp
    · exact (hrTriangle hc).elim
  refine ⟨r, hrShape, ⟨f⟩, ?_⟩
  rcases hcost.resolve_left hrTriangle with hm | hc
  · exact Or.inl (congrArg graphOf hm)
  · right
    rw [graph_cost, graph_cost]
    exact_mod_cast hc

private theorem star_optimal : IsOptimal weight (graphOf 7) := by
  refine ⟨star_tree, ?_⟩
  intro T htree hiso
  obtain ⟨r, hr, ⟨f⟩, hcost⟩ := classifyTree htree
  rcases hr with rfl | rfl
  · rcases hcost with rfl | hlt
    · exact le_rfl
    · exact hlt.le
  · exact (star_path_not_iso (hiso.map fun g => g.trans f.symm)).elim

private theorem path_optimal : IsOptimal weight (graphOf 41) := by
  refine ⟨path_tree, ?_⟩
  intro T htree hiso
  obtain ⟨r, hr, ⟨f⟩, hcost⟩ := classifyTree htree
  rcases hr with rfl | rfl
  · exact (star_path_not_iso (hiso.map fun g => f.trans g.symm)).elim
  · rcases hcost with rfl | hlt
    · exact le_rfl
    · exact hlt.le

private theorem every_optimal (T : SimpleGraph (Fin 4)) (ht : IsOptimal weight T) :
    T = graphOf 7 ∨ T = graphOf 41 := by
  obtain ⟨r, hr, ⟨f⟩, heq | hlt⟩ := classifyTree ht.1
  · exact hr.imp (fun h => heq.trans (congrArg graphOf h)) (fun h => heq.trans (congrArg graphOf h))
  · have hrTree : (graphOf r).IsTree := f.isTree_iff.mpr ht.1
    exact ((not_lt_of_ge (ht.2 _ hrTree ⟨f.symm⟩)) hlt).elim

private def merged : SimpleGraph (Fin 4) := graphOf 7 ⊔ graphOf 41

private instance : DecidableRel merged.Adj :=
  inferInstanceAs (DecidableRel (graphOf 7 ⊔ graphOf 41).Adj)

private def cycle012 : merged.Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (by decide) .nil))

private def cycle023 : merged.Walk 0 0 :=
  .cons (v := 2) (by decide) (.cons (v := 3) (by decide) (.cons (by decide) .nil))

private theorem merged_not_one_cycle : ¬ HasOneCycle merged := by
  intro h
  obtain ⟨C, _, hunique⟩ := h
  have first : cycle012.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by decide⟩
    change ([1, 2, 0] : List (Fin 4)).Nodup
    decide
  have second : cycle023.IsCycle := by
    apply SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨SimpleGraph.Walk.IsPath.mk' ?_, by decide⟩
    change ([2, 3, 0] : List (Fin 4)).Nodup
    decide
  have same := (hunique {e | e ∈ cycle012.edges} ⟨0, cycle012, first, rfl⟩).trans
    (hunique {e | e ∈ cycle023.edges} ⟨0, cycle023, second, rfl⟩).symm
  have contains : s((0 : Fin 4), 1) ∈ cycle012.edges := by decide
  have absent : s((0 : Fin 4), 1) ∉ cycle023.edges := by decide
  exact absent (show s((0 : Fin 4), 1) ∈ {e | e ∈ cycle023.edges} from same ▸ contains)

private theorem no_adjacency : optimalGraph weight = ⊥ := by
  ext T U
  refine iff_false_intro ?_
  intro h
  change T ≠ U ∧ HasOneCycle (T.val ⊔ U.val) at h
  rcases every_optimal T.val T.property with hT | hT <;>
    rcases every_optimal U.val U.property with hU | hU
  · exact h.1 (Subtype.ext (hT.trans hU.symm))
  · exact merged_not_one_cycle (by simpa only [hT, hU, merged] using h.2)
  · exact merged_not_one_cycle (by simpa only [hT, hU, merged, sup_comm] using h.2)
  · exact h.1 (Subtype.ext (hT.trans hU.symm))

private theorem witness_not_preconnected : ¬ (optimalGraph weight).Preconnected := by
  intro h
  rw [no_adjacency] at h
  have heq := SimpleGraph.reachable_bot.mp (h ⟨graphOf 7, star_optimal⟩ ⟨graphOf 41, path_optimal⟩)
  have same : graphOf 7 = graphOf 41 := congrArg Subtype.val heq
  exact star_path_not_iso ⟨by rw [same]⟩

end OMA.S_mo_380771

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380771.main) := by
  intro h
  exact OMA.S_mo_380771.witness_not_preconnected (h (Fin 4) OMA.S_mo_380771.weight)
