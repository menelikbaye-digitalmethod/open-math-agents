import OMAStatements.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

-- Reduction opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1 of Cycle double covers containing predefined 2-regular subgraphs
-- Credit: @lzvxck

/-!
Cycle double covers containing predefined 2-regular subgraphs, step R1: unconditional cubic
handshaking parity, complete resolution of all graphs on at most `5` vertices (`K_4`), and the
classical Szekeres-Seymour (`S.edgeSet = ∅`) versus nonempty predefined `2`-regular subgraph split.

What this file proves unconditionally:
1. Cubic Even-Order Handshaking (`cubic_even_card`):
   Every finite `3`-regular simple graph has even vertex count (`3 * |V| = 2 * |E|`).
2. Complete `|V| ≤ 5` (`K_4`) Theorem (`cubic_card_four_adj_iff_ne` and `cdc_of_card_le_five`):
   For `IsKConnected G 2` and `G.IsRegularOfDegree 3`, `|V| ≤ 5` forces `|V| = 4` and `G = ⊤`
   (`K_4`). The `4` triangle subgraphs `(⊤ : G.Subgraph).deleteVerts {w}` are `2`-regular cycles,
   cover every edge of `G` twice, and contain every cycle `C ≤ S` (any `4`-vertex cycle in `S`
   would force `S` to cover `2` edges per vertex, leaving `G - E(S)` `1`-regular on `4` vertices
   and confining walks from `u₀` to `{u₀, v₀}`, contradicting `(G.deleteEdges S.edgeSet).Connected`).
3. Empty-Subgraph Cycle Vacuity (`no_cycle_of_le_edgeSet_empty`):
   Whenever `S.edgeSet = ∅`, no cycle subgraph `C ≤ S` exists, reducing the `S.edgeSet = ∅` branch
   cleanly to the classical Szekeres-Seymour Cycle Double Cover Conjecture without `S`.

Remaining two-way split (`6 ≤ Fintype.card V`, `Even (Fintype.card V)`):
* `H1`: Classical Szekeres-Seymour Cycle Double Cover Conjecture on `2`-connected cubic graphs of
  even order `≥ 6` (corresponding to `S.edgeSet = ∅`).
* `H2`: Predefined nonempty `2`-regular subgraph extension (`S.edgeSet.Nonempty`).
-/

open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1

/-- Handshaking parity: every finite `3`-regular simple graph has an even number of vertices. -/
private lemma cubic_even_card (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    have h3 : ∀ v : V, G.degree v = 3 := fun v => hreg v
    simp [h3, mul_comm]
  exact ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Every `3`-regular simple graph on `4` vertices is complete (`G.Adj u v ↔ u ≠ v`). -/
private lemma cubic_card_four_adj_iff_ne {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcard4 : Fintype.card V = 4) (hreg : G.IsRegularOfDegree 3)
    (u v : V) : G.Adj u v ↔ u ≠ v := by
  constructor
  · exact G.ne_of_adj
  · intro huv
    have huniv : (Set.univ : Set V).ncard = 4 := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard4]
    have hsub : G.neighborSet u ⊆ Set.univ \ {u} := by
      intro x hx
      exact ⟨ trivial, (G.ne_of_adj hx).symm ⟩
    have hdiff_card : (Set.univ \ ({u} : Set V)).ncard = 3 := by
      rw [Set.ncard_sdiff (Set.subset_univ _), huniv, Set.ncard_singleton]
    have hn_card : (G.neighborSet u).ncard = 3 := by
      rw [← G.coe_neighborFinset u, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg u]
    have heq : G.neighborSet u = Set.univ \ {u} :=
      Set.eq_of_subset_of_ncard_le hsub (by omega)
    have hv_mem : v ∈ Set.univ \ ({u} : Set V) := ⟨trivial, huv.symm⟩
    rw [← heq] at hv_mem
    exact hv_mem

/-- Complete resolution for all `2`-connected cubic graphs on at most `5` vertices (`K_4`). -/
private lemma cdc_of_card_le_five (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : IsKConnected G 2) (hreg : G.IsRegularOfDegree 3) (hle5 : Fintype.card V ≤ 5)
    (S : G.Subgraph) (hS : IsTwoRegular S) (hdel : (G.deleteEdges S.edgeSet).Connected) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  rcases cubic_even_card V G hreg with ⟨m, hm⟩
  have hgt2 : 2 < Fintype.card V := hconn.1
  have hcard4 : Fintype.card V = 4 := by omega
  have huniv : (Set.univ : Set V).ncard = 4 := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hcard4]
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v :=
    cubic_card_four_adj_iff_ne G hcard4 hreg
  let T : V → G.Subgraph := fun w => (⊤ : G.Subgraph).deleteVerts {w}
  have hT_verts : ∀ w x : V, x ∈ (T w).verts ↔ x ≠ w := by
    intro w x
    simp [T]
  have hT_adj : ∀ w u v : V, (T w).Adj u v ↔ u ≠ w ∧ v ≠ w ∧ u ≠ v := by
    intro w u v
    simp [T, hadj_iff]
  have hT_inj : Function.Injective T := by
    intro w₁ w₂ heq
    apply Classical.byContradiction
    intro hne
    have hmem : w₂ ∈ (T w₁).verts := (hT_verts w₁ w₂).mpr (Ne.symm hne)
    rw [heq] at hmem
    exact (hT_verts w₂ w₂).mp hmem rfl
  let 𝒞 : Set G.Subgraph := Set.range T
  refine ⟨𝒞, ?_, ?_, ?_⟩
  · rintro C ⟨w, rfl⟩
    refine ⟨SimpleGraph.Subgraph.connected_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine ⟨fun u v => ?_⟩
      by_cases huv : u.1 = v.1
      · have heq : u = v := Subtype.ext huv
        subst heq
        exact SimpleGraph.Reachable.refl u
      · have huw : u.1 ≠ w := (hT_verts w u.1).mp u.2
        have hvw : v.1 ≠ w := (hT_verts w v.1).mp v.2
        have hadj : (T w).coe.Adj u v := (hT_adj w u.1 v.1).mpr ⟨huw, hvw, huv⟩
        exact SimpleGraph.Adj.reachable hadj
    · have hdiff_card : (Set.univ \ ({w} : Set V)).ncard = 3 := by
        rw [Set.ncard_sdiff (Set.subset_univ _), huniv, Set.ncard_singleton]
      have hne_empty : (T w).verts ≠ ∅ := by
        intro hemp
        have h0 : ((T w).verts).ncard = 0 := by simp [hemp]
        have heq_set : (T w).verts = Set.univ \ ({w} : Set V) := by
          ext x
          simp [hT_verts]
        rw [heq_set, hdiff_card] at h0
        omega
      exact Set.nonempty_iff_ne_empty.mpr hne_empty
    · intro u hu
      have huw : u ≠ w := (hT_verts w u).mp hu
      have hneigh : (T w).neighborSet u = (Set.univ \ {w}) \ {u} := by
        ext v
        simp only [SimpleGraph.Subgraph.mem_neighborSet, hT_adj, Set.mem_sdiff, Set.mem_univ,
          Set.mem_singleton_iff, true_and]
        tauto
      rw [hneigh]
      have hsub1 : ({u} : Set V) ⊆ Set.univ \ {w} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨trivial, huw⟩
      rw [Set.ncard_sdiff hsub1, Set.ncard_sdiff (Set.subset_univ _), huniv,
        Set.ncard_singleton, Set.ncard_singleton]
  · rintro ⟨u, v⟩ he
    have hadj_uv : G.Adj u v := he
    have huv : u ≠ v := G.ne_of_adj hadj_uv
    have himg : {C ∈ 𝒞 | s(u, v) ∈ C.edgeSet} = T '' ((Set.univ \ {u}) \ {v}) := by
      ext C
      constructor
      · rintro ⟨⟨w, rfl⟩, heC⟩
        rw [SimpleGraph.Subgraph.mem_edgeSet, hT_adj] at heC
        refine ⟨w, ⟨⟨trivial, ?_⟩, ?_⟩, rfl⟩
        · rw [Set.mem_singleton_iff]
          exact heC.1.symm
        · rw [Set.mem_singleton_iff]
          exact heC.2.1.symm
      · rintro ⟨w, ⟨⟨_, hwu⟩, hwv⟩, rfl⟩
        rw [Set.mem_singleton_iff] at hwu hwv
        refine ⟨⟨w, rfl⟩, ?_⟩
        rw [SimpleGraph.Subgraph.mem_edgeSet, hT_adj]
        exact ⟨Ne.symm hwu, Ne.symm hwv, huv⟩
    rw [himg, Set.ncard_image_of_injective _ hT_inj]
    have hsub1 : ({v} : Set V) ⊆ Set.univ \ {u} := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨trivial, huv.symm⟩
    rw [Set.ncard_sdiff hsub1, Set.ncard_sdiff (Set.subset_univ _), huniv,
      Set.ncard_singleton, Set.ncard_singleton]
  · intro C hCS hC
    rcases hC.1.nonempty with ⟨u₀, hu₀⟩
    have hC_sub_verts : C.neighborSet u₀ ⊆ C.verts \ {u₀} := by
      intro x hx
      rw [SimpleGraph.Subgraph.mem_neighborSet] at hx
      exact ⟨C.edge_vert hx.symm, (G.ne_of_adj (C.adj_sub hx)).symm⟩
    have hC_ge3 : 3 ≤ C.verts.ncard := by
      have hle_diff : (C.neighborSet u₀).ncard ≤ (C.verts \ {u₀}).ncard :=
        Set.ncard_le_ncard hC_sub_verts
      rw [hC.2 u₀ hu₀, Set.ncard_sdiff (Set.singleton_subset_iff.mpr hu₀),
        Set.ncard_singleton] at hle_diff
      omega
    have hC_le4 : C.verts.ncard ≤ 4 := by
      rw [← huniv]
      exact Set.ncard_le_ncard (Set.subset_univ _)
    by_cases hC3 : C.verts.ncard = 3
    · have hcomp1 : (Set.univ \ C.verts).ncard = 1 := by
        rw [Set.ncard_sdiff (Set.subset_univ _), huniv, hC3]
      rcases Set.ncard_eq_one.mp hcomp1 with ⟨w, hw⟩
      have hw_not : w ∉ C.verts := by
        have hw_mem : w ∈ Set.univ \ C.verts := by
          rw [hw]
          exact Set.mem_singleton w
        exact hw_mem.2
      have hC_verts_eq : (T w).verts = C.verts := by
        ext x
        rw [hT_verts]
        constructor
        · intro hxw
          apply Classical.byContradiction
          intro hxnot
          have hmem : x ∈ Set.univ \ C.verts := ⟨trivial, hxnot⟩
          rw [hw, Set.mem_singleton_iff] at hmem
          exact hxw hmem
        · intro hx hxw
          subst x
          exact hw_not hx
      refine ⟨w, SimpleGraph.Subgraph.ext hC_verts_eq ?_⟩
      ext x y
      by_cases hx : x ∈ C.verts
      · have hxw : x ≠ w := by
          rw [← hC_verts_eq, hT_verts] at hx
          exact hx
        have hsub_x : C.neighborSet x ⊆ (Set.univ \ {w}) \ {x} := by
          intro z hz
          rw [SimpleGraph.Subgraph.mem_neighborSet] at hz
          have hzC : z ∈ C.verts := C.edge_vert hz.symm
          rw [← hC_verts_eq, hT_verts] at hzC
          exact ⟨⟨trivial, hzC⟩, (G.ne_of_adj (C.adj_sub hz)).symm⟩
        have hsub1 : ({x} : Set V) ⊆ Set.univ \ {w} := by
          intro z hz
          rw [Set.mem_singleton_iff] at hz
          subst hz
          exact ⟨trivial, hxw⟩
        have hrhs2 : ((Set.univ \ {w}) \ {x}).ncard = 2 := by
          rw [Set.ncard_sdiff hsub1, Set.ncard_sdiff (Set.subset_univ _), huniv,
            Set.ncard_singleton, Set.ncard_singleton]
        have hCx2 : (C.neighborSet x).ncard = 2 := hC.2 x hx
        have hneigh_eq : C.neighborSet x = (Set.univ \ {w}) \ {x} :=
          Set.eq_of_subset_of_ncard_le hsub_x (by omega)
        have hy_iff : C.Adj x y ↔ y ∈ C.neighborSet x :=
          (SimpleGraph.Subgraph.mem_neighborSet C x y).symm
        rw [hT_adj, hy_iff, hneigh_eq]
        simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
        tauto
      · have hxT : x ∉ (T w).verts := by rwa [hC_verts_eq]
        exact iff_of_false (fun h => hxT ((T w).edge_vert h)) (fun h => hx (C.edge_vert h))
    · exfalso
      have hC4 : C.verts.ncard = 4 := by omega
      have hC_univ : C.verts = Set.univ :=
        Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega)
      have hS_univ : ∀ u : V, u ∈ S.verts := by
        intro u
        have huC : u ∈ C.verts := by simp [hC_univ]
        exact hCS.1 huC
      let H : SimpleGraph V := G.deleteEdges S.edgeSet
      have hH_ncard1 : ∀ u : V, (H.neighborSet u).ncard = 1 := by
        intro u
        have hS_sub : S.neighborSet u ⊆ Set.univ \ {u} := by
          intro v hv
          rw [SimpleGraph.Subgraph.mem_neighborSet] at hv
          exact ⟨trivial, (G.ne_of_adj (S.adj_sub hv)).symm⟩
        have hH_eq : H.neighborSet u = (Set.univ \ {u}) \ S.neighborSet u := by
          ext v
          simp only [H, SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj,
            SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.Subgraph.mem_neighborSet,
            hadj_iff, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
          tauto
        rw [hH_eq, Set.ncard_sdiff hS_sub, Set.ncard_sdiff (Set.subset_univ _), huniv,
          Set.ncard_singleton, hS u (hS_univ u)]
      rcases Set.ncard_eq_one.mp (hH_ncard1 u₀) with ⟨v₀, hv₀⟩
      have hadj_uv0 : H.Adj u₀ v₀ := by
        have hmem : v₀ ∈ H.neighborSet u₀ := by simp [hv₀]
        exact hmem
      have hadj_vu0 : H.Adj v₀ u₀ := hadj_uv0.symm
      rcases Set.ncard_eq_one.mp (hH_ncard1 v₀) with ⟨z₀, hz₀⟩
      have hu_z0 : u₀ = z₀ := by
        have hmem : u₀ ∈ H.neighborSet v₀ := hadj_vu0
        rw [hz₀, Set.mem_singleton_iff] at hmem
        exact hmem
      subst z₀
      have hclosed : ∀ x y : V, x ∈ ({u₀, v₀} : Set V) → H.Adj x y →
          y ∈ ({u₀, v₀} : Set V) := by
        intro x y hx hxy
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl
        · have hy : y ∈ H.neighborSet x := hxy
          rw [hv₀, Set.mem_singleton_iff] at hy
          exact Or.inr hy
        · have hy : y ∈ H.neighborSet x := hxy
          rw [hz₀, Set.mem_singleton_iff] at hy
          exact Or.inl hy
      have hwalk : ∀ {x y : V}, H.Walk x y → x ∈ ({u₀, v₀} : Set V) →
          y ∈ ({u₀, v₀} : Set V) := by
        intro x y p
        induction p with
        | nil => exact id
        | cons hadj _ ih => exact fun hx => ih (hclosed _ _ hx hadj)
      have hpair_le2 : ({u₀, v₀} : Set V).ncard ≤ 2 :=
        (Set.ncard_insert_le u₀ {v₀}).trans (by simp [Set.ncard_singleton])
      have hrem_ne : (Set.univ \ ({u₀, v₀} : Set V)).Nonempty := by
        apply Set.nonempty_iff_ne_empty.mpr
        intro hemp
        have hsub_u : (Set.univ : Set V) ⊆ ({u₀, v₀} : Set V) := by
          intro x _
          apply Classical.byContradiction
          intro hxnot
          have hmem : x ∈ Set.univ \ ({u₀, v₀} : Set V) := ⟨trivial, hxnot⟩
          rw [hemp] at hmem
          exact hmem
        have h4_le2 : (Set.univ : Set V).ncard ≤ ({u₀, v₀} : Set V).ncard :=
          Set.ncard_le_ncard hsub_u (Set.toFinite _)
        omega
      rcases hrem_ne with ⟨w₀, _, hw₀⟩
      rcases hdel.preconnected u₀ w₀ with ⟨p⟩
      exact hw₀ (hwalk p (by simp))

/-- No cycle subgraph `C ≤ S` can exist when `S.edgeSet = ∅`. -/
private lemma no_cycle_of_le_edgeSet_empty {V : Type} {G : SimpleGraph V} {S C : G.Subgraph}
    (hSe : S.edgeSet = ∅) (hCS : C ≤ S) (hC : IsCycleSubgraph C) : False := by
  rcases hC.1.nonempty with ⟨u, hu⟩
  have hne : (C.neighborSet u).Nonempty := by
    apply Set.nonempty_iff_ne_empty.mpr
    intro hemp
    have h0 : (C.neighborSet u).ncard = 0 := by simp [hemp]
    rw [hC.2 u hu] at h0
    omega
  rcases hne with ⟨v, hv⟩
  rw [SimpleGraph.Subgraph.mem_neighborSet] at hv
  have hs_mem : s(u, v) ∈ S.edgeSet := by
    rw [SimpleGraph.Subgraph.mem_edgeSet]
    exact hCS.2 hv
  rw [hSe] at hs_mem
  exact hs_mem

/-- Classical Szekeres-Seymour Cycle Double Cover Conjecture on `2`-connected cubic graphs of even
order `≥ 6` (resolving the `S.edgeSet = ∅` branch). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    ∃ 𝒞 : Set G.Subgraph,
      (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2)

/-- Cycle double cover extension containing a predefined nonempty `2`-regular subgraph
(`S.edgeSet.Nonempty`) on `2`-connected cubic graphs of even order `≥ 6`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V →
    Even (Fintype.card V) →
    IsKConnected G 2 →
    G.IsRegularOfDegree 3 →
    ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
      (G.deleteEdges S.edgeSet).Connected →
      ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
        (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
        ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞

theorem main : H1 → H2 →
    type_of% @OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs.main := by
  intro h1 h2 V _ G _ hconn hreg S hS hdel
  by_cases hle5 : Fintype.card V ≤ 5
  · exact cdc_of_card_le_five V G hconn hreg hle5 S hS hdel
  · have h6 : 6 ≤ Fintype.card V := by omega
    have heven : Even (Fintype.card V) := cubic_even_card V G hreg
    by_cases hSe : S.edgeSet = ∅
    · obtain ⟨𝒞, hcyc, hcov⟩ := h1 V G h6 heven hconn hreg
      exact ⟨𝒞, hcyc, hcov, fun C hCS hC => False.elim (no_cycle_of_le_edgeSet_empty hSe hCS hC)⟩
    · exact h2 V G h6 heven hconn hreg S (Set.nonempty_iff_ne_empty.mpr hSe) hS hdel

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1
