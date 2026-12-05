import FormalConjectures.Arxiv.«2607.06396».AlonTarsi

-- Reduction of the simple-graph specialization of the Alon–Tarsi conjecture.
-- Credit: @perturbedmuffin

/-!
Induct on the number of edges. The budget is additive across a partition into
two nonempty bridgeless subgraphs. Two classical estimates handle the dense
graphs and the graphs with no 3-edge cut.

* H1: the odd edge-connectivity estimate of Shu and Zhang, Discrete Math. 301
  (2005), Theorem 1.2, gives the stronger 6/5 bound when all odd cuts have at
  least five edges. When all cuts are even, Veblen's theorem gives the 1 bound.
* H2: Fan, J. Combin. Theory Ser. B 74 (1998), 353–367, gives the additive
  bound. Apply it separately to each nontrivial component.
* H3: the open case, restricted to sparse, edge-indecomposable graphs with a
  3-edge cut.
-/

open Finset SimpleGraph Arxiv.«2607.06396»
open scoped Classical

namespace OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2

noncomputable section

/-- The Shu–Zhang short-cover bound for large odd cuts, including the Eulerian case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsBridgeless →
    (∀ S : Finset V,
      let size := (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card
      Odd size → 5 ≤ size) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 6 * #G.edgeFinset

/-- Fan's bound with isolated vertices discarded and at least one edge present. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsBridgeless → G.edgeFinset.Nonempty →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧
      totalLength C + 1 ≤ #G.edgeFinset + (Finset.univ.filter fun v => G.degree v ≠ 0).card

/-- The remaining sparse graphs with a cut of size three and no proper bridgeless split. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], G.IsBridgeless →
    (¬ ∃ A B : SimpleGraph V,
      A ≤ G ∧ B ≤ G ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = G.edgeFinset) →
    (∃ S : Finset V, (G.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card = 3) →
    2 * #G.edgeFinset < 5 * ((Finset.univ.filter fun v => G.degree v ≠ 0).card - 1) →
    ∃ C : Multiset (Cycle G), IsCycleCover G C ∧ 5 * totalLength C ≤ 7 * #G.edgeFinset

variable {V : Type*} {G H K : SimpleGraph V}

variable [Fintype V] [DecidableEq V]
variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]

theorem combine_covers (hH : H ≤ G) (hK : K ≤ G)
    (hUnion : H.edgeFinset ∪ K.edgeFinset = G.edgeFinset)
    {C : Multiset (Cycle H)} {D : Multiset (Cycle K)}
    (hC : IsCycleCover H C) (hD : IsCycleCover K D) :
    ∃ E : Multiset (Cycle G), IsCycleCover G E ∧
      totalLength E = totalLength C + totalLength D := by
  let liftCycle {J : SimpleGraph V} (h : J ≤ G) (c : Cycle J) : Cycle G :=
    ⟨c.base, c.walk.mapLe h, c.isCycle.mapLe h⟩
  have liftEdges {J : SimpleGraph V} (h : J ≤ G) (c : Cycle J) :
      (liftCycle h c).edges = c.edges :=
    Walk.edges_mapLe_eq_edges h c.walk
  have liftLength {J : SimpleGraph V} (h : J ≤ G) (F : Multiset (Cycle J)) :
      totalLength (F.map (liftCycle h)) = totalLength F := by
    simp only [totalLength, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro c _
    exact Walk.length_mapLe h c.walk
  refine ⟨C.map (liftCycle hH) + D.map (liftCycle hK), ?_, by simp [liftLength]⟩
  intro e he
  rw [← hUnion, Finset.mem_union] at he
  rcases he with he | he
  · obtain ⟨c, hc, hce⟩ := hC e he
    exact ⟨liftCycle hH c, Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ hc)),
      by simpa [liftEdges] using hce⟩
  · obtain ⟨d, hd, hde⟩ := hD e he
    exact ⟨liftCycle hK d, Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ hd)),
      by simpa [liftEdges] using hde⟩

theorem combine_edge_disjoint_covers (hH : H ≤ G) (hK : K ≤ G)
    (hDisj : Disjoint H.edgeFinset K.edgeFinset)
    (hUnion : H.edgeFinset ∪ K.edgeFinset = G.edgeFinset)
    {C : Multiset (Cycle H)} {D : Multiset (Cycle K)}
    (hC : IsCycleCover H C) (hD : IsCycleCover K D)
    (hClen : (totalLength C : ℚ) ≤ 7 / 5 * H.edgeFinset.card)
    (hDlen : (totalLength D : ℚ) ≤ 7 / 5 * K.edgeFinset.card) :
    ∃ E : Multiset (Cycle G), IsCycleCover G E ∧
      (totalLength E : ℚ) ≤ 7 / 5 * G.edgeFinset.card := by
  obtain ⟨E, hE, hlen⟩ := combine_covers hH hK hUnion hC hD
  refine ⟨E, hE, ?_⟩
  rw [hlen, ← hUnion, Finset.card_union_of_disjoint hDisj]
  push_cast
  linarith only [hClen, hDlen]

private theorem cross_walk {U : Type*} [DecidableEq U] {J : SimpleGraph U}
    (S : Finset U) {u v : U} (p : J.Walk u v) :
    u ∈ S → v ∉ S → ∃ e ∈ p.edges, ∃ x ∈ S, ∃ y, y ∉ S ∧ e = s(x, y) := by
  induction p with
  | nil =>
    intro hu hv
    exact (hv hu).elim
  | @cons u w v huw p ih =>
    intro hu hv
    by_cases hw : w ∈ S
    · obtain ⟨e, he, hc⟩ := ih hw hv
      exact ⟨e, by simp [Walk.edges_cons, he], hc⟩
    · exact ⟨s(u, w), by simp [Walk.edges_cons], u, hu, w, hw, rfl⟩

/-- A cut of size one would exhibit a bridge. -/
private theorem cut_card_ne_one {U : Type*} [Fintype U] [DecidableEq U] {J : SimpleGraph U}
    [DecidableRel J.Adj] (hb : J.IsBridgeless) (S : Finset U) :
    (J.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)).card ≠ 1 := by
  intro hcard
  obtain ⟨e, hcut⟩ := Finset.card_eq_one.mp hcard
  have he : e ∈ (J.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)) := by
    rw [hcut]
    exact Finset.mem_singleton_self e
  obtain ⟨heJ, u, hu, v, hv, rfl⟩ := Finset.mem_filter.mp he
  apply hb _ (mem_edgeFinset.mp heJ)
  apply isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  obtain ⟨f, hf, hfcross⟩ := cross_walk S p hu hv
  have hfcut : f ∈ (J.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)) :=
    Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr (p.edges_subset_edgeSet hf), hfcross⟩
  rw [hcut, Finset.mem_singleton] at hfcut
  rwa [hfcut] at hf

theorem main : H1 → H2 → H3 → type_of% @Arxiv.«2607.06396».alon_tarsi_short_cycle_cover := by
  intro h1 h2 h3 V _ _ G _ hbr
  suffices allGraphs : ∀ n : ℕ, ∀ (J : SimpleGraph V) [DecidableRel J.Adj],
      #J.edgeFinset = n → J.IsBridgeless →
        ∃ C : Multiset (Cycle J), IsCycleCover J C ∧
          (totalLength C : ℚ) ≤ 7 / 5 * #J.edgeFinset by
    exact allGraphs _ G rfl hbr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro J _ hn hj
    let cut (S : Finset V) := J.edgeFinset.filter fun e => ∃ u ∈ S, ∃ v, v ∉ S ∧ e = s(u, v)
    let vertices := (Finset.univ.filter fun v => J.degree v ≠ 0).card
    let split := ∃ A B : SimpleGraph V,
      A ≤ J ∧ B ≤ J ∧ A.IsBridgeless ∧ B.IsBridgeless ∧
      A.edgeFinset.Nonempty ∧ B.edgeFinset.Nonempty ∧
      Disjoint A.edgeFinset B.edgeFinset ∧ A.edgeFinset ∪ B.edgeFinset = J.edgeFinset
    by_cases he : J.edgeFinset.Nonempty
    · by_cases hp : split
      · obtain ⟨A, B, hA, hB, ha, hb, hneA, hneB, hdisj, hUnion⟩ := hp
        have hsum : #A.edgeFinset + #B.edgeFinset = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hUnion, hn]
        have hposA := Finset.card_pos.mpr hneA
        have hposB := Finset.card_pos.mpr hneB
        obtain ⟨CA, hCA, hlenA⟩ := ih #A.edgeFinset (by omega) A rfl ha
        obtain ⟨CB, hCB, hlenB⟩ := ih #B.edgeFinset (by omega) B rfl hb
        exact combine_edge_disjoint_covers hA hB hdisj hUnion hCA hCB hlenA hlenB
      · by_cases hcuts : ∀ S : Finset V, Odd #(cut S) → 5 ≤ #(cut S)
        · obtain ⟨C, hC, hlen⟩ := h1 V J hj hcuts
          exact ⟨C, hC, (totalLength_le_seven_fifths_iff J C).mpr (by omega)⟩
        · push Not at hcuts
          obtain ⟨S, ho, hsmall⟩ := hcuts
          have hS : #(cut S) = 3 := by
            obtain ⟨a, ha⟩ := ho
            have hone : #(cut S) ≠ 1 := cut_card_ne_one hj S
            omega
          by_cases hd : 5 * (vertices - 1) ≤ 2 * #J.edgeFinset
          · obtain ⟨C, hC, hlen⟩ := h2 V J hj he
            change totalLength C + 1 ≤ #J.edgeFinset + vertices at hlen
            exact ⟨C, hC, (totalLength_le_seven_fifths_iff J C).mpr (by omega)⟩
          · obtain ⟨C, hC, hlen⟩ := h3 V J hj hp ⟨S, hS⟩ (Nat.lt_of_not_ge hd)
            exact ⟨C, hC, (totalLength_le_seven_fifths_iff J C).mpr hlen⟩
    · exact exists_cover_of_edgeFinset_eq_empty J (Finset.not_nonempty_iff_eq_empty.mp he)

end

end OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R2
