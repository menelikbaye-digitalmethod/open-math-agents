import OMAStatements.S_arxiv_2212_03100
import Mathlib

-- Disproof of arxiv-2212.03100, Conjecture 1.3 (Anastos, Fabian, Muyesser, Szabo).
-- Credit: @SulkBash
--
-- Counterexample: G is two disjoint copies of the cubic graph H on 8 vertices formed by two
-- diamonds 0123 and 4567 joined by the edges 34 and 70, with the 1-factorization
--   M1 = {01, 23, 45, 67},  M2 = {12, 34, 56, 70},  M3 = {02, 13, 46, 57}.
-- So 2n = 16, n = 8, and no component is a K4. Take (a1, a2, a3) = (1, 3, 3), sum n - 1 = 7.
-- A matching with 7 edges has at most 4 edges in each copy, so it is perfect on one copy. The
-- perfect matchings of H have colour counts (4,0,0), (0,4,0), (0,0,4) or (2,0,2), and none of
-- them fits under (1,3,3). So no matching has colour counts (1,3,3).
--
-- Proof: `core` checks by decide that in one copy of H a matching with at most 1, 3, 3 edges of
-- the three colours has at most 3 edges. `cnt_eq` identifies |M ∩ Mi| with the per-copy colour
-- counts, `S_match` shows each copy's part is vertex-disjoint (M is a matching), so the total is
-- at most 6 < 7.

/-! ## Disproof -/

namespace OMA.Disproof_arxiv_2212_03100

/-- The vertex set: two copies of `Fin 8`. -/
abbrev V : Type := Fin 2 × Fin 8

/-- Edges of one copy `H`: two diamonds `0123` and `4567` joined by the edges `34` and `70`.
Edges `0-3` have colour 0 (`01 23 45 67`), `4-7` colour 1 (`12 34 56 70`), `8-11` colour 2
(`02 13 46 57`). -/
def evH : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 1), (2, 3), (4, 5), (6, 7), (1, 2), (3, 4), (5, 6), (7, 0), (0, 2), (1, 3), (4, 6), (5, 7)]

def colH : Fin 12 → Fin 3 := ![0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2]

/-- The partner of a vertex of `H` in each colour class. -/
def pmH : Fin 3 → Fin 8 → Fin 8 :=
  ![![1, 0, 3, 2, 5, 4, 7, 6], ![7, 2, 1, 4, 3, 6, 5, 0], ![2, 3, 0, 1, 6, 7, 4, 5]]

def ev (p : Fin 2 × Fin 12) : V × V := ((p.1, (evH p.2).1), (p.1, (evH p.2).2))

def G : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ p, ev p = (x, y)

def colG (i : Fin 3) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => ∃ p : Fin 2 × Fin 12, colH p.2 = i ∧ ev p = (x, y)

theorem colG_le (i : Fin 3) : colG i ≤ G := by
  intro x y h
  simp only [colG, G, SimpleGraph.fromRel_adj] at h ⊢
  obtain ⟨hne, ⟨p, -, hp⟩ | ⟨p, -, hp⟩⟩ := h
  · exact ⟨hne, Or.inl ⟨p, hp⟩⟩
  · exact ⟨hne, Or.inr ⟨p, hp⟩⟩

def Mi (i : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj := (colG i).Adj
  adj_sub := fun h => colG_le i h
  edge_vert := fun _ => Set.mem_univ _
  symm := (colG i).symm

theorem Mi_adj (i : Fin 3) (x y : V) : (Mi i).Adj x y ↔ (colG i).Adj x y := Iff.rfl

theorem colG_adj : ∀ i x y, (colG i).Adj x y ↔ y = (x.1, pmH i x.2) := by
  intro i x y
  simp only [colG, SimpleGraph.fromRel_adj]
  revert i x y
  decide +kernel

theorem perfect (i : Fin 3) : (Mi i).IsPerfectMatching := by
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff]
  intro v
  refine ⟨(v.1, pmH i v.2), (Mi_adj i v _).2 ((colG_adj i v _).2 rfl), fun w h => ?_⟩
  exact (colG_adj i v w).1 ((Mi_adj i v w).1 h)

theorem pm_ne : ∀ i j : Fin 3, i ≠ j → ∀ v : Fin 8, pmH i v ≠ pmH j v := by decide

theorem disj (i j : Fin 3) (hij : i ≠ j) : Disjoint (Mi i).edgeSet (Mi j).edgeSet := by
  rw [Set.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | h x y =>
    rw [SimpleGraph.Subgraph.mem_edgeSet, Mi_adj] at he he'
    have h1 := (colG_adj i x y).1 he
    have h2 := (colG_adj j x y).1 he'
    rw [h1] at h2
    exact pm_ne i j hij x.2 (Prod.mk.inj h2).2

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem union : G.edgeSet = (Mi 0).edgeSet ∪ (Mi 1).edgeSet ∪ (Mi 2).edgeSet := by
  ext e
  induction e using Sym2.ind with
  | h x y =>
    simp only [Set.mem_union, SimpleGraph.Subgraph.mem_edgeSet, SimpleGraph.mem_edgeSet, Mi_adj]
    simp only [G, colG, SimpleGraph.fromRel_adj]
    revert x y
    decide +kernel

theorem gadj (x y : V) (h : ∃ p, ev p = (x, y)) (hne : x ≠ y) : G.Adj x y := by
  simp only [G, SimpleGraph.fromRel_adj]
  exact ⟨hne, Or.inl h⟩

theorem not_K4 :
    ¬ Nonempty (G.induce (G.connectedComponentMk (0, 0)).supp ≃g (⊤ : SimpleGraph (Fin 4))) := by
  rintro ⟨e⟩
  have hcard : Nat.card (G.connectedComponentMk (0, 0)).supp = 4 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]
  have r01 : G.Reachable (0, 0) (0, 1) := (gadj _ _ ⟨(0, 0), rfl⟩ (by decide)).reachable
  have r12 : G.Reachable (0, 1) (0, 2) := (gadj _ _ ⟨(0, 4), rfl⟩ (by decide)).reachable
  have r23 : G.Reachable (0, 2) (0, 3) := (gadj _ _ ⟨(0, 1), rfl⟩ (by decide)).reachable
  have r34 : G.Reachable (0, 3) (0, 4) := (gadj _ _ ⟨(0, 5), rfl⟩ (by decide)).reachable
  have hsub : (({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} : Finset V) : Set V) ⊆
      (G.connectedComponentMk (0, 0)).supp := by
    intro v hv
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact r01.symm
    · exact (r01.trans r12).symm
    · exact (r01.trans (r12.trans r23)).symm
    · exact (r01.trans (r12.trans (r23.trans r34))).symm
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, hcard] at hle
  exact absurd hle (by decide)

/-- Two edges of `H` sharing an endpoint have different other endpoints. -/
theorem fA : ∀ t t' : Fin 12, t ≠ t' → (evH t).1 = (evH t').1 → (evH t).2 ≠ (evH t').2 := by
  decide
theorem fB : ∀ t t' : Fin 12, t ≠ t' → (evH t).1 = (evH t').2 → (evH t).2 ≠ (evH t').1 := by
  decide
theorem fC : ∀ t t' : Fin 12, t ≠ t' → (evH t).2 = (evH t').1 → (evH t).1 ≠ (evH t').2 := by
  decide
theorem fD : ∀ t t' : Fin 12, t ≠ t' → (evH t).2 = (evH t').2 → (evH t).1 ≠ (evH t').1 := by
  decide

/-- Vertex-disjointness of two edges of `H`. -/
def djH (t t' : Fin 12) : Prop :=
  (evH t).1 ≠ (evH t').1 ∧ (evH t).1 ≠ (evH t').2 ∧ (evH t).2 ≠ (evH t').1 ∧
    (evH t).2 ≠ (evH t').2

-- In one copy of `H`, a matching with at most 1, 3, 3 edges of the three colours has at most
-- 3 edges: the perfect matchings of `H` have colour counts (4,0,0), (0,4,0), (0,0,4) or (2,0,2).
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 200000 in
theorem core : ∀ S : Finset (Fin 12), (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → djH t t') →
    (S.filter (fun t => colH t = 0)).card ≤ 1 → (S.filter (fun t => colH t = 1)).card ≤ 3 →
    (S.filter (fun t => colH t = 2)).card ≤ 3 →
    (S.filter (fun t => colH t = 0)).card + (S.filter (fun t => colH t = 1)).card +
      (S.filter (fun t => colH t = 2)).card ≤ 3 := by
  unfold djH
  decide +kernel

theorem edge_inj : ∀ p q : Fin 2 × Fin 12, ((ev p).1 = (ev q).1 ∧ (ev p).2 = (ev q).2) ∨
    ((ev p).1 = (ev q).2 ∧ (ev p).2 = (ev q).1) → p = q := by
  unfold ev
  decide +kernel

section main

open Classical

variable (M : G.Subgraph)

/-- The edges of copy `c` of `H` used by `M`. -/
noncomputable def S (c : Fin 2) : Finset (Fin 12) :=
  Finset.univ.filter fun t => M.Adj (c, (evH t).1) (c, (evH t).2)

theorem cnt_eq (i : Fin 3) : (M.edgeSet ∩ (Mi i).edgeSet).ncard =
    ((S M 0).filter (fun t => colH t = i)).card + ((S M 1).filter (fun t => colH t = i)).card := by
  set P : Finset (Fin 2 × Fin 12) :=
    Finset.univ.filter fun p => M.Adj (ev p).1 (ev p).2 ∧ colH p.2 = i with hP
  have hset : M.edgeSet ∩ (Mi i).edgeSet = ((P.image fun p => s((ev p).1, (ev p).2) : Finset _) :
      Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
      simp only [Set.mem_inter_iff, SimpleGraph.Subgraph.mem_edgeSet, Mi_adj, Finset.coe_image,
        Set.mem_image, Finset.mem_coe, hP, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hM, hc⟩
        simp only [colG, SimpleGraph.fromRel_adj] at hc
        obtain ⟨-, ⟨p, hpi, hp⟩ | ⟨p, hpi, hp⟩⟩ := hc
        · refine ⟨p, ⟨?_, hpi⟩, ?_⟩
          · rw [hp]; exact hM
          · rw [hp]
        · refine ⟨p, ⟨?_, hpi⟩, ?_⟩
          · rw [hp]; exact hM.symm
          · rw [hp]; exact Sym2.eq_swap
      · rintro ⟨p, ⟨hM, hpi⟩, he⟩
        rw [Sym2.eq_iff] at he
        have hxy : M.Adj x y := by
          rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h1, ← h2]; exact hM
          · rw [← h1, ← h2]; exact hM.symm
        refine ⟨hxy, ?_⟩
        simp only [colG, SimpleGraph.fromRel_adj]
        refine ⟨G.ne_of_adj (M.adj_sub hxy), ?_⟩
        rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨p, hpi, Prod.ext h1 h2⟩
        · exact Or.inr ⟨p, hpi, Prod.ext h1 h2⟩
  have hinj : Function.Injective fun p : Fin 2 × Fin 12 => s((ev p).1, (ev p).2) := by
    intro p q h
    exact edge_inj p q (Sym2.eq_iff.1 h)
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj, hP, Finset.card_filter,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [S, Finset.filter_filter, Finset.card_filter]
  rfl

theorem S_match (hM : M.IsMatching) (c : Fin 2) :
    ∀ t ∈ S M c, ∀ t' ∈ S M c, t ≠ t' → djH t t' := by
  have uniq : ∀ v w w', M.Adj v w → M.Adj v w' → w = w' := fun v w w' h h' =>
    (hM (M.edge_vert h)).unique h h'
  intro t ht t' ht' hne
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · apply fA t t' hne h
    rw [← h] at ht'
    exact (Prod.mk.inj (uniq _ _ _ ht ht')).2
  · apply fB t t' hne h
    have ht'' := ht'.symm
    rw [← h] at ht''
    exact (Prod.mk.inj (uniq _ _ _ ht ht'')).2
  · apply fC t t' hne h
    rw [← h] at ht'
    exact (Prod.mk.inj (uniq _ _ _ ht.symm ht')).2
  · apply fD t t' hne h
    have ht'' := ht'.symm
    rw [← h] at ht''
    exact (Prod.mk.inj (uniq _ _ _ ht.symm ht'')).2

theorem no_split (hM : M.IsMatching) (h1 : (M.edgeSet ∩ (Mi 0).edgeSet).ncard = 1)
    (h2 : (M.edgeSet ∩ (Mi 1).edgeSet).ncard = 3) (h3 : (M.edgeSet ∩ (Mi 2).edgeSet).ncard = 3) :
    False := by
  rw [cnt_eq] at h1 h2 h3
  have k0 := core (S M 0) (S_match M hM 0) (by omega) (by omega) (by omega)
  have k1 := core (S M 1) (S_match M hM 1) (by omega) (by omega) (by omega)
  omega

end main

end OMA.Disproof_arxiv_2212_03100

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2212_03100.main) := by
  intro h
  obtain ⟨M, hM, h1, h2, h3⟩ := h OMA.Disproof_arxiv_2212_03100.V 8 OMA.Disproof_arxiv_2212_03100.G
    (OMA.Disproof_arxiv_2212_03100.Mi 0) (OMA.Disproof_arxiv_2212_03100.Mi 1)
    (OMA.Disproof_arxiv_2212_03100.Mi 2) 1 3 3 rfl
    (OMA.Disproof_arxiv_2212_03100.perfect 0) (OMA.Disproof_arxiv_2212_03100.perfect 1)
    (OMA.Disproof_arxiv_2212_03100.perfect 2)
    (OMA.Disproof_arxiv_2212_03100.disj 0 1 (by decide))
    (OMA.Disproof_arxiv_2212_03100.disj 0 2 (by decide))
    (OMA.Disproof_arxiv_2212_03100.disj 1 2 (by decide))
    OMA.Disproof_arxiv_2212_03100.union rfl
    ⟨_, OMA.Disproof_arxiv_2212_03100.not_K4⟩
  exact OMA.Disproof_arxiv_2212_03100.no_split M hM h1 h2 h3
