import OMAReductions.R_Erdos743_erdos_743_variants_largest_trees_R1

/-! Few-leaf packing with ordered star reserves, following Barnabás Janzer and Richard Montgomery. -/

namespace Erdos743

theorem degree_eq_ncard {V : Type*} (G : SimpleGraph V) (v : V) [Fintype (G.neighborSet v)] :
    G.degree v = (G.neighborSet v).ncard := (Set.ncard_eq_toFinset_card' _).symm

theorem edge_card_eq_ncard {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = G.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm

/-- Mapping a graph cannot put an edge at a vertex outside the embedding range. -/
theorem map_left_mem_range {U V : Type*} {T : SimpleGraph U} {e : U ↪ V} {u v : V}
    (h : (T.map e).Adj u v) : u ∈ Set.range e := by
  obtain ⟨x, _, _, hx, _⟩ := (SimpleGraph.map_adj ..).mp h
  exact ⟨x, hx⟩

end Erdos743

namespace Largest743.OrderedStage
open scoped Classical
variable {n : ℕ}

noncomputable def rightNeighbors (G : SimpleGraph (Fin n)) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => G.Adj v w ∧ v < w

noncomputable def rightDegree (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (rightNeighbors G v).card

@[simp] theorem mem_rightNeighbors {G : SimpleGraph (Fin n)} {v w : Fin n} :
    w ∈ rightNeighbors G v ↔ G.Adj v w ∧ v < w := by simp [rightNeighbors]

end Largest743.OrderedStage

/- A concrete bridge from the ordered packing output to the high-minimum-degree
residual graph used in the reduction. Tree positions are zero-based ranks, so a
rank `k : Fin r` carries a tree on `n - k.val` vertices. -/

namespace Erdos743.OrderedH1

open scoped Classical
open SimpleGraph Largest743.OrderedStage

variable {n r : ℕ}

/-- Canonical increasing maps from finite rank sets to the full order. -/
noncomputable def pathRank (stars : Finset (Fin r)) :
    Fin ( (Finset.univ \ stars).card) ↪o Fin r :=
  (Finset.univ \ stars).orderEmbOfFin rfl

noncomputable def starRank (stars : Finset (Fin r)) :
    Fin stars.card ↪o Fin r := stars.orderEmbOfFin rfl

@[simp] theorem pathRank_mem (stars : Finset (Fin r))
    (i : Fin ((Finset.univ \ stars).card)) : pathRank stars i ∈ Finset.univ \ stars := by
  exact Finset.orderEmbOfFin_mem _ _ _

@[simp] theorem starRank_mem (stars : Finset (Fin r)) (i : Fin stars.card) :
    starRank stars i ∈ stars := by
  exact Finset.orderEmbOfFin_mem _ _ _

theorem image_pathRank (stars : Finset (Fin r)) :
    Finset.univ.image (pathRank stars) = Finset.univ \ stars := by
  exact Finset.image_orderEmbOfFin_univ _ rfl

theorem image_starRank (stars : Finset (Fin r)) :
    Finset.univ.image (starRank stars) = stars := by
  exact Finset.image_orderEmbOfFin_univ _ rfl

theorem prefix_count {α : Type*} [LinearOrder α] (S : Finset α) (a : α) :
    (S.filter (· < a)).card =
      (Finset.univ.filter fun i => S.orderEmbOfFin rfl i < a).card := by
  classical
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S rfl, Finset.filter_image]
  exact Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective

lemma prefix_index {α : Type*} [LinearOrder α] (S : Finset α) (i : Fin S.card) :
    (S.filter fun v => v < S.orderEmbOfFin rfl i).card = i.val := by
  rw [prefix_count]
  have interval : Finset.univ.filter (· < i) = Finset.Iio i := by ext; simp
  simp only [OrderEmbedding.lt_iff_lt, interval, Fin.card_Iio]

/-- An increasing enumeration crosses a threshold at the size of its lower part. -/
theorem rank_lt_iff {α : Type*} [LinearOrder α] (S : Finset α) (i : Fin S.card) (a : α) :
    S.orderEmbOfFin rfl i < a ↔ i.val < (S.filter (· < a)).card := by
  classical
  rw [prefix_count]
  let f := S.orderEmbOfFin rfl
  let P := Finset.univ.filter fun j => f j < a
  change f i < a ↔ i.val < P.card
  by_cases h : f i < a
  · have inc : Finset.Iic i ⊆ P := fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (f.monotone (Finset.mem_Iic.mp hj)).trans_lt h⟩
    exact iff_of_true h (by have := Finset.card_le_card inc; rw [Fin.card_Iic] at this; omega)
  · have inc : P ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.mpr (f.lt_iff_lt.mp (((Finset.mem_filter.mp hj).2).trans_le (not_lt.mp h)))
    exact iff_of_false h (by have := Finset.card_le_card inc; rw [Fin.card_Iio] at this; omega)

theorem card_rank_prefix_split (stars : Finset (Fin r)) (s : Fin r) :
    s.val =
      (stars.filter fun x => x < s).card +
        ((Finset.univ \ stars).filter fun x => x < s).card := by
  have disj : Disjoint (stars.filter (· < s)) ((Finset.univ \ stars).filter (· < s)) :=
    Finset.disjoint_sdiff.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have partition : stars.filter (· < s) ∪ (Finset.univ \ stars).filter (· < s) = Finset.Iio s := by
    ext x; by_cases hx : x ∈ stars <;> simp [hx]
  rw [← Finset.card_union_of_disjoint disj, partition, Fin.card_Iio]

theorem pathPrefixCount_rank_sum (S : Finset (Fin r)) (i : Fin S.card) :
    i.val + ((Finset.univ : Finset (Fin (Finset.univ \ S).card)).filter
      fun j => pathRank S j < starRank S i).card = (starRank S i).val := by
  have split := card_rank_prefix_split S (starRank S i)
  change _ = (S.filter (· < S.orderEmbOfFin rfl i)).card + _ at split
  rw [prefix_index, prefix_count] at split
  exact split.symm

/-- Every vertex position after `v`, except its used right-neighbours, is a
free right-neighbour in the complement. -/
theorem rightDegree_compl_reserve (G : SimpleGraph (Fin n)) (v : Fin n)
    (m order : ℕ) (horder : v.val + m ≤ n - order) (hsize : order ≤ n)
    (hdeg : rightDegree G v ≤ m) : order - 1 ≤ rightDegree Gᶜ v := by
  have he : rightNeighbors Gᶜ v = Finset.Ioi v \ rightNeighbors G v := by
    ext w
    simp only [mem_rightNeighbors, SimpleGraph.compl_adj, Finset.mem_sdiff, Finset.mem_Ioi]
    grind [ne_of_lt]
  unfold rightDegree at *
  rw [he, Finset.card_sdiff_of_subset (fun w hw => Finset.mem_Ioi.mpr (mem_rightNeighbors.mp hw).2), Fin.card_Ioi]
  omega

end Erdos743.OrderedH1

/- Host labels, future star centers, and disjoint connector reserves for the ordered packing. -/

namespace Erdos743.OrderedLayout

open OrderedH1
open scoped Classical

variable {n m : ℕ}

 def band (n l h : ℕ) : Finset (Fin n) := Finset.univ.filter fun x => l ≤ x.val ∧ x.val < h

@[simp] lemma mem_band {x : Fin n} {l h : ℕ} : x ∈ band n l h ↔ l ≤ x.val ∧ x.val < h := by simp [band]

lemma card_band (l h : ℕ) (hn : h ≤ n) : (band n l h).card = h-l := by
  rw [← Nat.card_Ico l h]
  apply Finset.card_bij (fun v _ => v.val)
  · intro v hv; exact Finset.mem_Ico.mpr (mem_band.mp hv)
  · intro a _ b _ hab; exact Fin.ext hab
  · intro a ha; obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ha
    exact ⟨⟨a,lt_of_lt_of_le hi hn⟩, mem_band.mpr ⟨lo,hi⟩,rfl⟩

lemma join {l h : ℕ} (lh : l ≤ h) : band n l h ∪ band n h n = band n l n := by
  ext x; simp only [Finset.mem_union, mem_band]; have := x.isLt; omega

noncomputable def cut (S : Finset (Fin m)) (j : Fin (Finset.univ \ S).card) : ℕ :=
  (S.filter fun v => v < pathRank S j).card

lemma cut_le (S : Finset (Fin m)) (j : Fin (Finset.univ \ S).card) : cut S j ≤ S.card :=
  Finset.card_filter_le ..

lemma rank_eq (S : Finset (Fin m)) (j : Fin (Finset.univ \ S).card) :
    (pathRank S j).val = cut S j + j.val := by
  exact (card_rank_prefix_split S (pathRank S j)).trans
    (congrArg (cut S j + ·) (prefix_index (Finset.univ \ S) j))

private lemma lower_filter {α : Type*} [LinearOrder α] (S : Finset α) {a b : α} (h : a ≤ b) :
    S.filter (· < a) ⊆ S.filter (· < b) := by
  intro x hx; obtain ⟨hs, lt⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hs, lt_of_lt_of_le lt h⟩

lemma cut_mono (S : Finset (Fin m)) : Monotone (cut S) := by
  intro i j hij; exact Finset.card_le_card (lower_filter S ((pathRank S).monotone hij))

lemma after_cut (S : Finset (Fin m)) (i : Fin (Finset.univ \ S).card) (j : Fin S.card) :
    cut S i ≤ j.val ↔ pathRank S i < starRank S j := by
  have ne : pathRank S i ≠ starRank S j := fun eq => (Finset.mem_sdiff.mp (pathRank_mem S i)).2 (eq ▸ starRank_mem S j)
  have h := rank_lt_iff S j (pathRank S i)
  change starRank S j < pathRank S i ↔ j.val < cut S i at h
  exact ⟨fun le => lt_of_le_of_ne (not_lt.mp fun lt => (h.mp lt).not_ge le) ne,
    fun lt => not_lt.mp fun hj => lt.asymm (h.mpr hj)⟩

 def center (S : Finset (Fin m)) (hs : S.card ≤ n) : Fin S.card ↪ Fin n := Fin.castLEEmb hs
noncomputable def future (n : ℕ) (S : Finset (Fin m)) (i : Fin (Finset.univ \ S).card) := band n (cut S i) S.card
 def outside (n : ℕ) (S : Finset (Fin m)) := band n S.card n

lemma future_size (S : Finset (Fin m)) (hm : m ≤ n) (i : Fin (Finset.univ \ S).card) :
    (future n S i ∪ outside n S).card = n - (pathRank S i).val + i.val := by
  rw [future, outside, join (cut_le S i), card_band _ _ le_rfl]
  have := rank_eq S i; have := (pathRank S i).isLt; omega

lemma future_anti (S : Finset (Fin m)) : Antitone (future n S) := by
  intro i j hij v hv; exact mem_band.mpr ⟨(cut_mono S hij).trans (mem_band.mp hv).1, (mem_band.mp hv).2⟩

 def slots (n s : ℕ) (i : Fin s) := band n (n-20*s+20*i.val) (n-20*s+20*i.val+20)
 def allSlots (n s : ℕ) := band n (n-20*s) n

lemma slots_card {s : ℕ} (fit : 20*s ≤ n) (i : Fin s) : (slots n s i).card = 20 := by
  have := i.isLt; rw [slots, card_band _ _ (by omega)]; omega

lemma slots_disjoint {s : ℕ} {i j : Fin s} (ne : i ≠ j) : Disjoint (slots n s i) (slots n s j) := by
  apply Finset.disjoint_left.mpr; intro x hi hj
  obtain ⟨l,h⟩ := mem_band.mp hi; obtain ⟨l',h'⟩ := mem_band.mp hj; exact ne (Fin.ext (by omega))

lemma slots_union {s : ℕ} (fit : 20*s ≤ n) : Finset.univ.biUnion (slots n s) = allSlots n s := by
  ext x; rw [Finset.mem_biUnion, allSlots, mem_band]
  constructor
  · rintro ⟨i,_,hi⟩; have := (mem_band.mp hi).1; exact ⟨by omega,x.isLt⟩
  · rintro ⟨lo,hi⟩; let k := (x.val-(n-20*s))/20
    have hk : k < s := by dsimp [k]; omega
    exact ⟨⟨k,hk⟩,Finset.mem_univ _,mem_band.mpr (by dsimp [k]; omega)⟩

end Erdos743.OrderedLayout

/- Complete the path-only ordered packing by placing the stars at their canonical centers. -/

namespace Erdos743.StarCompletion

open Finset SimpleGraph
open OrderedH1 (pathRank starRank)
open scoped Classical

variable {n r : ℕ}

/-- Source path indices, in decreasing order of tree size. -/
abbrev PathIndex (S : Finset (Fin r)) := Fin (univ \ S).card

noncomputable def prefixCount (S : Finset (Fin r)) (i : Fin S.card) : ℕ :=
  (univ.filter fun j : PathIndex S => pathRank S j < starRank S i).card

end Erdos743.StarCompletion

namespace RootExposure

open SimpleGraph

variable {U V : Type*} {T : SimpleGraph U}

/-- An edge joins consecutive levels of a rooted tree. -/
theorem edge_levels (ht : T.IsTree) (r : U) {v w : U} (h : T.Adj v w) :
    T.dist r w = T.dist r v + 1 ∨ T.dist r v = T.dist r w + 1 := by
  classical
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist r v
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist r w
  have pp := p.isPath_of_length_eq_dist hp
  have qq := q.isPath_of_length_eq_dist hq
  by_cases hv : v ∈ q.support
  · left
    rw [← hp, ← hq, ht.isAcyclic.path_concat pp qq h hv, Walk.length_concat]
  · right
    have hw := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pp qq h hv
    rw [← hp, ← hq, ht.isAcyclic.path_concat qq pp h.symm hw, Walk.length_concat]

/-- A nonroot vertex has a unique neighbor closer to the root. -/
theorem unique_parent (ht : T.IsTree) {r v : U} (hv : v ≠ r) :
    ∃! w, T.Adj v w ∧ T.dist r w < T.dist r v := by
  classical
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist r v
  have pp := p.isPath_of_length_eq_dist hp
  have hn : ¬ p.Nil := fun h => hv h.eq.symm
  refine ⟨p.penultimate, ⟨p.adj_penultimate hn |>.symm, ?_⟩, ?_⟩
  · have hh : T.dist r p.penultimate ≤ p.reverse.tail.length := by
      simpa [SimpleGraph.dist_comm, Walk.snd_reverse] using (T.dist_le p.reverse.tail)
    have hh'0 := p.reverse.length_tail_add_one (by simpa using hn)
    have hh' : p.reverse.tail.length + 1 = T.dist r v := by
      rw [Walk.length_reverse, hp] at hh'0
      exact hh'0
    omega
  · intro w ⟨hadj, hlt⟩
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist r w
    have qq := q.isPath_of_length_eq_dist hq
    have hvq : v ∉ q.support := by
      intro hmem
      have he := congrArg Walk.length (ht.isAcyclic.path_concat pp qq hadj hmem)
      rw [Walk.length_concat, hp, hq] at he
      omega
    have hw := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pp qq hadj hvq
    exact ht.isAcyclic.eq_penultimate_of_adj_end pp hadj hw

variable [Fintype U]

theorem keyRank (d : U → ℕ) : ∃ e : U ≃ Fin (Fintype.card U), ∀ {x y}, d x < d y → e x < e y := by
  classical
  let tie := Fintype.equivFin U
  let key (x : U) : ℕ ×ₗ Fin (Fintype.card U) := toLex (d x, tie x)
  let _ : LinearOrder U := LinearOrder.lift' key fun x y eq =>
    tie.injective (congrArg (fun k : ℕ ×ₗ Fin (Fintype.card U) => (ofLex k).2) eq)
  let e := (Fintype.orderIsoFinOfCardEq U rfl).symm
  exact ⟨e.toEquiv, fun h => e.strictMono (show key _ < key _ from Prod.Lex.toLex_lt_toLex.mpr (.inl h))⟩

theorem treeRank {T : SimpleGraph U} (ht : T.IsTree) (t : U) :
    ∃ e : U ≃ Fin (Fintype.card U), (e t).val = 0 ∧
      ∀ {x y}, T.Adj x y → (e y < e x ↔ T.dist t y < T.dist t x) := by
  obtain ⟨e,mono⟩ := keyRank (T.dist t)
  obtain ⟨y,ey⟩ := e.surjective ⟨0, (e t).isLt.pos⟩
  refine ⟨e, ?_, fun {x y} a => ⟨fun h => ?_, fun h => mono h⟩⟩
  · by_contra ne
    have ny : y ≠ t := fun hy => ne (hy ▸ congrArg Fin.val ey)
    have lt : T.dist t t < T.dist t y := by
      rw [dist_self]
      exact Nat.pos_of_ne_zero (fun h => ny (ht.connected.dist_eq_zero_iff.mp h).symm)
    have h := mono lt
    rw [ey] at h
    exact (Nat.not_lt_zero _ h)
  · rcases edge_levels ht t a with step | step
    · exact (h.asymm (mono (by omega))).elim
    · omega

end RootExposure

namespace Erdos743.TreePieces

variable {V : Type*} (G : SimpleGraph V)
open SimpleGraph

theorem component_vertices {K : Set V} (C : G.ComponentCompl K) :
    (Subtype.val : (Kᶜ : Set V) → V) '' ConnectedComponent.supp C = (C : Set V) := by
  ext v
  exact ⟨fun ⟨a, h, e⟩ => e ▸ ⟨a.property, h⟩, fun ⟨h, e⟩ => ⟨⟨v, h⟩, e, rfl⟩⟩

theorem connected_subtype_image {K : Set V} (L : Set K)
    (hL : ((G.induce K).induce L).Connected) :
    (G.induce (Subtype.val '' L)).Connected := by
  let f : (G.induce K).induce L →g G.induce (Subtype.val '' L) :=
    ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
  exact hL.map f (by rintro ⟨v, a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)

private theorem connected_sets_unique_edge (ht : G.IsAcyclic) {S U : Set V}
    (hS : (G.induce S).Preconnected) (hU : (G.induce U).Preconnected)
    (hd : Disjoint S U) {x x' y y' : V} (hx : x ∈ S) (hx' : x' ∈ S)
    (hy : y ∈ U) (hy' : y' ∈ U) (he : G.Adj x y) (he' : G.Adj x' y') :
    x' = x ∧ y' = y := by
  let D := G.deleteEdges {s(x,y)}
  have side {A : Set V} {a b : A} (h : (G.induce A).Reachable a b) (outside : x ∉ A ∨ y ∉ A) :
      D.Reachable a.val b.val := by
    let f : G.induce A →g D := ⟨Subtype.val, fun {u v} e => deleteEdges_adj.mpr ⟨e, fun bad => by
      rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad) with ⟨ex, ey⟩ | ⟨ey, ex⟩ <;>
        exact outside.elim (fun hn => hn (ex ▸ Subtype.property _)) (fun hn => hn (ey ▸ Subtype.property _))⟩⟩
    exact h.map f
  by_contra n
  have e : D.Adj x' y' := deleteEdges_adj.mpr ⟨he', fun bad =>
    (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp bad)).elim n fun h =>
      Set.disjoint_left.mp hd (h.1 ▸ hx') hy⟩
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht he)
    ((side (hS ⟨x,hx⟩ ⟨x',hx'⟩) (.inr fun h => Set.disjoint_left.mp hd h hy)).trans
      (e.reachable.trans (side (hU ⟨y',hy'⟩ ⟨y,hy⟩) (.inl (Set.disjoint_left.mp hd hx)))))

theorem component_edge {K : Set V} (C : G.ComponentCompl K) (ht : G.IsAcyclic)
    (hK : (G.induce K).Preconnected) {a b x y : V} (ha : a ∈ K) (hb : b ∈ K)
    (hx : x ∈ C) (hy : y ∈ C) (hax : G.Adj a x) (hby : G.Adj b y) : b = a ∧ y = x := by
  have hc := connected_subtype_image G (ConnectedComponent.supp C) C.connected_toSimpleGraph
  rw [component_vertices G C] at hc
  exact connected_sets_unique_edge G ht hK hc.preconnected C.disjoint_right ha hb hx hy hax hby

/-- The root and a selection of components in its complement. -/
def branchPiece (s : V) (S : Set (G.ComponentCompl {s})) : Set V :=
  insert s {v | ∃ C ∈ S, v ∈ C}

theorem mem_branchPiece (s : V) (S : Set (G.ComponentCompl {s})) {v : V} (h : v ∉ ({s} : Set V)) :
    v ∈ branchPiece G s S ↔ G.componentComplMk h ∈ S := by
  refine ⟨?_, fun hv => Or.inr ⟨_, hv, G.componentComplMk_mem h⟩⟩
  rintro (hs | ⟨C,hc,hv⟩)
  · exact (h hs).elim
  · rw [show G.componentComplMk h = C from hv.choose_spec]
    exact hc

theorem branchPiece_closed (s : V) (S : Set (G.ComponentCompl {s}))
    {u v : V} (hu : u ∈ branchPiece G s S) (hn : u ∉ ({s} : Set V))
    (hm : v ∉ ({s} : Set V)) (adj : G.Adj u v) : v ∈ branchPiece G s S := by
  obtain rfl | ⟨C,hC,h⟩ := hu
  · exact (hn (Set.mem_singleton _)).elim
  · exact Or.inr ⟨C,hC,ComponentCompl.mem_of_adj _ _ h hm adj⟩

theorem branchPiece_connected (hG : G.Connected) (s : V) (S : Set (G.ComponentCompl {s})) :
    (G.induce (branchPiece G s S)).Connected := by
  apply G.induce_connected_of_patches s (Or.inl rfl)
  rintro v (hv | ⟨C,hC,hv⟩)
  · subst v
    exact ⟨{s}, Set.singleton_subset_iff.mpr (Or.inl rfl), rfl, rfl, .refl _⟩
  obtain ⟨⟨x,y⟩,hx,hy,e⟩ := C.exists_adj_boundary_pair hG.preconnected (Set.singleton_nonempty s)
  have ys : y = s := Set.mem_singleton_iff.mp hy
  subst y
  have hc := connected_subtype_image G (ConnectedComponent.supp C) C.connected_toSimpleGraph
  rw [component_vertices G C] at hc
  refine ⟨insert s (C : Set V), (fun _ h => h.imp_right fun hv => ⟨C,hC,hv⟩), Or.inl rfl, Or.inr hv, ?_⟩
  exact (connected_induce_union (s := {s}) .of_subsingleton hc.preconnected (Set.mem_singleton s) hx e.symm) _ _

/-- Membership in an exterior component propagates any predicate closed along its edges. -/
theorem component_closed {K A : Set V} (C : G.ComponentCompl K) {v : V} (hv : v ∈ C) (ha : v ∈ A)
    (closed : ∀ ⦃x y⦄, x ∉ K → y ∉ K → x ∈ A → G.Adj x y → y ∈ A) : (C : Set V) ⊆ A := by
  let f : G.ComponentCompl K → Prop := ComponentCompl.lift (fun {x} _ => x ∈ A)
    (fun {_ _} hx hy e => propext ⟨fun h => closed hx hy h e, fun h => closed hy hx h e.symm⟩)
  rintro w ⟨_, ew⟩
  exact (congrArg f (ew.trans hv.choose_spec.symm)).mpr ha

/-- A connected induced core in a finite connected graph extends to every
intermediate prescribed cardinality. -/
theorem exists_connected_core_extension [Fintype V] (hG : G.Connected)
    (A : Finset V) (hA : (G.induce (A : Set V)).Connected)
    (k : ℕ) (hAk : A.card ≤ k) (hk : k ≤ Fintype.card V) :
    ∃ B : Finset V, A ⊆ B ∧ B.card = k ∧
      (G.induce (B : Set V)).Connected := by
  classical
  have grow (d : ℕ) (A : Finset V) (hd : A.card + d = k) (hc : (G.induce (A : Set V)).Connected) :
      ∃ B : Finset V, A ⊆ B ∧ B.card = k ∧ (G.induce (B : Set V)).Connected := by
    induction d generalizing A with
    | zero => exact ⟨A, le_rfl, by omega, hc⟩
    | succ d ih =>
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show A.card < Fintype.card V by omega)
      obtain ⟨a⟩ := hc.nonempty
      let C := G.componentComplMk (K := (A : Set V)) hx
      obtain ⟨⟨z, y⟩, hz, hy, adj⟩ := C.exists_adj_boundary_pair hG.preconnected ⟨a.val, a.property⟩
      have hI : (G.induce ((insert z A : Finset V) : Set V)).Connected := by
        rw [Finset.coe_insert]
        exact connected_induce_union (s := {z}) (v := z)
          .of_subsingleton hc.preconnected (Set.mem_singleton z) hy adj
      have hn : z ∉ A := ComponentCompl.notMem_of_mem hz
      obtain ⟨B, hAB, hBk, hBc⟩ := ih (insert z A) (by rw [Finset.card_insert_of_notMem hn]; omega) hI
      exact ⟨B, (Finset.subset_insert z A).trans hAB, hBk, hBc⟩
  exact grow (k - A.card) A (by omega) hA

/-- Janzer–Montgomery Lemma 3.2. Minimize an oversized piece whose interior avoids `t`. -/
theorem two_subtree_separator [Finite V] (hG : G.IsTree) (t : V) (m : ℕ)
    (hm : 1 ≤ m) (hlt : m < Nat.card V) :
    ∃ (s : V) (A B : Set V), t ∈ B ∧
      m < A.ncard ∧ A.ncard ≤ 2 * m ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧
      A ∪ B = Set.univ ∧ A ∩ B = {s} ∧
      ∀ ⦃u v : V⦄, G.Adj u v →
        (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  classical
  let P (n : ℕ) := ∃ (s : V) (S : Set (G.ComponentCompl {s})),
    t ∉ branchPiece G s S \ {s} ∧ (branchPiece G s S).ncard = n ∧ m < n
  have whole : branchPiece G t Set.univ = Set.univ := by
    ext v
    by_cases h : v ∈ ({t} : Set V)
    · exact iff_of_true (Or.inl h) trivial
    · simp [mem_branchPiece G t Set.univ h]
  have hP : ∃ n, P n := ⟨Nat.card V,t,Set.univ,by simp,by simp [whole],hlt⟩
  obtain ⟨s,S,ht,card,big⟩ := Nat.find_spec hP
  let A := branchPiece G s S
  let B := branchPiece G s Sᶜ
  have largeA : m < A.ncard := card ▸ big
  have min {x} {I} (htI : t ∉ branchPiece G x I \ {x}) (hsub : branchPiece G x I ⊂ A) :
      (branchPiece G x I).ncard ≤ m := by
    by_contra! h
    exact (Nat.find_min' hP ⟨x,I,htI,rfl,h⟩).not_gt (card ▸ Set.ncard_lt_ncard hsub)
  have small (C : G.ComponentCompl {s}) (hC : C ∈ S) : (C : Set V).ncard ≤ m := by
    obtain ⟨⟨x,y⟩,hx,hy,e⟩ := C.exists_adj_boundary_pair hG.connected.preconnected (Set.singleton_nonempty s)
    have ys : y = s := Set.mem_singleton_iff.mp hy
    subst y
    let I : Set (G.ComponentCompl {x}) := {D | (D : Set V) ⊆ C}
    have eq : branchPiece G x I = (C : Set V) := by
      ext v
      constructor
      · rintro (rfl | ⟨D,hD,hv⟩)
        · exact hx
        · exact hD hv
      · intro hv
        by_cases hn : v ∈ ({x} : Set V)
        · exact Or.inl hn
        · refine Or.inr ⟨G.componentComplMk hn, component_closed G _ (G.componentComplMk_mem hn) hv ?_,
            G.componentComplMk_mem hn⟩
          intro a b ha _ haC eab
          by_contra nb
          have bs : b = s := by
            by_contra ne
            exact nb (ComponentCompl.mem_of_adj a b haC ne eab)
          subst b
          exact ha ((component_edge G C hG.isAcyclic .of_subsingleton (Set.mem_singleton s)
            (Set.mem_singleton s) hx haC e.symm eab.symm).2)
    have sub : (C : Set V) ⊆ A := fun _ hv => Or.inr ⟨C,hC,hv⟩
    rw [← eq]
    exact min (fun h => ht ⟨sub (eq ▸ h.1), ComponentCompl.notMem_of_mem (eq ▸ h.1)⟩)
      (lt_of_le_not_ge (eq.symm ▸ sub) (fun h => ComponentCompl.notMem_of_mem (eq ▸ h (Or.inl rfl)) (Set.mem_singleton s)))
  have upper : A.ncard ≤ 2*m := by
    have nz : ∃ v ∈ A, v ∉ ({s} : Set V) := by
      by_contra! h
      have low := Set.ncard_le_ncard h
      rw [Set.ncard_singleton] at low
      omega
    obtain ⟨v,hv,hn⟩ := nz
    let C := G.componentComplMk hn
    have hC : C ∈ S := (mem_branchPiece G s S hn).mp hv
    let J := S \ {C}
    have sub : branchPiece G s J ⊆ A := by
      rintro w (rfl | ⟨D,hD,h⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨D,hD.1,h⟩
    have low := min (I := J) (fun h => ht ⟨sub h.1,h.2⟩)
      (lt_of_le_not_ge sub (fun h => ((mem_branchPiece G s J hn).mp (h hv)).2 rfl))
    have cover : A ⊆ (C : Set V) ∪ branchPiece G s J := by
      rintro w (h | ⟨D,hD,hw⟩)
      · exact Or.inr (Or.inl h)
      by_cases eq : D = C
      · exact Or.inl (eq ▸ hw)
      · exact Or.inr (Or.inr ⟨D,⟨hD,eq⟩,hw⟩)
    have bound := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    have sz := small C hC
    omega
  have onside (v : V) : v ∈ A ∨ v ∈ B := by
    by_cases h : v ∈ ({s} : Set V)
    · exact Or.inl (Or.inl h)
    exact (em (G.componentComplMk h ∈ S)).imp
      (mem_branchPiece G s S h).mpr (mem_branchPiece G s Sᶜ h).mpr
  have htB : t ∈ B := by
    by_cases h : t ∈ ({s} : Set V)
    · exact Or.inl h
    · exact (onside t).resolve_left (fun ha => ht ⟨ha,h⟩)
  have inter : A ∩ B = {s} := by
    ext v
    change (v ∈ branchPiece G s S ∧ v ∈ branchPiece G s Sᶜ) ↔ v ∈ ({s} : Set V)
    by_cases hv : v ∈ ({s} : Set V)
    · exact iff_of_true ⟨Or.inl hv,Or.inl hv⟩ hv
    · simp [mem_branchPiece G s S hv, mem_branchPiece G s Sᶜ hv, hv]
  refine ⟨s,A,B,htB,largeA,upper,branchPiece_connected G hG.connected s S,
    branchPiece_connected G hG.connected s Sᶜ,Set.eq_univ_iff_forall.mpr onside,inter,?_⟩
  intro u v e
  by_cases hu : u ∈ ({s} : Set V)
  · exact (onside v).imp (fun h => ⟨Or.inl hu,h⟩) (fun h => ⟨Or.inl hu,h⟩)
  by_cases hv : v ∈ ({s} : Set V)
  · exact (onside u).imp (fun h => ⟨h,Or.inl hv⟩) (fun h => ⟨h,Or.inl hv⟩)
  exact (onside u).imp (fun h => ⟨h,branchPiece_closed G s S h hu hv e⟩)
    (fun h => ⟨h,branchPiece_closed G s Sᶜ h hu hv e⟩)

theorem two_subtree_separator_induced [Finite V] {S : Set V} (hS : (G.induce S).IsTree)
    (t : S) (m : ℕ) (hm : 1 ≤ m) (hms : m < S.ncard) :
    ∃ (s : V) (A B : Set V), t.val ∈ B ∧ A ⊆ S ∧ B ⊆ S ∧
      m < A.ncard ∧ A.ncard ≤ 2 * m ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧
      A ∪ B = S ∧ A ∩ B = {s} ∧
      ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v →
        (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
  obtain ⟨s, A, B, ht, hl, hr, hA, hB, hu, hi, he⟩ :=
    two_subtree_separator (G.induce S) hS t m hm hms
  have subset (Z : Set S) : Subtype.val '' Z ⊆ S := by rintro _ ⟨v, _, rfl⟩; exact v.property
  refine ⟨s.val, Subtype.val '' A, Subtype.val '' B, Set.mem_image_of_mem _ ht, subset A, subset B, ?_, ?_,
    connected_subtype_image G A hA, connected_subtype_image G B hB, ?_, ?_, ?_⟩
  · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
  · rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
  · rw [← Set.image_union, hu, Set.image_univ, Subtype.range_coe]
  · rw [← Set.image_inter Subtype.val_injective, hi, Set.image_singleton]
  · intro u v hu hv adj
    have h (u : S) (v : S) (Z : Set S) (hz : u ∈ Z ∧ v ∈ Z) :
        u.val ∈ Subtype.val '' Z ∧ v.val ∈ Subtype.val '' Z :=
      ⟨Set.mem_image_of_mem _ hz.1, Set.mem_image_of_mem _ hz.2⟩
    exact (he (show (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from adj)).imp (h ⟨u, hu⟩ ⟨v, hv⟩ A) (h ⟨u, hu⟩ ⟨v, hv⟩ B)

/-- Janzer–Montgomery Corollary 3.3. The two end pieces can have the same
connector; otherwise neither contains the connector of the other. -/
theorem two_end_pieces [Finite V] (hG : G.IsTree) (m₁ m₂ : ℕ)
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hcard : 2 * m₁ + m₂ ≤ Nat.card V) :
    ∃ (s₁ s₂ : V) (A B R : Set V),
      m₁ < A.ncard ∧ A.ncard ≤ 2 * m₁ ∧
      m₂ < B.ncard ∧ B.ncard ≤ 2 * m₂ ∧
      (G.induce A).Connected ∧ (G.induce B).Connected ∧ (G.induce R).Connected ∧
      A ∪ (B ∪ R) = Set.univ ∧
      A ∩ R = {s₁} ∧ B ∩ R = {s₂} ∧ A ∩ B ⊆ ({s₁} : Set V) ∩ {s₂} ∧
      ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨
        (u ∈ R ∧ v ∈ R) := by
  obtain ⟨t⟩ := hG.connected.nonempty
  obtain ⟨s, A, K, -, ha, ha', hAc, hKc, hcov, hint, he⟩ :=
    two_subtree_separator G hG t m₁ hm₁ (by omega)
  have hsAK : s ∈ A ∩ K := hint.symm ▸ Set.mem_singleton _
  have hsum := Set.ncard_union_add_ncard_inter A K
  rw [hcov, hint, Set.ncard_univ, Set.ncard_singleton] at hsum
  obtain ⟨r, B, R, hsR, hB, hR, hb, hb', hBc, hRc, hu, hi, he'⟩ :=
    two_subtree_separator_induced G ⟨hKc, hG.isAcyclic.induce K⟩ ⟨s, hsAK.2⟩ m₂ hm₂ (by omega)
  have hAR : A ∩ R = {s} :=
    Set.Subset.antisymm (hint ▸ Set.inter_subset_inter_right A hR)
      (Set.singleton_subset_iff.mpr ⟨hsAK.1, hsR⟩)
  have hAB : A ∩ B ⊆ ({s} : Set V) ∩ {r} := by
    rintro v ⟨hvA, hvB⟩
    have hvs : v = s := Set.mem_singleton_iff.mp (hint ▸ And.intro hvA (hB hvB))
    exact ⟨hvs, hi ▸ And.intro hvB (hvs ▸ hsR)⟩
  refine ⟨s, r, A, B, R, ha, ha', hb, hb', hAc, hBc, hRc, hu.symm ▸ hcov, hAR, hi, hAB, ?_⟩
  intro u v adj
  rcases he adj with h | ⟨huK, hvK⟩
  · exact .inl h
  · exact .inr (he' huK hvK adj)

/-- A retraction onto a connected core with a connecting walk inside each fibre. -/
structure CoreRetract (K : Set V) where
  root : V → K
  on_core : ∀ x (hx : x ∈ K), root x = ⟨x, hx⟩
  exterior_eq : ∀ ⦃x y⦄, x ∉ K → G.Adj x y → root x = root y
  connect : ∀ x, ∃ p : G.Walk x (root x).val, ∀ y ∈ p.support, root y = root x

noncomputable def coreRetract (hG : G.IsTree) (K : Set V)
    (hK : (G.induce K).Connected) : CoreRetract G K := by
  classical
  have hne := Set.nonempty_coe_sort.mp hK.nonempty
  let witness (C : G.ComponentCompl K) := C.exists_adj_boundary_pair hG.connected.preconnected hne
  let e (C : G.ComponentCompl K) := (witness C).choose
  have he (C : G.ComponentCompl K) := (witness C).choose_spec
  let a (C : G.ComponentCompl K) : K := ⟨(e C).2, (he C).2.1⟩
  let f (v : V) : K := if h : v ∈ K then ⟨v, h⟩ else a (G.componentComplMk h)
  have fixed (x) (hx : x ∈ K) : f x = ⟨x,hx⟩ := dif_pos hx
  have off {x : V} {C : G.ComponentCompl K} (hx : x ∈ C) : f x = a C := by
    obtain ⟨hn,eq⟩ := hx
    exact (dif_neg hn).trans (congrArg a eq)
  refine ⟨f, fixed, ?_, ?_⟩
  · intro x y hx hxy
    let C := G.componentComplMk hx
    have hxc : x ∈ C := G.componentComplMk_mem hx
    by_cases hy : y ∈ K
    · rw [off hxc, fixed y hy]
      exact Subtype.ext (component_edge G C hG.isAcyclic hK.preconnected
        (he C).2.1 hy (he C).1 hxc (he C).2.2.symm hxy.symm).1.symm
    · exact (off hxc).trans (off (ComponentCompl.mem_of_adj x y hxc hy hxy)).symm
  · intro x
    by_cases hx : x ∈ K
    · rw [fixed x hx]
      exact ⟨.nil, fun y hy => (Walk.mem_support_nil_iff.mp hy).symm ▸ fixed x hx⟩
    let C := G.componentComplMk hx
    have hxc : x ∈ C := G.componentComplMk_mem hx
    have hc := connected_subtype_image G (ConnectedComponent.supp C) C.connected_toSimpleGraph
    rw [component_vertices G C] at hc
    obtain ⟨q⟩ := hc ⟨x,hxc⟩ ⟨(e C).1,(he C).1⟩
    let incl : (G.induce (C : Set V)) →g G := ⟨Subtype.val, fun h => h⟩
    let r : G.Walk x (e C).1 := q.map incl
    let p : G.Walk x (e C).2 := r.concat (he C).2.2
    refine ⟨p.copy rfl (congrArg Subtype.val (off hxc)).symm, ?_⟩
    intro y hy
    have sup : p.support = q.support.map Subtype.val ++ [(e C).2] :=
      (r.support_concat (he C).2.2).trans (congrArg (· ++ [(e C).2]) (Walk.support_map incl q))
    rw [Walk.support_copy, sup, List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      exact (off z.property).trans (off hxc).symm
    · exact (fixed _ (he C).2.1).trans (off hxc).symm

end Erdos743.TreePieces
 

/- # Initial partial embeddings in the ordered packing -/

namespace Erdos743.OrderedInitial

open SimpleGraph
open scoped BigOperators

variable {U H : Type*} [Fintype U] [DecidableEq U]

/-- The two ends and the remainder share only their indicated connectors. -/
structure TwoEnds (T : SimpleGraph U) where
  first : Finset U
  second : Finset U
  remainder : Finset U
  firstRoot : first
  secondRoot : second
  firstTree : (T.induce (first : Set U)).IsTree
  secondTree : (T.induce (second : Set U)).IsTree
  remainderTree : (T.induce (remainder : Set U)).IsTree
  cover : first ∪ (second ∪ remainder) = Finset.univ
  firstInter : first ∩ remainder = {firstRoot.val}
  secondInter : second ∩ remainder = {secondRoot.val}
  endsInter : first ∩ second ⊆ {firstRoot.val} ∩ {secondRoot.val}
  edgeCover : ∀ ⦃x y⦄, T.Adj x y →
    (x ∈ first ∧ y ∈ first) ∨ (x ∈ second ∧ y ∈ second) ∨
      (x ∈ remainder ∧ y ∈ remainder)

structure TwoEnds.Fits {T : SimpleGraph U} (D : TwoEnds T) (a b : ℕ) : Prop where
  first : a < D.first.card ∧ D.first.card ≤ 2*a
  second : b < D.second.card ∧ D.second.card ≤ 2*b

theorem exists_twoEnds (T : SimpleGraph U) (hT : T.IsTree) (m₁ m₂ : ℕ)
    (h₁ : 1 ≤ m₁) (h₂ : 1 ≤ m₂) (hn : 2 * m₁ + m₂ ≤ Fintype.card U) :
    ∃ D : TwoEnds T, D.Fits m₁ m₂ := by
  classical
  obtain ⟨a,b,A,B,R,hA,hA',hB,hB',hAc,hBc,hRc,hcov,ha,hb,hab,he⟩ :=
    TreePieces.two_end_pieces T hT m₁ m₂ h₁ h₂ (by simpa only [Nat.card_eq_fintype_card] using hn)
  lift A to Finset U using A.toFinite
  lift B to Finset U using B.toFinite
  lift R to Finset U using R.toFinite
  simp only [Set.ncard_coe_finset] at hA hA' hB hB'
  have aA : a ∈ (A : Set U) ∩ R := ha.symm ▸ Set.mem_singleton a
  have bB : b ∈ (B : Set U) ∩ R := hb.symm ▸ Set.mem_singleton b
  exact ⟨⟨A,B,R,⟨a,aA.1⟩,⟨b,bB.1⟩,
    ⟨hAc,hT.isAcyclic.induce _⟩,⟨hBc,hT.isAcyclic.induce _⟩,⟨hRc,hT.isAcyclic.induce _⟩,
    by exact_mod_cast hcov, by exact_mod_cast ha, by exact_mod_cast hb,
    Finset.coe_subset.mp (by simpa only [Finset.coe_inter, Finset.coe_singleton] using hab), he⟩,⟨hA,hA'⟩,⟨hB,hB'⟩⟩

omit [DecidableEq U] in
/-- The root is largest and every vertex has at most one rightward neighbour. -/
theorem decreasing_tree_copy [LinearOrder H] (T : SimpleGraph U) (hT : T.IsTree)
    (r : U) (B : Finset H) (hB : B.card = Fintype.card U) :
    ∃ f : U ≃ B, (∀ b : B, b ≤ f r) ∧
      ∀ ⦃x y z⦄, T.Adj x y → f x < f y → T.Adj x z → f x < f z → y = z := by
  obtain ⟨e, zero, edge⟩ := RootExposure.treeRank hT r
  let o := B.orderIsoOfFin hB
  let f := (e.trans Fin.revPerm).trans o.toEquiv
  refine ⟨f, ?_, ?_⟩
  · intro b
    change b ≤ o (e r).rev
    apply o.symm.le_iff_le.mp
    rw [o.symm_apply_apply, Fin.le_rev_iff]
    change (e r).val ≤ _
    simp [zero]
  · have closer {x y} (h : T.Adj x y) (hl : f x < f y) : T.dist r y < T.dist r x := by
      change o (e x).rev < o (e y).rev at hl
      rw [o.lt_iff_lt, Fin.rev_lt_rev] at hl
      exact (edge h).mp hl
    intro x y z xy hy xz hz
    have ne : x ≠ r := by intro eq; simpa [eq] using closer xy hy
    obtain ⟨_, _, unique⟩ := RootExposure.unique_parent hT ne
    exact (unique y ⟨xy, closer xy hy⟩).trans (unique z ⟨xz, closer xz hz⟩).symm

/-- A finite ordered graph with at most one rightward neighbor at each vertex
is a forest: a cycle's least vertex would have two rightward neighbors. -/
theorem isAcyclic_of_right_unique [LinearOrder H] (G : SimpleGraph H)
    (huniq : ∀ {x y z}, G.Adj x y → x < y → G.Adj x z → x < z → y = z) :
    G.IsAcyclic := by
  classical
  intro v p hp
  let S := p.support.toFinset
  have hS : S.Nonempty := ⟨v, List.mem_toFinset.mpr p.start_mem_support⟩
  let x := S.min' hS
  have hx : x ∈ p.support := List.mem_toFinset.mp (Finset.min'_mem S hS)
  let q := p.rotate x hx
  have hq : q.IsCycle := hp.rotate hx
  have hleft := q.adj_snd hq.not_nil
  have hright := (q.adj_penultimate hq.not_nil).symm
  have hmem {y} (hy : y ∈ q.support) : y ∈ S :=
    List.mem_toFinset.mpr ((p.mem_support_rotate_iff x hx).mp hy)
  have hlt {y} (hy : y ∈ q.support) (hyx : x ≠ y) : x < y :=
    lt_of_le_of_ne (Finset.min'_le S y (hmem hy)) hyx
  have hqs : q.snd ∈ q.support := q.getVert_mem_support 1
  have hqp : q.penultimate ∈ q.support :=
    List.mem_of_mem_dropLast (q.penultimate_mem_dropLast_support hq.not_nil)
  exact hq.snd_ne_penultimate (huniq hleft (hlt hqs hleft.ne) hright (hlt hqp hright.ne))

section Families

variable {n : ℕ} {I : Type*} [Fintype I]
variable {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

/-- Initial source fragments and their injections for the family of even trees.
The `W` blocks are differences of the consecutive nested sets. -/
structure InitialAssignments (T : ∀ i, SimpleGraph (S i))
    (W A : I → Finset (Fin n)) (X allA : Finset (Fin n)) (m₂ : I → ℕ) where
  split : ∀ i, TwoEnds (T i)
  sizes : ∀ i, (split i).Fits ((W i).card + 1) (m₂ i)
  embed : ∀ i, (split i).first ↪ Fin n
  reserve_mem : ∀ i, embed i (split i).firstRoot ∈ A i
  covers : ∀ i, W i ⊆ Finset.univ.map (embed i)
  within : ∀ i, Finset.univ.map (embed i) ⊆ W i ∪ X
  only_reserve : ∀ i, Finset.univ.map (embed i) ∩ allA = {embed i (split i).firstRoot}
  pair_disjoint : ∀ i j, i ≠ j → Disjoint (Finset.univ.map (embed i)) (Finset.univ.map (embed j))
  source_unique : ∀ i ⦃x y z : (split i).first⦄,
    (T i).Adj x.val y.val → embed i x < embed i y →
    (T i).Adj x.val z.val → embed i x < embed i z → y = z

variable {T : ∀ i, SimpleGraph (S i)} {W A : I → Finset (Fin n)}
variable {X allA : Finset (Fin n)} {m₂ : I → ℕ}

namespace InitialAssignments

variable (p : InitialAssignments T W A X allA m₂)

omit [Fintype I] in
abbrev image (i : I) : Finset (Fin n) := Finset.univ.map (p.embed i)

omit [Fintype I] in
abbrev reserve (i : I) : Fin n := p.embed i (p.split i).firstRoot

def mapped (i : I) : SimpleGraph (Fin n) :=
  ((T i).induce ((p.split i).first : Set (S i))).map (p.embed i)

def forest : SimpleGraph (Fin n) := ⨆ i, p.mapped i

def touched : Finset (Fin n) := Finset.univ.biUnion p.image

omit [Fintype I] in
theorem mem_image (i : I) (x : (p.split i).first) : p.embed i x ∈ p.image i :=
  Finset.mem_map_of_mem _ (Finset.mem_univ _)

omit [Fintype I] in
theorem endpoints {i : I} {v w : Fin n} (edge : (p.mapped i).Adj v w) : v ∈ p.image i ∧ w ∈ p.image i := by
  obtain ⟨x,y,_,rfl,rfl⟩ := (map_adj _ _ _ _).mp edge
  exact ⟨p.mem_image i x, p.mem_image i y⟩

omit [Fintype I] in
theorem adj_exists {x y : Fin n} (h : p.forest.Adj x y) :
    ∃ (i : I) (a b : (p.split i).first),
      (T i).Adj a.val b.val ∧ p.embed i a = x ∧ p.embed i b = y := by
  obtain ⟨i, hi⟩ := iSup_adj.mp h
  exact ⟨i, (map_adj _ _ _ _).mp hi⟩

omit [Fintype I] in
private theorem adj_local (i : I) (a : (p.split i).first) {y : Fin n}
    (h : p.forest.Adj (p.embed i a) y) : (p.mapped i).Adj (p.embed i a) y := by
  obtain ⟨j, hj⟩ := iSup_adj.mp h
  by_cases eq : i = j
  · subst j; exact hj
  · exact (Finset.disjoint_left.mp (p.pair_disjoint i j eq) (p.mem_image i a) (p.endpoints hj).1).elim

omit [Fintype I] in
open scoped Classical in
theorem degree_le (d : ℕ) (hd : ∀ i x, (T i).degree x ≤ d) (v : Fin n) :
    p.forest.degree v ≤ d := by
  classical
  by_cases hv : v ∈ p.forest.support
  · obtain ⟨w,h⟩ := hv
    obtain ⟨i,a,_,_,rfl,_⟩ := p.adj_exists h
    have sub : p.forest.neighborSet (p.embed i a) ⊆ (p.mapped i).neighborSet (p.embed i a) :=
      fun _ hy => p.adj_local i a hy
    have bound := Set.ncard_le_ncard sub
    rw [mapped, neighborSet_map, Set.ncard_image_of_injective _ (p.embed i).injective] at bound
    have h := Fintype.card_le_of_embedding ((Embedding.induce (G := T i) (p.split i).first).mapNeighborSet a)
    simp only [card_neighborSet_eq_degree] at h
    rw [Erdos743.degree_eq_ncard]
    exact bound.trans (by simpa only [Erdos743.degree_eq_ncard] using h.trans (hd i a.val))
  · rw [(degree_eq_zero_iff_notMem_support ..).2 hv]
    exact Nat.zero_le _

theorem adj_mem_touched {x y : Fin n} (h : p.forest.Adj x y) : x ∈ p.touched := by
  obtain ⟨i, a, b, _, rfl, _⟩ := p.adj_exists h
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, p.mem_image i a⟩

theorem touched_card : p.touched.card = ∑ i, (p.split i).first.card := by
  unfold touched
  rw [Finset.card_biUnion (fun i _ j _ h => p.pair_disjoint i j h)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_coe]

theorem touched_card_le : p.touched.card ≤ 2 * ∑ i, ((W i).card + 1) := by
  rw [p.touched_card, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (p.sizes i).first.2

omit [Fintype I] in
/-- E1: only one partial copy can touch a vertex, and within that copy a
rightward neighbor must be the source tree's parent. -/
theorem right_unique {x y z : Fin n} (hxy : p.forest.Adj x y) (hy : x < y)
    (hxz : p.forest.Adj x z) (hz : x < z) : y = z := by
  obtain ⟨i,a,b,hab,rfl,rfl⟩ := p.adj_exists hxy
  obtain ⟨x,c,hac,eq,rfl⟩ := (map_adj ..).mp (p.adj_local i a hxz)
  have same := (p.embed i).injective eq
  subst x
  exact congrArg (p.embed i) (p.source_unique i hab hy hac hz)

omit [Fintype I] in
open scoped Classical in
theorem right_card_le (x : Fin n) :
    ((Finset.univ : Finset (Fin n)).filter fun y => p.forest.Adj x y ∧ x < y).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  have hy' := (Finset.mem_filter.mp hy).2
  have hz' := (Finset.mem_filter.mp hz).2
  exact p.right_unique hy'.1 hy'.2 hz'.1 hz'.2

omit [Fintype I] in
theorem isAcyclic : p.forest.IsAcyclic :=
  isAcyclic_of_right_unique _ p.right_unique

end InitialAssignments

/-- Allocate disjoint host blocks, then map the first end of each even tree
onto its own block, with its connector at the prescribed far-right slot. -/
theorem initialAssignments_nonempty (T : ∀ i, SimpleGraph (S i))
    (ht : ∀ i, (T i).IsTree) (W A : I → Finset (Fin n)) (X allA : Finset (Fin n))
    (m₂ : I → ℕ) (hm₂ : ∀ i, 1 ≤ m₂ i)
    (hsize : ∀ i, 2 * ((W i).card + 1) + m₂ i ≤ Fintype.card (S i))
    (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hWX : ∀ i, Disjoint (W i) X)
    (hA : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hAn : ∀ i, (A i).Nonempty) (hAa : ∀ i, A i ⊆ allA)
    (haX : allA ⊆ X) (hfar : ∀ x ∉ allA, ∀ a ∈ allA, x < a)
    (hroom : ∑ i, ((W i).card + 1) ≤ (X \ allA).card) :
    Nonempty (InitialAssignments T W A X allA m₂) := by
  classical
  choose split sizes using fun i => exists_twoEnds (T i) (ht i) ((W i).card + 1) (m₂ i) (by omega) (hm₂ i) (hsize i)
  have hends (i : I) := (sizes i).first
  let need (i : I) := (split i).first.card - ((W i).card + 1)
  have hneed : ∑ i, need i ≤ (X \ allA).card := by
    apply le_trans (Finset.sum_le_sum ?_) hroom
    intro i _
    have hi := (hends i).2
    dsimp only [need]
    omega
  obtain ⟨e⟩ : Nonempty ((Σ i, Fin (need i)) ↪ (X \ allA : Finset (Fin n))) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] using hneed)
  let U (i : I) := Finset.univ.map ((Function.Embedding.sigmaMk i).trans
    (e.trans (Function.Embedding.subtype _)))
  have hU (i : I) : U i ⊆ X \ allA := by
    intro v hv
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hv
    exact (e ⟨i,x⟩).property
  have hUd {i j : I} (ne : i ≠ j) : Disjoint (U i) (U j) := by
    apply Finset.disjoint_left.mpr
    intro v hi hj
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hi
    obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hj
    exact ne (congrArg Sigma.fst (e.injective (Subtype.ext (hx.trans hy.symm))))
  have hUX (i : I) : U i ⊆ X := (hU i).trans Finset.sdiff_subset
  choose a ha using hAn
  have haa (i : I) : a i ∈ allA := hAa i (ha i)
  have haX' (i : I) : a i ∈ X := haX (haa i)
  let B (i : I) := insert (a i) (W i ∪ U i)
  have sep (i : I) : Disjoint (W i ∪ U i) allA := Finset.disjoint_union_left.mpr
    ⟨(hWX i).mono_right haX, Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp (hU i hx)).2⟩
  have fresh (i j : I) : a i ∉ W j ∪ U j := fun hx => Finset.disjoint_left.mp (sep j) hx (haa i)
  have hBonly (i : I) : B i ∩ allA = {a i} := by
    simp [B, Finset.insert_inter_of_mem (haa i), Finset.disjoint_iff_inter_eq_empty.mp (sep i)]
  have hBcard (i : I) : (B i).card = Fintype.card ((split i).first : Set (S i)) := by
    change (insert (a i) (W i ∪ U i)).card = _
    rw [Finset.card_insert_of_notMem (fresh i i), Finset.card_union_of_disjoint ((hWX i).mono_right (hUX i)),
      Finset.card_map, Finset.card_univ, Fintype.card_fin,
      show Fintype.card ((split i).first : Set (S i)) = (split i).first.card from Fintype.card_coe _]
    have hi := (hends i).1
    dsimp only [need]
    omega
  have hcopies (i : I) :
      ∃ f : (split i).first ↪ Fin n, Finset.univ.map f = B i ∧
        f (split i).firstRoot = a i ∧
        ∀ ⦃x y z⦄, (T i).Adj x.val y.val → f x < f y →
          (T i).Adj x.val z.val → f x < f z → y = z := by
    obtain ⟨f, top, one⟩ := decreasing_tree_copy _ (split i).firstTree
      (split i).firstRoot (B i) (hBcard i)
    refine ⟨f.asEmbedding, ?_, ?_, one⟩
    · apply Finset.coe_injective
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact f.asEmbedding_range
    · have hmem := (f (split i).firstRoot).property
      have hlt := top ⟨a i, Finset.mem_insert_self _ _⟩
      rcases Finset.mem_insert.mp hmem with he | hm
      · exact he
      · have hnot := Finset.disjoint_left.mp (sep i) hm
        exact (not_lt_of_ge hlt (hfar _ hnot _ (haa i))).elim
  choose f hf hroot ho using hcopies
  refine ⟨{
    split := split
    sizes := sizes
    embed := f
    reserve_mem := fun i => by rw [hroot]; exact ha i
    covers := ?_
    within := ?_
    only_reserve := fun i => by rw [hf, hroot]; exact hBonly i
    pair_disjoint := ?_
    source_unique := ho }⟩
  · intro i
    rw [hf]
    exact fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
  · intro i
    rw [hf]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_union_right _ (haX' i)
    · exact (Finset.mem_union.mp hx).elim (Finset.mem_union_left _)
        (fun hu => Finset.mem_union_right _ (hUX i hu))
  · intro i j hij
    rw [hf, hf]
    have hn : a i ≠ a j := fun eq => Finset.disjoint_left.mp (hA i j hij) (ha i) (eq.symm ▸ ha j)
    have cross (i j : I) := (hWX i).mono_right (hUX j)
    change Disjoint (insert (a i) (W i ∪ U i)) (insert (a j) (W j ∪ U j))
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    refine ⟨fun h => (Finset.mem_insert.mp h).elim hn (fresh i j), fresh j i, ?_⟩
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr ⟨hW i j hij,cross i j⟩,
      Finset.disjoint_union_right.mpr ⟨(cross j i).symm,hUd hij⟩⟩

end Families

end Erdos743.OrderedInitial

/- Step I on the even path ranks, with all host sets taken from the ordered layout. -/

namespace Erdos743.InitialRanked

open OrderedH1 OrderedLayout SimpleGraph
open scoped Classical BigOperators

variable {m h : ℕ} {S : Finset (Fin m)}

abbrev even (hp : (Finset.univ \ S).card = 2*h+1) (i : Fin h) : Fin (Finset.univ \ S).card :=
  ⟨2*i.val+1, by have := i.isLt; omega⟩

abbrev next (hp : (Finset.univ \ S).card = 2*h+1) (i : Fin h) : Fin (Finset.univ \ S).card :=
  ⟨2*i.val+2, by have := i.isLt; omega⟩

noncomputable def kind (n : ℕ) (S : Finset (Fin m)) (i : Fin (Finset.univ \ S).card) := n-(pathRank S i).val

noncomputable def block (n : ℕ) (S : Finset (Fin m)) (hp : (Finset.univ \ S).card = 2*h+1)
    (i : Fin h) := future n S (even hp i) \ future n S (next hp i)

lemma blocks_disjoint (n : ℕ) (hp : (Finset.univ \ S).card = 2*h+1) {i j : Fin h} (ne : i ≠ j) :
    Disjoint (block n S hp i) (block n S hp j) := by
  have aux {a b : Fin h} (lt : a < b) : Disjoint (block n S hp a) (block n S hp b) := by
    have order : next hp a ≤ even hp b := by change 2*a.val+2 ≤ 2*b.val+1; have : a.val < b.val := lt; omega
    exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (future_anti S order (Finset.mem_sdiff.mp hy).1)
  exact (lt_or_gt_of_ne ne).elim aux (fun lt => (aux lt).symm)

lemma block_inside (n : ℕ) (hp : (Finset.univ \ S).card = 2*h+1) (i : Fin h) :
    block n S hp i ⊆ band n 0 S.card := by
  intro v hv; exact mem_band.mpr ⟨Nat.zero_le _, (mem_band.mp (Finset.mem_sdiff.mp hv).1).2⟩

lemma sum_blocks_le {n : ℕ} (hp : (Finset.univ \ S).card = 2*h+1) (hn : S.card ≤ n) :
    ∑ i : Fin h, (block n S hp i).card ≤ S.card := by
  have ds : ((Finset.univ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint (block n S hp) :=
    fun _ _ _ _ ne => blocks_disjoint n hp ne
  rw [← Finset.card_biUnion ds]
  have inside : Finset.univ.biUnion (block n S hp) ⊆ band n 0 S.card := by
    intro x hx; obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx; exact block_inside n hp i hi
  exact (Finset.card_le_card inside).trans_eq (by rw [card_band _ _ hn, Nat.sub_zero])

abbrev Seed (n : ℕ) (S : Finset (Fin m)) (hp : (Finset.univ \ S).card = 2*h+1)
    (T : (i : Fin (Finset.univ \ S).card) → SimpleGraph (Fin (kind n S i))) :=
  OrderedInitial.InitialAssignments (fun i : Fin h => T (even hp i)) (block n S hp)
    (fun i => slots n _ (even hp i)) (outside n S) (allSlots n (Finset.univ \ S).card)
    (fun _ => 2*(Finset.univ \ S).card)

lemma seed_nonempty {n : ℕ} (S : Finset (Fin m)) (hp : (Finset.univ \ S).card = 2*h+1)
    (hs : S.card = 2*h+1) (hm : m = 2*(2*h+1)) (room : 200*(2*h+1) ≤ n)
    (T : (i : Fin (Finset.univ \ S).card) → SimpleGraph (Fin (kind n S i)))
    (tree : ∀ i, (T i).IsTree) : Nonempty (Seed n S hp T) := by
  let s := (Finset.univ \ S).card
  have ec : s = 2*h+1 := hp
  have fit : 20*s ≤ n := by omega
  have sa : S.card ≤ n := by omega
  have ax : allSlots n s ⊆ outside n S := by
    intro x hx; obtain ⟨lo,hi⟩ := mem_band.mp hx; exact mem_band.mpr ⟨by omega,hi⟩
  have aSize : (allSlots n s).card = 20*s := by rw [allSlots, card_band _ _ le_rfl]; omega
  apply OrderedInitial.initialAssignments_nonempty (ht := fun i => tree (even hp i))
  · intro i; change 1 ≤ 2*s; omega
  · intro i
    have b := (Finset.card_le_card (block_inside n hp i)).trans_eq (card_band 0 S.card sa)
    have k := (pathRank S (even hp i)).isLt
    rw [Fintype.card_fin]
    change 2*((block n S hp i).card+1)+2*s ≤ kind n S (even hp i)
    dsimp [kind]; omega
  · intro i j ne; exact blocks_disjoint n hp ne
  · intro i; apply Finset.disjoint_left.mpr; intro x hi hx
    exact (not_lt_of_ge (mem_band.mp hx).1) (mem_band.mp (block_inside n hp i hi)).2
  · intro i j ne; apply slots_disjoint; intro eq; apply ne; apply Fin.ext
    have same := congrArg Fin.val eq; change 2*i.val+1 = 2*j.val+1 at same; omega
  · intro i; apply Finset.card_pos.mp; rw [slots_card fit]; decide
  · intro i; rw [← slots_union fit]; exact Finset.subset_biUnion_of_mem (slots n s) (Finset.mem_univ (even hp i))
  · exact ax
  · intro x hx a ha; have aLo := (mem_band.mp ha).1
    have xLo : x.val < n-20*s := by by_contra! lo; exact hx (mem_band.mpr ⟨lo,x.isLt⟩)
    exact (show x.val < a.val from lt_of_lt_of_le xLo aLo)
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_one,
      Finset.card_sdiff_of_subset ax, aSize, outside, card_band _ _ le_rfl]
    have total := sum_blocks_le hp sa; omega

end Erdos743.InitialRanked

namespace Largest743.OrderedStage

open scoped Classical

variable {n : ℕ}

/-- Glue two injections on their union when their source and image overlaps agree. -/
theorem patchUnion {U V : Type*} {A B : Set U} (f : A ↪ V) (g : B ↪ V)
    (cross : ∀ a b, f a = g b ↔ a.val = b.val) :
    ∃ m : (A ∪ B : Set U) ↪ V, (∀ a, m ⟨a.val, Or.inl a.property⟩ = f a) ∧
      ∀ b, m ⟨b.val, Or.inr b.property⟩ = g b := by
  classical
  let m (x : (A ∪ B : Set U)) := if h : x.val ∈ A then f ⟨_,h⟩ else g ⟨_,x.property.resolve_left h⟩
  have left (a : A) : m ⟨a.val,Or.inl a.property⟩ = f a := dif_pos a.property
  have right (b : B) : m ⟨b.val,Or.inr b.property⟩ = g b := by
    by_cases h : b.val ∈ A
    · exact (left ⟨_,h⟩).trans ((cross _ _).mpr rfl)
    · exact dif_neg h
  refine ⟨⟨m, ?_⟩, left, right⟩
  intro x y eq
  apply Subtype.ext
  rcases x.property with h | h <;> rcases y.property with k | k
  · exact congrArg (fun a : A => a.val) (f.injective ((left ⟨_,h⟩).symm.trans (eq.trans (left ⟨_,k⟩))))
  · exact (cross _ _).mp ((left ⟨_,h⟩).symm.trans (eq.trans (right ⟨_,k⟩)))
  · exact ((cross _ _).mp ((left ⟨_,k⟩).symm.trans (eq.symm.trans (right ⟨_,h⟩)))).symm
  · exact congrArg (fun b : B => b.val) (g.injective ((right ⟨_,h⟩).symm.trans (eq.trans (right ⟨_,k⟩))))

/-- Glue injections of two overlapping vertex pieces. The cross-image condition
says that an image collision can occur only at the same source vertex; it covers
both one connector and two connectors, including two equal connector labels. -/
theorem glueVertexAssignments {V : Type*} [DecidableEq V]
    (A B : Finset V) (hcover : ∀ x : V, x ∈ A ∨ x ∈ B)
    (fA : A ↪ Fin n) (fB : B ↪ Fin n)
    (hagree : ∀ a : A, ∀ b : B, (a : V) = b → fA a = fB b)
    (hcross : ∀ a : A, ∀ b : B, fA a = fB b → (a : V) = b) :
    ∃ f : V ↪ Fin n,
      (∀ x, ∀ hx : x ∈ A, f x = fA ⟨x, hx⟩) ∧
      (∀ x, ∀ hx : x ∈ B, f x = fB ⟨x, hx⟩) := by
  obtain ⟨F, ha, hb⟩ := patchUnion (A := (A : Set V)) (B := (B : Set V)) fA fB
    (fun a b => ⟨hcross a b, hagree a b⟩)
  let j : V ↪ (↑A ∪ ↑B : Set V) := ⟨fun x => ⟨x,hcover x⟩, fun _ _ eq => congrArg Subtype.val eq⟩
  exact ⟨j.trans F, fun x h => ha ⟨x,h⟩, fun x h => hb ⟨x,h⟩⟩

theorem rightDegree_sup_add (G H : SimpleGraph (Fin n)) (v : Fin n) :
    rightDegree (G ⊔ H) v ≤ rightDegree G v + rightDegree H v := by
  have eq : rightNeighbors (G ⊔ H) v = rightNeighbors G v ∪ rightNeighbors H v := by
    ext; simp [SimpleGraph.sup_adj, or_and_right]
  exact (congrArg Finset.card eq).le.trans (Finset.card_union_le ..)

theorem rightDegree_mono (G H : SimpleGraph (Fin n)) (v : Fin n) (h : G ≤ H) :
    rightDegree G v ≤ rightDegree H v := by
  classical
  apply Finset.card_le_card
  intro w hw
  rw [mem_rightNeighbors] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

theorem rightDegree_eq_zero {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}
    (h : ∀ w, ¬ G.Adj v w) : rightDegree G v = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => h w (mem_rightNeighbors.mp hw).1)

/-- The explicit source-to-host injection, target image, and mapped tree for a
single path-like tree in the ordered sequence. -/
structure TreeAssignment (k : ℕ) (T : SimpleGraph (Fin k)) where
  image : Finset (Fin n)
  embed : Fin k ↪ Fin n
  mapped : SimpleGraph (Fin n)
  mapped_eq : mapped = T.map embed
  image_eq : image = Finset.univ.image embed

/-- Greedy coloring in the vertex order, using only the number of rightward
neighbors. This is the coloring step used after the stage-degree count. -/
theorem exists_rightGreedyColoring (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ)
    (hdeg : ∀ v ∈ S, (S ∩ rightNeighbors G v).card ≤ d) :
    ∃ c : Fin n → Fin (d+1), ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp⟩
    let v := S.min' hne
    have hv : v ∈ S := S.min'_mem hne
    let R := S.erase v
    have hsub : R ⊆ S := Finset.erase_subset ..
    obtain ⟨c, hc⟩ := ih R (Finset.erase_ssubset hv) fun w hw =>
      (Finset.card_le_card fun x hx => Finset.mem_inter.mpr
        ⟨hsub (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩).trans
        (hdeg w (hsub hw))
    let used := (S ∩ rightNeighbors G v).image c
    have hu : used.card < (Finset.univ : Finset (Fin (d+1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans (hdeg v hv))
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
    have hnew (w : Fin n) (hw : w ∈ R) (he : G.Adj v w) : a ≠ c w := by
      have hlt : v < w := lt_of_le_of_ne (S.min'_le w (hsub hw))
        (Finset.mem_erase.mp hw).1.symm
      exact fun h => ha (Finset.mem_image.mpr ⟨w, Finset.mem_inter.mpr
        ⟨hsub hw, mem_rightNeighbors.mpr ⟨he, hlt⟩⟩, h.symm⟩)
    refine ⟨Function.update c v a, ?_⟩
    intro x hx y hy he
    by_cases ex : x = v
    · subst x
      have ey := he.ne.symm
      simpa [Function.update_of_ne ey] using hnew y (Finset.mem_erase.mpr ⟨ey, hy⟩) he
    by_cases ey : y = v
    · subst y
      simpa [Function.update_of_ne ex] using
        (hnew x (Finset.mem_erase.mpr ⟨ex, hx⟩) he.symm).symm
    simpa [Function.update_of_ne ex, Function.update_of_ne ey] using
      hc x (Finset.mem_erase.mpr ⟨ex, hx⟩) y (Finset.mem_erase.mpr ⟨ey, hy⟩) he

end Largest743.OrderedStage

namespace Erdos743.OrderedGoodStep

open Finset SimpleGraph Largest743.OrderedStage
open scoped Classical

variable {n k : ℕ}

/-- A right-weight bound on an ordered vertex set yields the clique colouring
needed by Sections 4.2 and 4.7. -/
theorem exists_rightWeight_coloring (G : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (i : ℕ)
    (hweight : ∀ v ∈ W, rightDegree G v ≤ i) :
    ∃ c : Fin n → Fin (i + 1),
      ∀ v ∈ W, ∀ w ∈ W, G.Adj v w → c v ≠ c w := by
  apply exists_rightGreedyColoring G W i
  intro v hv
  exact (Finset.card_le_card Finset.inter_subset_right).trans (hweight v hv)

/-- Number of neighbours in a fixed vertex set; this is the degree statistic in
F6. -/
noncomputable def crossDegree (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (v : Fin n) : ℕ := by
  letI : DecidableRel G.Adj := Classical.decRel G.Adj
  exact (G.neighborFinset v ∩ X).card

/-- Every neighbor outside the counted set belongs to the other part. -/
theorem degree_le_cross_add (K : SimpleGraph (Fin n)) (W X : Finset (Fin n))
    (hWX : W ∪ X = Finset.univ) (v : Fin n) : K.degree v ≤ crossDegree K X v + W.card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  apply (Finset.card_le_card (t := (K.neighborFinset v ∩ X) ∪ W) ?_).trans (Finset.card_union_le ..)
  intro y hy
  have h := Finset.mem_union.mp (hWX ▸ Finset.mem_univ y)
  simpa only [Finset.mem_union, Finset.mem_inter, hy, true_and, or_comm] using h

/-- Degree into any target set is bounded by the total graph degree. -/
theorem crossDegree_le_degree (G : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (v : Fin n) : crossDegree G X v ≤ G.degree v := by
  classical
  unfold crossDegree
  calc
    (G.neighborFinset v ∩ X).card ≤ (G.neighborFinset v).card :=
      Finset.card_le_card Finset.inter_subset_left
    _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v

/-- Cross-degree is subadditive under graph union. -/
theorem crossDegree_sup_add (G H : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) :
    crossDegree (G ⊔ H) X v ≤ crossDegree G X v + crossDegree H X v := by
  classical
  unfold crossDegree
  rw [neighborFinset_sup, Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

theorem crossDegree_mono {G H : SimpleGraph (Fin n)} (h : G ≤ H)
    (X : Finset (Fin n)) (v : Fin n) : crossDegree G X v ≤ crossDegree H X v := by
  classical
  unfold crossDegree
  exact card_le_card (Finset.inter_subset_inter (by simpa only [← coe_subset, coe_neighborFinset] using neighborSet_mono h v) (by rfl))

/-- One host class in the greedy coloring of the old-edge graph. -/
def coloredHost {q : ℕ} (W : Finset (Fin n)) (c : Fin n → Fin q)
    (j : Fin q) : Finset (Fin n) :=
  W.filter fun v => c v = j

theorem coloredHost_independent {q : ℕ} (H : SimpleGraph (Fin n))
    (W : Finset (Fin n)) (c : Fin n → Fin q)
    (hcolor : ∀ v ∈ W, ∀ w ∈ W, H.Adj v w → c v ≠ c w)
    (j : Fin q) :
    ∀ v ∈ coloredHost W c j, ∀ w ∈ coloredHost W c j, ¬ H.Adj v w := by
  intro v hv w hw hadj
  have heq : c v = c w :=
    (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
  exact hcolor v (Finset.mem_filter.mp hv).1 w (Finset.mem_filter.mp hw).1 hadj heq

end Erdos743.OrderedGoodStep

/- Convert the completed ordered path copies into a full ranked packing. -/

namespace Erdos743.GoodTerminal

open Finset SimpleGraph OrderedLayout InitialRanked StarCompletion
open OrderedH1 (pathRank starRank)
open Largest743.OrderedStage (rightDegree rightNeighbors mem_rightNeighbors)
open OrderedGoodStep (crossDegree)
open scoped Classical

variable {n r h : ℕ} {S : Finset (Fin r)}

/-- A path-like tree is before a star precisely when its path index is inside
that star's sorted prefix. -/
theorem prefix_lt_iff (i : Fin S.card) (j : PathIndex S) :
    j.val < prefixCount S i ↔ pathRank S j < starRank S i := by
  have h := OrderedH1.rank_lt_iff (univ \ S) j (starRank S i)
  rw [OrderedH1.prefix_count] at h
  exact h.symm

/-- When a completed copy uses only seed edges at a vertex, its right degree
there inherits the seed's bound. -/
theorem terminal_right_le (hp : (univ \ S).card = 2*h+1)
    {T : (i : PathIndex S) → SimpleGraph (Fin (kind n S i))}
    (p : Seed n S hp T) (G : SimpleGraph (Fin n)) (v : Fin n)
    (hlocal : ∀ w, G.Adj v w → p.forest.Adj v w) :
    rightDegree G v ≤ 1 := by
  have hsub : rightNeighbors G v ⊆ rightNeighbors p.forest v := by
    intro w hw
    obtain ⟨he, hl⟩ := mem_rightNeighbors.mp hw
    exact mem_rightNeighbors.mpr ⟨hlocal w he, hl⟩
  exact (card_le_card hsub).trans (p.right_card_le v)

/-- The missing neighbours from the cross-degree count lie at earlier center
labels, and there are at most as many as the number of star ranks. -/
theorem degree_le_crossDegree_add (G : SimpleGraph (Fin n)) (hn : S.card ≤ n) (v : Fin n) :
    G.degree v ≤ crossDegree G (outside n S) v + S.card := by
  have cover : band n 0 S.card ∪ outside n S = univ := by ext x; simp [band, outside]; omega
  simpa only [card_band _ _ hn, Nat.sub_zero] using OrderedGoodStep.degree_le_cross_add G _ _ cover v

end Erdos743.GoodTerminal

/- The first ordered tree embedding, avoiding the sparse initial forest. -/

namespace Erdos743.HostDegreeBudget

open SimpleGraph
open scoped Classical

/-- Mapping a graph along an injection preserves degrees at image vertices. -/
theorem degree_at_image {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) (e : U ↪ V) (u : U) : (T.map e).degree (e u) = T.degree u := by
  simp only [degree_eq_ncard, neighborSet_map, Set.ncard_image_of_injective _ e.injective]

theorem mapped_degree_le {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) (e : U ↪ V) (b : ℕ) (hb : ∀ u, T.degree u ≤ b) (x : V) :
    (T.map e).degree x ≤ b := by
  classical
  by_cases hx : x ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hx
    simpa only [degree_at_image] using hb u
  · have hz : (T.map e).degree x = 0 := (degree_eq_zero_iff_notMem_support ..).2 fun h => by
      rw [support_map] at h
      exact hx (Set.image_subset_range _ _ h)
    omega
end Erdos743.HostDegreeBudget

namespace Erdos743.OrderedFirst

open Finset SimpleGraph Largest743.OrderedStage
open scoped Classical

variable {n k : ℕ}

/-- Both parts of the restriction of a two-colouring are independent. -/
private theorem colour_parts {C : Type*} [DecidableEq C] (G : SimpleGraph C)
    (c : G.Coloring (Fin 2)) (P : Finset C) : ∃ B ⊆ P,
    (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧ (∀ x ∈ P \ B, ∀ y ∈ P \ B, ¬ G.Adj x y) := by
  let B := P.filter fun x => c x = 0
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · intro x hx y hy h
    exact c.valid h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  · intro x hx y hy h
    have nz (z) (hz : z ∈ P \ B) : c z ≠ 0 := fun eq =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,eq⟩)
    have hx := nz x hx
    have hy := nz y hy
    exact c.valid h (by omega)

private theorem two_clique_partition (H : SimpleGraph (Fin n)) (hH : H.IsAcyclic)
    (P S : Finset (Fin n)) (hs : ∀ ⦃x y⦄, H.Adj x y → x ∈ S)
    (l r : ℕ) (hP : P.card = l + r) (hl : S.card ≤ l) (hr : S.card ≤ r) :
    ∃ L R : Finset (Fin n), L ∪ R = P ∧ Disjoint L R ∧ L.card = l ∧ R.card = r ∧
      (∀ x ∈ L, ∀ y ∈ L, ¬ H.Adj x y) ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y) := by
  classical
  obtain ⟨B,hB,ind,rest⟩ := colour_parts H hH.coloringTwo (P ∩ S)
  let F := (P ∩ S) \ B
  have hBl := (card_le_card (hB.trans inter_subset_right)).trans hl
  have hFP : F ⊆ P := sdiff_subset.trans inter_subset_left
  have hFr : F.card ≤ r := (card_le_card (sdiff_subset.trans inter_subset_right : F ⊆ S)).trans hr
  have big : l ≤ (P \ F).card := by have := card_sdiff_add_card_eq_card hFP; omega
  obtain ⟨L,hBL,hLP,cardL⟩ := exists_subsuperset_card_eq
    (fun x h => mem_sdiff.mpr ⟨(hB.trans inter_subset_left) h, fun hx => (mem_sdiff.mp hx).2 h⟩) hBl big
  refine ⟨L,P \ L,union_sdiff_of_subset (hLP.trans sdiff_subset),disjoint_sdiff,cardL,?_,?_,?_⟩
  · rw [card_sdiff_of_subset (hLP.trans sdiff_subset),hP,cardL]; omega
  · intro x hx y hy h
    have keep (z) (hz : z ∈ L) (hit : z ∈ S) : z ∈ B := by
      by_contra hn
      obtain ⟨hp,hn'⟩ := mem_sdiff.mp (hLP hz)
      exact hn' (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp,hit⟩,hn⟩)
    exact ind x (keep x hx (hs h)) y (keep y hy (hs h.symm)) h
  · intro x hx y hy h
    have keep (z) (hz : z ∈ P \ L) (hit : z ∈ S) : z ∈ F :=
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_sdiff.mp hz).1,hit⟩,fun e => (mem_sdiff.mp hz).2 (hBL e)⟩
    exact rest x (keep x hx (hs h)) y (keep y hy (hs h.symm)) h

private theorem independent_subset {C : Type*} [DecidableEq C]
    (T : SimpleGraph C) (hT : T.IsAcyclic) (K : Finset C) (b : ℕ)
    (hb : 2*b ≤ K.card) : ∃ Z ⊆ K, Z.card = b ∧ ∀ x ∈ Z, ∀ y ∈ Z, ¬ T.Adj x y := by
  obtain ⟨B,sub,ind,ind'⟩ := colour_parts T hT.coloringTwo K
  have pick (P : Finset C) (hP : P ⊆ K) (hi : ∀ x ∈ P, ∀ y ∈ P, ¬ T.Adj x y) (room : b ≤ P.card) :
      ∃ Z ⊆ K, Z.card = b ∧ ∀ x ∈ Z, ∀ y ∈ Z, ¬ T.Adj x y := by
    obtain ⟨Z,sz,hz⟩ := exists_subset_card_eq room
    exact ⟨Z,sz.trans hP,hz,fun x hx y hy => hi x (sz hx) y (sz hy)⟩
  by_cases h : b ≤ B.card
  · exact pick B sub ind h
  · have := card_sdiff_add_card_eq_card sub
    exact pick (K \ B) sdiff_subset ind' (by omega)

/-- Extend a finite label prescription while fixing the reserved labels. -/
private theorem relabel_avoiding {ι α : Type*} [Finite ι] (keep : α → Prop) (f g : ι ↪ α)
    (hf : ∀ i, ¬ keep (f i)) (hg : ∀ i, ¬ keep (g i)) :
    ∃ σ : Equiv.Perm α, (∀ a, keep a → σ a = a) ∧
      (∀ a, keep (σ a) ↔ keep a) ∧ ∀ i, σ (f i) = g i := by
  classical
  let p : Set α := {a | ¬ keep a}
  let F := f.codRestrict p hf
  let G := g.codRestrict p hg
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair F G F.injective G.injective
  refine ⟨Equiv.Perm.ofSubtype τ, fun a ha => Equiv.Perm.ofSubtype_apply_of_not_mem τ (not_not_intro ha),
    fun a => not_iff_not.mp (Equiv.Perm.ofSubtype_apply_mem_iff_mem τ a), fun i => ?_⟩
  exact (Equiv.Perm.ofSubtype_apply_of_mem τ (hf i)).trans (congrArg Subtype.val (hτ i))

private theorem prescribed_end {C : Type*} [Fintype C] [DecidableEq C]
    {Q W A : Finset (Fin n)} {Z : Finset C} {t : C} (e : C ≃ Q) (b : Z ≃ (Q ∩ A : Finset (Fin n)))
    (a : Q) (ht : t ∉ Z) (htW : (e t : Fin n) ∉ W)
    (hZ : ∀ z : Z, (e z : Fin n) ∉ W) (haW : (a : Fin n) ∉ W) (haA : (a : Fin n) ∉ A)
    (hWA : Disjoint W A) :
    ∃ f : C ≃ Q, (f t : Fin n) = a ∧
      (∀ x, (e x : Fin n) ∈ W → f x = e x) ∧
      (∀ x, (f x : Fin n) ∈ W ↔ (e x : Fin n) ∈ W) ∧
      ∀ x, (f x : Fin n) ∈ A ↔ x ∈ Z := by
  let F₀ : Z ↪ Q := (Function.Embedding.subtype _).trans e.toEmbedding
  let G₀ : Z ↪ Q := b.asEmbedding.codRestrict (Q : Set (Fin n)) fun z => (mem_inter.mp (b z).property).1
  let F := F₀.optionElim (e t) (fun ⟨z, h⟩ => ht (show t ∈ Z from e.injective h ▸ z.property))
  let G := G₀.optionElim a (fun ⟨z, h⟩ => haA (congrArg Subtype.val h ▸ (mem_inter.mp (b z).property).2))
  obtain ⟨σ, hfix, hkeep, hmatch⟩ := relabel_avoiding (fun q : Q => q.val ∈ W) F G
    (fun o => o.casesOn htW hZ) (fun o => o.casesOn haW fun z hw => disjoint_left.mp hWA hw (mem_inter.mp (b z).property).2)
  let f := e.trans σ
  have fz (z : Z) : (f z : Fin n) = b z := congrArg Subtype.val (hmatch (some z))
  refine ⟨f, congrArg Subtype.val (hmatch none), fun x => hfix (e x), fun x => hkeep (e x), fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨z, hz⟩ := b.surjective ⟨f x, mem_inter.mpr ⟨(f x).property,hx⟩⟩
    exact f.injective (Subtype.ext ((fz z).trans (congrArg Subtype.val hz))) ▸ z.property
  · intro hx
    rw [fz ⟨x,hx⟩]
    exact (mem_inter.mp (b ⟨x,hx⟩).property).2

private abbrev RightUnique {C : Type*} (T : SimpleGraph C) (f : C → Fin n) (W : Finset (Fin n)) :=
  ∀ ⦃x y z⦄, f x ∈ W → T.Adj x y → T.Adj x z → f x < f y → f x < f z → y = z

private theorem place_end {C : Type*} [Fintype C] [DecidableEq C]
    (T : SimpleGraph C) (hT : T.IsTree) (t : C) (U W A : Finset (Fin n)) (a : Fin n)
    (haU : a ∉ U) (haW : a ∉ W) (haA : a ∉ A) (hWA : Disjoint W A)
    (leftmost : ∀ x ∈ W, ∀ y ∉ W, x < y)
    (hcard : U.card + 1 = Fintype.card C)
    (hroom : 2*W.card + 2*A.card + 1 ≤ Fintype.card C) :
    ∃ f : C ≃ (insert a U : Finset (Fin n)), (f t : Fin n) = a ∧
      RightUnique T f.asEmbedding W ∧
      (∀ ⦃x y : C⦄, (f x : Fin n) ∈ A → (f y : Fin n) ∈ W ∨ (f y : Fin n) ∈ A → ¬ T.Adj x y) := by
  classical
  let Q := insert a U
  obtain ⟨e, top, single⟩ := OrderedInitial.decreasing_tree_copy T hT t Q (by simpa [Q,card_insert_of_notMem haU])
  let Y := univ.filter fun x => (e x : Fin n) ∈ W
  have memY (x : C) : x ∈ Y ↔ (e x : Fin n) ∈ W := by simp [Y]
  have hY : Y.card ≤ W.card :=
    card_le_card_of_injOn e.asEmbedding (fun x hx => (memY x).mp hx) e.asEmbedding.injective.injOn
  let aq : Q := ⟨a, mem_insert_self _ _⟩
  have htY : t ∉ Y := fun h => (not_lt_of_ge (top aq)) (leftmost _ ((memY t).mp h) a haW)
  have earlier {x y : C} (hx : x ∈ Y) (hy : y ∉ Y) : e x < e y :=
    leftmost _ ((memY x).mp hx) _ (fun h => hy ((memY y).mpr h))
  let outside (x : C) := T.neighborFinset x \ Y
  let N := Y.biUnion outside
  have hN : N.card ≤ Y.card := by
    rw [← Nat.mul_one Y.card]
    apply card_biUnion_le_card_mul
    intro x hx
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨hy, ny⟩ := mem_sdiff.mp hy
    obtain ⟨hz, nz⟩ := mem_sdiff.mp hz
    exact single ((mem_neighborFinset T x y).mp hy) (earlier hx ny)
      ((mem_neighborFinset T x z).mp hz) (earlier hx nz)
  let K := univ \ insert t (Y ∪ N)
  have hAA : (Q ∩ A).card ≤ A.card := card_le_card inter_subset_right
  have hK : 2*(Q ∩ A).card ≤ K.card := by
    have h := card_sdiff_add_card_eq_card (subset_univ (insert t (Y ∪ N)))
    rw [card_univ] at h
    change K.card + _ = _ at h
    have := card_insert_le (a := t) (s := Y ∪ N)
    have := card_union_le Y N
    omega
  obtain ⟨Z, sub, cardZ, ind⟩ := independent_subset T hT.isAcyclic K _ hK
  have clean {x : C} (hx : x ∈ Z) : x ≠ t ∧ x ∉ Y ∧ x ∉ N := by
    simpa only [mem_insert, mem_union, not_or] using (mem_sdiff.mp (sub hx)).2
  obtain ⟨f, ft, fy, fw, fa⟩ := prescribed_end e (Z := Z) (W := W) (A := A)
    (Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using cardZ)) aq (fun h => (clean h).1 rfl)
    (mt (memY t).mpr htY) (fun z => mt (memY z).mpr (clean z.property).2.1) haW haA hWA
  have fY (x : C) : (f x : Fin n) ∈ W ↔ x ∈ Y := (fw x).trans (memY x).symm
  have prior {x y : C} (hx : (f x : Fin n) ∈ W) (h : (f x : Fin n) < f y) : e x < e y := by
    change (e x : Fin n) < e y
    by_cases hy : y ∈ Y
    · simpa only [fy x ((fw x).mp hx), fy y ((memY y).mp hy)] using h
    · exact earlier ((fY x).mp hx) hy
  refine ⟨f, ft, fun x y z h xy xz hy hz => single xy (prior h hy) xz (prior h hz), ?_⟩
  intro x y hx hy adj
  have zx := (fa x).mp hx
  rcases hy with hy | hy
  · exact (clean zx).2.2 (mem_biUnion.mpr ⟨y, (fY y).mp hy,
      mem_sdiff.mpr ⟨(mem_neighborFinset T y x).mpr adj.symm, (clean zx).2.1⟩⟩)
  · exact ind x zx y ((fa y).mp hy) adj

theorem exists_first_of_tree (T : SimpleGraph (Fin k)) (hT : T.IsTree)
    (H : SimpleGraph (Fin n)) (hH : H.IsAcyclic)
    (S Allowed W A : Finset (Fin n)) (a : Fin n)
    (hS : ∀ ⦃x y⦄, H.Adj x y → x ∈ S)
    (hsize : Allowed.card = k) (ha : a ∈ Allowed) (haW : a ∉ W) (haA : a ∉ A)
    (haH : ∀ y, ¬ H.Adj a y) (hWA : Disjoint W A) (leftmost : ∀ x ∈ W, ∀ y ∉ W, x < y)
    (dH dT : ℕ) (hdegH : ∀ v, H.degree v ≤ dH) (hdegT : ∀ x, T.degree x ≤ dT)
    (hroom : 3 * max (S.card + 1) (2*W.card + 2*A.card + 1) ≤ k) :
    ∃ s : TreeAssignment (n := n) k T, s.image = Allowed ∧ Disjoint s.mapped H ∧
      (∀ v ∈ W, rightDegree s.mapped v ≤ 1) ∧
      (∀ v, (H ⊔ s.mapped).degree v ≤ dH + dT) ∧
      (∀ x ∈ A, ∀ y, y ∈ W ∨ y ∈ A → ¬ s.mapped.Adj x y) := by
  classical
  let m := max (S.card + 1) (2*W.card + 2*A.card + 1)
  have hmS : S.card + 1 ≤ m := le_max_left _ _
  have hmA : 2*W.card + 2*A.card + 1 ≤ m := le_max_right _ _
  change 3*m ≤ k at hroom
  obtain ⟨b⟩ := hT.connected.nonempty
  obtain ⟨t, L, R, _, hLl, hLr, treeL, treeR, cover, inter, hedge⟩ :=
    TreePieces.two_subtree_separator T hT b m (by omega) (by simpa using (show m < k by omega))
  lift L to Finset (Fin k) using L.toFinite
  lift R to Finset (Fin k) using R.toFinite
  simp only [Set.ncard_coe_finset] at hLl hLr
  have cover' : L ∪ R = univ := by exact_mod_cast cover
  have inter' : L ∩ R = {t} := by exact_mod_cast inter
  have ht := mem_inter.mp (inter'.symm ▸ mem_singleton_self t)
  have sum := card_union_add_card_inter L R
  rw [cover', inter', card_univ, card_singleton, Fintype.card_fin] at sum
  have hsplit : (Allowed.erase a).card = (L.card - 1) + (R.card - 1) := by
    rw [card_erase_of_mem ha, hsize]
    omega
  obtain ⟨U, V, hUV, hdUV, hU, hV, hu, hv⟩ := two_clique_partition H hH
    (Allowed.erase a) S hS (L.card - 1) (R.card - 1) hsplit (by omega) (by omega)
  have hUP : U ⊆ Allowed.erase a := hUV ▸ subset_union_left
  have hVP : V ⊆ Allowed.erase a := hUV ▸ subset_union_right
  have place (D : Finset (Fin k)) (P : Finset (Fin n)) (ht : t ∈ D)
      (conn : (T.induce (D : Set (Fin k))).Connected)
      (hP : P.card = D.card - 1) (hP' : P ⊆ Allowed.erase a) (size : m ≤ D.card) := by
    have cardD : Fintype.card (D : Set (Fin k)) = D.card := Fintype.card_coe D
    exact place_end (T.induce (D : Set (Fin k))) ⟨conn, hT.isAcyclic.induce _⟩ ⟨t, ht⟩ P W A a
      (fun h => notMem_erase a _ (hP' h)) haW haA hWA leftmost
      (by rw [cardD]; omega) (by rw [cardD]; omega)
  obtain ⟨eL, atL, oneL, slotL⟩ := place L U ht.1 treeL hU hUP (by omega)
  obtain ⟨eR, atR, oneR, slotR⟩ := place R V ht.2 treeR hV hVP (by omega)
  have covered (x : Fin k) : x ∈ L ∨ x ∈ R := mem_union.mp (cover'.symm ▸ mem_univ x)
  have common {x : Fin k} (hx : x ∈ L) (hy : x ∈ R) : x = t :=
    mem_singleton.mp (inter' ▸ mem_inter.mpr ⟨hx,hy⟩)
  have pin {D : Finset (Fin k)} {P : Finset (Fin n)} (e : D ≃ P) {r : D}
      (hr : (e r : Fin n) = a) (x : D) : (e x : Fin n) = a ↔ x.val = r.val := by
    rw [← hr, Subtype.coe_inj, e.injective.eq_iff, Subtype.coe_inj]
  have agree (x : L) (y : R) : (eL x : Fin n) = eR y ↔ x.val = y.val := by
    have hLx := (eL x).property
    have hRy := (eR y).property
    have px : (eL x : Fin n) = a ↔ x.val = t := pin eL atL x
    have py : (eR y : Fin n) = a ↔ y.val = t := pin eR atR y
    have hx := x.property
    have hy := y.property
    simp only [mem_insert] at hLx hRy
    have sep := disjoint_left.mp hdUV
    grind only
  obtain ⟨f, fleft, fright⟩ := glueVertexAssignments L R covered eL.asEmbedding eR.asEmbedding
    (fun x y => (agree x y).mpr) (fun x y => (agree x y).mp)
  let s : TreeAssignment (n := n) k T := ⟨univ.image f, f, T.map f, rfl, rfl⟩
  have contains {P : Finset (Fin n)} (hp : P ⊆ Allowed.erase a) : insert a P ⊆ Allowed :=
    insert_subset ha (hp.trans (erase_subset ..))
  have hI : s.image = Allowed := eq_of_subset_of_card_le (by
    rintro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact (covered x).elim
      (fun h => contains hUP (fleft x h ▸ (eL ⟨x,h⟩).property))
      (fun h => contains hVP (fright x h ▸ (eR ⟨x,h⟩).property)))
    (by simp [s, card_image_of_injective _ f.injective, hsize])
  have onEdge {p : Fin n → Fin n → Prop}
      (l : ∀ x y : L, T.Adj x.val y.val → p (eL x) (eL y))
      (r : ∀ x y : R, T.Adj x.val y.val → p (eR x) (eR y))
      {x y} (xy : T.Adj x y) : p (f x) (f y) := by
    rcases hedge xy with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact fleft x hx ▸ fleft y hy ▸ l ⟨x,hx⟩ ⟨y,hy⟩ xy
    · exact fright x hx ▸ fright y hy ▸ r ⟨x,hx⟩ ⟨y,hy⟩ xy
  have avoid {P : Finset (Fin n)} (ind : ∀ x ∈ P, ∀ y ∈ P, ¬ H.Adj x y)
      {v w : Fin n} (hv : v ∈ insert a P) (hw : w ∈ insert a P) : ¬ H.Adj v w := by
    rcases mem_insert.mp hv with rfl | hv
    · exact haH _
    rcases mem_insert.mp hw with rfl | hw
    · exact fun e => haH _ e.symm
    exact ind v hv w hw
  have one {x y z} (hx : f x ∈ W) (xy : T.Adj x y) (xz : T.Adj x z)
      (hy : f x < f y) (hz : f x < f z) : y = z := by
    have ft := (fleft t ht.1).trans atL
    have nt : x ≠ t := fun eq => haW (((congrArg f eq).trans ft) ▸ hx)
    have side {D : Finset (Fin k)} (g : D → Fin n) (he : ∀ u : D, f u.val = g u)
        (hu : RightUnique (T.induce (D : Set (Fin k))) g W)
        (xD : x ∈ D) (yD : y ∈ D) (zD : z ∈ D) : y = z :=
      congrArg Subtype.val (hu (x := ⟨x,xD⟩) (y := ⟨y,yD⟩) (z := ⟨z,zD⟩)
        (he ⟨x,xD⟩ ▸ hx) xy xz (he ⟨x,xD⟩ ▸ he ⟨y,yD⟩ ▸ hy) (he ⟨x,xD⟩ ▸ he ⟨z,zD⟩ ▸ hz))
    rcases covered x with hx | hx
    · have no : x ∉ R := fun h => nt (common hx h)
      exact side eL.asEmbedding (fun u => fleft u u.property) oneL hx
        ((hedge xy).resolve_right (no ∘ And.left)).2 ((hedge xz).resolve_right (no ∘ And.left)).2
    · have no : x ∉ L := fun h => nt (common h hx)
      exact side eR.asEmbedding (fun u => fright u u.property) oneR hx
        ((hedge xy).resolve_left (no ∘ And.left)).2 ((hedge xz).resolve_left (no ∘ And.left)).2
  refine ⟨s, hI, SimpleGraph.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro v w he
    obtain ⟨x,y,xy,rfl,rfl⟩ := (map_adj ..).mp he
    exact onEdge (p := fun v w => ¬ H.Adj v w)
      (fun x y _ => avoid hu (eL x).property (eL y).property)
      (fun x y _ => avoid hv (eR x).property (eR y).property) xy
  · intro v hv
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨x,b,xy,rfl,rfl⟩ := (map_adj ..).mp (mem_rightNeighbors.mp hy).1
    obtain ⟨u,c,xz,eq,rfl⟩ := (map_adj ..).mp (mem_rightNeighbors.mp hz).1
    obtain rfl := f.injective eq
    exact congrArg f (one hv xy xz (mem_rightNeighbors.mp hy).2 (mem_rightNeighbors.mp hz).2)
  · intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_sup]
    exact (card_union_le _ _).trans (by
      rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
      exact Nat.add_le_add (hdegH v) (by
        simpa only [degree_eq_ncard] using HostDegreeBudget.mapped_degree_le T f dT hdegT v))
  · intro v av w ww he
    obtain ⟨x,y,xy,rfl,rfl⟩ := (map_adj ..).mp he
    exact onEdge (p := fun v w => v ∈ A → w ∈ W ∨ w ∈ A → False)
      (fun x y h av ww => slotL (x := x) (y := y) av ww h)
      (fun x y h av ww => slotR (x := x) (y := y) av ww h) xy av ww

end Erdos743.OrderedFirst


/- The first path-like tree in the ranked ordered packing. -/

namespace Erdos743.FirstRanked

open Finset SimpleGraph OrderedLayout InitialRanked Largest743.OrderedStage
open scoped BigOperators Classical

variable {n m h : ℕ} {S : Finset (Fin m)}

/-- The first path-like rank in the interleaved sequence. -/
def first (hp : (univ \ S).card = 2*h+1) : Fin (univ \ S).card := ⟨0, by omega⟩

noncomputable def allowed (n : ℕ) (S : Finset (Fin m)) (hp : (univ \ S).card = 2*h+1) :=
  future n S (first hp) ∪ outside n S

/-- Connector slots of all later ranks, excluding the first rank's own slots. -/
def laterSlots (n : ℕ) (S : Finset (Fin m)) (hp : (univ \ S).card = 2*h+1) :=
  allSlots n (univ \ S).card \ slots n (univ \ S).card (first hp)

theorem allowed_card (hp : (univ \ S).card = 2*h+1) (hm : m ≤ n) :
    (allowed n S hp).card = kind n S (first hp) := by
  simpa only [allowed, kind, first, Nat.add_zero] using future_size S hm (first hp)

theorem seed_touched_card_le (hp : (univ \ S).card = 2*h+1) (hn : S.card ≤ n)
    {T : (i : Fin (univ \ S).card) → SimpleGraph (Fin (kind n S i))}
    (p : Seed n S hp T) : p.touched.card ≤ 2 * (S.card + h) := by
  have hp' := p.touched_card_le
  change p.touched.card ≤ 2 * ∑ i : Fin h, ((block n S hp i).card + 1) at hp'
  have hb := sum_blocks_le (n := n) hp hn
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_one] at hp'
  omega

/-- Complete the first tree while protecting the seed edges and the later slots. -/
theorem exists_first (hp : (univ \ S).card = 2*h+1) (hs : S.card = 2*h+1)
    (hm : m = 2*(2*h+1)) (hroom : 200*(2*h+1) ≤ n)
    (T : (i : Fin (univ \ S).card) → SimpleGraph (Fin (kind n S i)))
    (p : Seed n S hp T) (hT : (T (first hp)).IsTree)
    (d : ℕ) (_hd : d ≤ n/100) (hdeg : ∀ i v, (T i).degree v ≤ d) :
    ∃ f : TreeAssignment (n := n) (kind n S (first hp)) (T (first hp)),
      f.image = allowed n S hp ∧ Disjoint f.mapped p.forest ∧
      (∀ v ∈ band n 0 S.card, rightDegree f.mapped v ≤ 1) ∧
      (∀ v, (p.forest ⊔ f.mapped).degree v ≤ d + d) ∧
      (∀ x ∈ laterSlots n S hp, ∀ y,
        y ∈ band n 0 S.card ∨ y ∈ laterSlots n S hp → ¬ f.mapped.Adj x y) := by
  have hmn : m ≤ n := by omega
  have hsn : S.card ≤ n := by omega
  have htouch := seed_touched_card_le hp hsn p
  let middle := band n S.card (n - 20*(univ \ S).card)
  have hmid : p.touched.card < middle.card := by
    rw [show middle.card = _ from card_band _ _ (Nat.sub_le ..)]
    omega
  obtain ⟨a, ha, aFree⟩ := exists_mem_notMem_of_card_lt_card hmid
  obtain ⟨alo, ahi⟩ := mem_band.mp ha
  have haAllowed : a ∈ allowed n S hp := mem_union_right _ (mem_band.mpr ⟨alo, a.isLt⟩)
  have haW : a ∉ band n 0 S.card := fun h => (not_le_of_gt (mem_band.mp h).2) alo
  have haA : a ∉ laterSlots n S hp := fun h =>
    (not_le_of_gt ahi) (mem_band.mp (mem_sdiff.mp h).1).1
  have haH (y : Fin n) : ¬ p.forest.Adj a y := fun h => aFree (p.adj_mem_touched h)
  have hWA : Disjoint (band n 0 S.card) (laterSlots n S hp) := disjoint_left.mpr (by
    intro x hx hy
    have h1 := (mem_band.mp hx).2
    have h2 := (mem_band.mp (mem_sdiff.mp hy).1).1
    omega)
  have hW : (band n 0 S.card).card = S.card := by rw [card_band _ _ hsn, Nat.sub_zero]
  have hA : (laterSlots n S hp).card ≤ 20*(univ \ S).card := by
    calc
      _ ≤ (allSlots n (univ \ S).card).card := Finset.card_le_card sdiff_subset
      _ = _ := by rw [allSlots, card_band _ _ le_rfl]; omega
  have hrank := (OrderedH1.pathRank S (first hp)).isLt
  have hlarge : 3 * max (p.touched.card + 1)
      (2*(band n 0 S.card).card + 2*(laterSlots n S hp).card + 1) ≤ kind n S (first hp) := by
    rw [hW, kind]
    omega
  exact OrderedFirst.exists_first_of_tree _ hT _ p.isAcyclic p.touched
    (allowed n S hp) (band n 0 S.card) (laterSlots n S hp) a (fun _ _ hxy => p.adj_mem_touched hxy)
    (allowed_card hp hmn) haAllowed haW haA haH hWA
    (fun x hx y hy => ((mem_band.mp hx).2).trans_le (Nat.le_of_not_gt fun h =>
      hy (mem_band.mpr ⟨Nat.zero_le _,h⟩))) _ _
    (p.degree_le _ fun i => hdeg (even hp i)) (hdeg (first hp)) hlarge

end Erdos743.FirstRanked

/- Convert a balanced family of tree orders to the source trees and end splits used by each pair. -/

namespace Erdos743.RankedInput

open SimpleGraph OrderedH1 InitialRanked
open scoped Classical

def signs (n s : ℕ) (Z : Finset ℕ) : Finset (Fin (2*s)) := Finset.univ.filter fun j => n-j.val ∈ Z

lemma ranks {n s : ℕ} (fit : 2*s ≤ n) (Q Z : Finset ℕ) (sep : Disjoint Q Z)
    (union : Q ∪ Z = Finset.Ioc (n-2*s) n) (zc : Z.card = s) :
    (signs n s Z).card = s ∧ (Finset.univ \ signs n s Z).card = s ∧
    ∀ i : Fin (Finset.univ \ signs n s Z).card, kind n (signs n s Z) i ∈ Q := by
  let S := signs n s Z
  have seen (j : Fin (2*s)) : n-j.val ∈ Q ∪ Z := by
    rw [union]; apply Finset.mem_Ioc.mpr; have := j.isLt; omega
  have sc : S.card = Z.card := by
    apply Finset.card_bij (fun j _ => n-j.val)
    · intro j hj; exact (Finset.mem_filter.mp hj).2
    · intro i _ j _ eq; apply Fin.ext; have := i.isLt; have := j.isLt; omega
    · intro k hk
      have h := Finset.mem_Ioc.mp (union ▸ Finset.mem_union_right Q hk)
      let j : Fin (2*s) := ⟨n-k, by omega⟩
      have eq : n-j.val = k := by dsimp [j]; omega
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ hk⟩,eq⟩
  have pc : (Finset.univ \ S).card = s := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,Fintype.card_fin, sc, zc]; omega
  refine ⟨sc.trans zc, pc, ?_⟩
  intro i
  let j := pathRank S i
  have bad := (Finset.mem_sdiff.mp (pathRank_mem S i)).2
  exact (Finset.mem_union.mp (seen j)).resolve_right fun hz => bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)

structure Sources (n s h : ℕ) (S : Finset (Fin (2*s)))
    (hp : (Finset.univ \ S).card = 2*h+1) (U : (k : ℕ) → SimpleGraph (Fin k)) where
  seed : Seed n S hp (fun i => U (kind n S i))
  oddEnds : ∀ b : Fin h, OrderedInitial.TwoEnds (U (kind n S (InitialRanked.next hp b)))
  oddSize : ∀ b, (oddEnds b).Fits (2*s) (2*s)

lemma sources {n s h : ℕ} (oh : s = 2*h+1) (fit : 200*s ≤ n) {Q Z : Finset ℕ}
    (sep : Disjoint Q Z) (union : Q ∪ Z = Finset.Ioc (n-2*s) n) (zc : Z.card = s)
    (U : (k : ℕ) → SimpleGraph (Fin k)) (tree : ∀ k ∈ Q, (U k).IsTree) :
    ∃ hp : (Finset.univ \ signs n s Z).card = 2*h+1, Nonempty (Sources n s h (signs n s Z) hp U) := by
  let S := signs n s Z
  obtain ⟨sc,pc,inQ⟩ := ranks (by omega : 2*s ≤ n) Q Z sep union zc
  let hp : (Finset.univ \ S).card = 2*h+1 := pc.trans oh
  have trees (i : Fin (Finset.univ \ S).card) := tree (kind n S i) (inQ i)
  obtain ⟨seed⟩ := seed_nonempty S hp (sc.trans oh) (by omega) (by omega) (fun i => U (kind n S i)) trees
  have ends (b : Fin h) : ∃ D : OrderedInitial.TwoEnds (U (kind n S (InitialRanked.next hp b))), D.Fits (2*s) (2*s) := by
    apply OrderedInitial.exists_twoEnds _ (trees _)
    · omega
    · omega
    · rw [Fintype.card_fin]; have := (pathRank S (InitialRanked.next hp b)).isLt
      dsimp [kind]; omega
  choose D sizes using ends
  exact ⟨hp, ⟨seed,D,sizes⟩⟩

end Erdos743.RankedInput

/- The actual prefix of the ordered path packing and its pair-step invariant. -/

namespace Erdos743.GoodSequence

open Finset SimpleGraph OrderedLayout InitialRanked StarCompletion
open Largest743.OrderedStage (TreeAssignment rightDegree rightDegree_eq_zero rightDegree_sup_add)
open OrderedGoodStep (crossDegree crossDegree_le_degree)
open scoped Classical

variable {n r h : ℕ} {S : Finset (Fin r)}

abbrev Family := (k : ℕ) → SimpleGraph (Fin k)

abbrev Copy (n : ℕ) (S : Finset (Fin r)) (U : Family) (i : PathIndex S) :=
  TreeAssignment (n := n) (kind n S i) (U (kind n S i))

abbrev Initial (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1) (U : Family) :=
  Seed n S hp (fun i => U (kind n S i))
def last (hp : (univ \ S).card = 2*h+1) (b : ℕ) (hb : b ≤ h) : PathIndex S :=
  ⟨2*b, by omega⟩

noncomputable def active (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1)
    (b : ℕ) (hb : b ≤ h) : Finset (Fin n) := future n S (last hp b hb)

/-- Slots of all path ranks strictly following the completed prefix. -/
def reserves (n : ℕ) (S : Finset (Fin r)) (b : ℕ) : Finset (Fin n) :=
  band n (n - 20*(univ \ S).card + 20*(2*b+1)) n

theorem active_anti (hp : (univ \ S).card = 2*h+1) {a b : ℕ} (ha : a ≤ h) (hb : b ≤ h)
    (hab : a ≤ b) : active n S hp b hb ⊆ active n S hp a ha := by
  apply future_anti
  change 2*a ≤ 2*b
  omega

theorem reserves_anti {a b : ℕ} (hab : a ≤ b) : reserves n S b ⊆ reserves n S a := by
  intro x hx
  obtain ⟨hl, hu⟩ := mem_band.mp hx
  exact mem_band.mpr ⟨by omega, hu⟩

private theorem active_inside (hp : (univ \ S).card = 2*h+1) (b : ℕ) (hb : b ≤ h) :
    active n S hp b hb ⊆ band n 0 S.card := by
  intro x hx
  exact mem_band.mpr ⟨Nat.zero_le _, (mem_band.mp hx).2⟩

def stages (S : Finset (Fin r)) (b : ℕ) : Finset (PathIndex S) :=
  univ.filter fun i => i.val < 2*b+1

@[simp] theorem mem_stages {b : ℕ} {i : PathIndex S} : i ∈ stages S b ↔ i.val < 2*b+1 := by
  simp [stages]

theorem stages_card {b : ℕ} (hp : (univ \ S).card = 2*h+1) (hb : b ≤ h) :
    (stages S b).card = 2*b+1 := by
  have e : stages S b = Iic (last hp b hb) := by
    ext i
    rw [mem_stages, mem_Iic]
    change i.val < 2*b+1 ↔ i.val ≤ 2*b
    omega
  rw [e, Fin.card_Iic]; rfl

structure Packing (U : Family) (P : Finset (PathIndex S)) (E : PathIndex S → SimpleGraph (Fin n)) : Prop where
  realized : ∀ i ∈ P, ∃ f : Fin (kind n S i) ↪ Fin n, E i = (U (kind n S i)).map f
  disjoint : (P : Set (PathIndex S)).Pairwise fun i j => Disjoint (E i) (E j)

private theorem Packing.insert {U : Family} {P : Finset (PathIndex S)} {E : PathIndex S → SimpleGraph (Fin n)}
    (pack : Packing U P E) {i : PathIndex S} (hi : i ∉ P) (C : Copy n S U i)
    (hd : Disjoint C.mapped (P.sup E)) :
    Packing U (insert i P) (Function.update E i C.mapped) ∧
      (insert i P).sup (Function.update E i C.mapped) = P.sup E ⊔ C.mapped := by
  have keep (j) (hj : j ∈ P) : Function.update E i C.mapped j = E j :=
    Function.update_of_ne (by intro eq; subst j; exact hi hj) _ _
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simpa only [Function.update_self] using ⟨C.embed,C.mapped_eq⟩
    · rw [keep j hj]; exact pack.realized j hj
  · rw [coe_insert, Set.pairwise_insert_of_notMem hi]
    refine ⟨fun a ha b hb h => ?_,fun j hj => ?_⟩
    · simpa only [keep a ha, keep b hb] using pack.disjoint ha hb h
    · change Disjoint (Function.update E i C.mapped i) (Function.update E i C.mapped j) ∧
        Disjoint (Function.update E i C.mapped j) (Function.update E i C.mapped i)
      rw [Function.update_self, keep j hj]
      have h := hd.mono_right (le_sup (f := E) hj)
      exact ⟨h,h.symm⟩
  · rw [sup_insert, Function.update_self, sup_comm]
    congr 1
    exact Finset.sup_congr rfl keep

structure GoodPrefix (hp : (univ \ S).card = 2*h+1) (U : Family) (seed : Initial n S hp U)
    (b : ℕ) (hb : b ≤ h) where
  graphs : PathIndex S → SimpleGraph (Fin n)
  packing : Packing U (stages S b) graphs
  futureDisjoint : ∀ i : Fin h, b ≤ i.val → Disjoint ((stages S b).sup graphs) (seed.mapped i)
  quota : ∀ v : Fin n, ∀ hv : v.val < S.card,
    rightDegree ((stages S b).sup graphs) v ≤ min (2*b+1) (prefixCount S ⟨v.val,hv⟩)
  globalF6 : ∀ v, crossDegree ((stages S b).sup graphs ⊔ seed.forest) (outside n S) v ≤ n/100 + 2*(2*b+1)
  reserveF6 : ∀ v ∈ reserves n S b,
    crossDegree ((stages S b).sup graphs ⊔ seed.forest) (outside n S) v ≤ n/200 + 2*(2*b+1)
  safe : ∀ x ∈ reserves n S b, ∀ y, y ∈ active n S hp b hb ∨ y ∈ reserves n S b →
    ¬ ((stages S b).sup graphs).Adj x y

namespace GoodPrefix

variable {hp : (univ \ S).card = 2*h+1} {U : Family} {seed : Initial n S hp U} {b : ℕ} {hb : b ≤ h}

noncomputable abbrev completed (g : GoodPrefix hp U seed b hb) := (stages S b).sup g.graphs
noncomputable abbrev occupied (g : GoodPrefix hp U seed b hb) := g.completed ⊔ seed.forest

theorem copy_le (g : GoodPrefix hp U seed b hb) {i : PathIndex S} (hi : i ∈ stages S b) :
    g.graphs i ≤ g.completed := le_sup hi

theorem occupied_right_le (g : GoodPrefix hp U seed b hb) (v : Fin n) (hv : v ∈ active n S hp b hb) :
    rightDegree g.occupied v ≤ 2*b+2 := by
  change rightDegree g.occupied v ≤ (2*b+1)+1
  exact (rightDegree_sup_add g.completed seed.forest v).trans
    (Nat.add_le_add ((g.quota v (mem_band.mp hv).2).trans (min_le_left ..)) (seed.right_card_le v))

end GoodPrefix

/-- One concrete pair update. The new occupied graph is the old occupied graph
with the two new copies added. -/
structure PairUpdate {hp : (univ \ S).card = 2*h+1} {U : Family} {seed : Initial n S hp U}
    {b : ℕ} {hb₀ : b ≤ h} (old : GoodPrefix hp U seed b hb₀) (hb : b < h) where
  evenCopy : Copy n S U (even hp ⟨b, hb⟩)
  oddCopy : Copy n S U (next hp ⟨b, hb⟩)
  evenAllowed : evenCopy.image ⊆ future n S (even hp ⟨b, hb⟩) ∪ outside n S
  oddAllowed : oddCopy.image ⊆ future n S (next hp ⟨b, hb⟩) ∪ outside n S
  evenOld : Disjoint evenCopy.mapped old.completed
  oddOld : Disjoint oddCopy.mapped old.completed
  futureDisjoint : ∀ i : Fin h, b < i.val →
    Disjoint (evenCopy.mapped ⊔ oddCopy.mapped) (seed.mapped i)
  pairDisjoint : Disjoint evenCopy.mapped oddCopy.mapped
  terminal : ∀ v ∈ block n S hp ⟨b, hb⟩, ∀ w, evenCopy.mapped.Adj v w → seed.forest.Adj v w
  right : ∀ v ∈ active n S hp (b+1) (by omega), rightDegree (evenCopy.mapped ⊔ oddCopy.mapped) v ≤ 2
  globalF6 : ∀ v, crossDegree (old.occupied ⊔ evenCopy.mapped ⊔ oddCopy.mapped) (outside n S) v ≤
    n/100 + 2*(2*(b+1)+1)
  reserveF6 : ∀ v ∈ reserves n S (b+1),
    crossDegree (old.occupied ⊔ evenCopy.mapped ⊔ oddCopy.mapped) (outside n S) v ≤ n/200 + 2*(2*(b+1)+1)
  safe : ∀ x ∈ reserves n S (b+1), ∀ y,
    y ∈ active n S hp (b+1) (by omega) ∨ y ∈ reserves n S (b+1) →
    ¬ (evenCopy.mapped ⊔ oddCopy.mapped).Adj x y

/-- Base case, using the actual first-tree construction and all the initial
seed pieces, not an assumed initial prefix. -/
private theorem future_iff (j : PathIndex S) (v : Fin n) (hv : v.val < S.card) :
    v ∈ future n S j ↔ j.val < prefixCount S ⟨v.val,hv⟩ := by
  exact (mem_band.trans (and_iff_left hv)).trans ((after_cut S j ⟨v.val,hv⟩).trans (GoodTerminal.prefix_lt_iff _ _).symm)

private theorem missed {U : Family} {j : PathIndex S} (f : Copy n S U j)
    (allowed : f.image ⊆ future n S j ∪ outside n S) {v : Fin n} (hv : v.val < S.card)
    (out : v ∉ future n S j) : rightDegree f.mapped v = 0 := by
  apply rightDegree_eq_zero
  rw [f.mapped_eq]
  intro w adj
  obtain ⟨x, rfl⟩ := map_left_mem_range adj
  have inside : f.embed x ∈ f.image := by rw [f.image_eq]; exact mem_image_of_mem _ (mem_univ x)
  exact hv.not_ge (mem_band.mp ((mem_union.mp (allowed inside)).resolve_left out)).1

theorem base (hp : (univ \ S).card = 2*h+1) (hs : S.card = 2*h+1)
    (hr : r = 2*(2*h+1)) (hroom : 200*(2*h+1) ≤ n) (U : Family)
    (seed : Initial n S hp U) (hT : (U (kind n S (FirstRanked.first hp))).IsTree)
    (d : ℕ) (hd : d+d ≤ n/200) (hdeg : ∀ i : PathIndex S, ∀ v, (U (kind n S i)).degree v ≤ d) :
    Nonempty (GoodPrefix hp U seed 0 (Nat.zero_le _)) := by
  classical
  obtain ⟨f, hfi, hfd, hfr, hfg, hfs⟩ := FirstRanked.exists_first hp hs hr hroom
    (fun i => U (kind n S i)) seed hT d (by omega) hdeg
  let i₀ := FirstRanked.first hp
  have eq {i : PathIndex S} (hi : i ∈ stages S 0) : i = i₀ :=
    Fin.ext (by have := mem_stages.mp hi; change i.val = 0; omega)
  have pack : Packing U (stages S 0) (fun _ => f.mapped) := by
    refine ⟨?_,fun a ha b hb ne => (ne ((eq ha).trans (eq hb).symm)).elim⟩
    intro i hi
    rw [eq hi]
    exact ⟨f.embed,f.mapped_eq⟩
  have hi₀ : i₀ ∈ stages S 0 := mem_stages.mpr (by change 0 < 1; decide)
  have completed_eq : (stages S 0).sup (fun _ => f.mapped) = f.mapped :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (le_sup (f := fun _ => f.mapped) hi₀)
  have hdeg0 (v : Fin n) : crossDegree ((stages S 0).sup (fun _ => f.mapped) ⊔ seed.forest) (outside n S) v ≤ n/200 := by
    rw [completed_eq, sup_comm]
    refine (crossDegree_le_degree ..).trans (le_trans ?_ hd)
    simpa only [degree_eq_ncard] using hfg v
  refine ⟨⟨fun _ => f.mapped, pack, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i _
    rw [completed_eq]
    exact hfd.mono_right (le_iSup seed.mapped i)
  · intro v hv
    rw [completed_eq]
    have one := hfr v (mem_band.mpr ⟨Nat.zero_le _,hv⟩)
    by_cases h : v ∈ future n S (FirstRanked.first hp)
    · have pos : 0 < prefixCount S ⟨v.val,hv⟩ := (future_iff _ v hv).mp h
      omega
    · rw [missed f hfi.le hv h]; exact Nat.zero_le _
  · intro v
    have hf := hdeg0 v
    omega
  · intro v _
    exact (hdeg0 v).trans (Nat.le_add_right _ _)
  · intro x hx y hy
    rw [completed_eq]
    have hslots : reserves n S 0 ⊆ FirstRanked.laterSlots n S hp := by
      intro a ha
      obtain ⟨hl, hu⟩ := mem_band.mp ha
      apply mem_sdiff.mpr
      refine ⟨mem_band.mpr ⟨by omega, hu⟩, fun hh => ?_⟩
      have hhi := (mem_band.mp hh).2
      change a.val < n - 20*(univ \ S).card + 20*0 + 20 at hhi
      omega
    exact hfs x (hslots hx) y (hy.imp (fun hy => active_inside hp 0 _ hy) (fun hy => hslots hy))
section Step

variable {hp : (univ \ S).card = 2*h+1} {U : Family} {seed : Initial n S hp U}
variable {b : ℕ} {hb₀ : b ≤ h} {old : GoodPrefix hp U seed b hb₀} {hb : b < h}
private theorem stages_succ : stages S (b+1) =
    insert (next hp ⟨b,hb⟩) (insert (even hp ⟨b,hb⟩) (stages S b)) := by
  ext i
  simp only [mem_stages, mem_insert, Fin.ext_iff]
  omega

/-- Extend the actual prefix with the one pair chosen for its current state. -/
noncomputable def advance (step : PairUpdate old hb) : GoodPrefix hp U seed (b+1) (by omega) := by
  let e := even hp ⟨b,hb⟩
  let o := next hp ⟨b,hb⟩
  have ne : e ∉ stages S b := by simp [e, even]
  have no : o ∉ insert e (stages S b) := by
    simp only [mem_insert, mem_stages, Fin.ext_iff]
    change ¬(2*b+2 = 2*b+1 ∨ 2*b+2 < 2*b+1)
    omega
  obtain ⟨p₁, eq₁⟩ := old.packing.insert ne step.evenCopy step.evenOld
  obtain ⟨p₂, eq₂⟩ := p₁.insert no step.oddCopy (by rw [eq₁, disjoint_sup_right]; exact ⟨step.oddOld,step.pairDisjoint.symm⟩)
  rw [← stages_succ] at p₂ eq₂
  rw [eq₁] at eq₂
  change _ = old.completed ⊔ step.evenCopy.mapped ⊔ step.oddCopy.mapped at eq₂
  let E := Function.update (Function.update old.graphs e step.evenCopy.mapped) o step.oddCopy.mapped
  have ha : active n S hp (b+1) (by omega) ⊆ active n S hp b hb₀ := active_anti hp _ _ (by omega)
  have hr : reserves n S (b+1) ⊆ reserves n S b := reserves_anti (by omega)
  have eqOcc : (stages S (b+1)).sup E ⊔ seed.forest =
      old.occupied ⊔ step.evenCopy.mapped ⊔ step.oddCopy.mapped := by
    rw [eq₂]
    change _ = old.completed ⊔ seed.forest ⊔ step.evenCopy.mapped ⊔ step.oddCopy.mapped
    ac_rfl
  refine ⟨E, p₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [eq₂, sup_assoc, disjoint_sup_left]
    exact ⟨old.futureDisjoint i (Nat.le_of_lt hi), step.futureDisjoint i hi⟩
  · intro v hv
    rw [eq₂, sup_assoc]
    let m := prefixCount S ⟨v.val,hv⟩
    have pre : rightDegree old.completed v ≤ min (2*b+1) m := old.quota v hv
    have sum := rightDegree_sup_add old.completed (step.evenCopy.mapped ⊔ step.oddCopy.mapped) v
    have te : v ∈ future n S e ↔ 2*b+1 < m := future_iff e v hv
    have to' : v ∈ future n S o ↔ 2*b+2 < m := future_iff o v hv
    by_cases ho : v ∈ future n S o
    · have T := step.right v ho
      have := to'.mp ho
      change _ ≤ min (2*(b+1)+1) m; omega
    · have zero := missed step.oddCopy step.oddAllowed hv ho
      have pair := rightDegree_sup_add step.evenCopy.mapped step.oddCopy.mapped v
      by_cases he : v ∈ future n S e
      · have T := GoodTerminal.terminal_right_le hp seed _ v (step.terminal v (mem_sdiff.mpr ⟨he,ho⟩))
        have := te.mp he
        change _ ≤ min (2*(b+1)+1) m; omega
      · have := missed step.evenCopy step.evenAllowed hv he
        change _ ≤ min (2*(b+1)+1) m; omega
  · intro v
    rw [eqOcc]
    exact step.globalF6 v
  · intro v hv
    rw [eqOcc]
    exact step.reserveF6 v hv
  · intro x hx y hy
    rw [eq₂, sup_assoc, sup_adj]
    intro hadj
    rcases hadj with hprev | hnew
    · exact old.safe x (hr hx) y (hy.imp (fun e => ha e) (fun e => hr e)) hprev
    · exact step.safe x hx y hy hnew
end Step

/-- State-dependent transition: the only input is a way to extend whichever
prefix has actually been constructed. -/
theorem reach_terminal {hp : (univ \ S).card = 2*h+1} {U : Family} (seed : Initial n S hp U)
    (start : Nonempty (GoodPrefix hp U seed 0 (Nat.zero_le _)))
    (extend : ∀ b (hb : b < h) (g : GoodPrefix hp U seed b hb.le), Nonempty (PairUpdate g hb)) :
    Nonempty (GoodPrefix hp U seed h le_rfl) := by
  suffices reach : ∀ b (hb : b ≤ h), Nonempty (GoodPrefix hp U seed b hb) from reach h le_rfl
  intro b
  induction b with
  | zero => intro _; exact start
  | succ b ih =>
    intro hb
    have hlt : b < h := hb
    obtain ⟨g⟩ := ih hlt.le
    obtain ⟨step⟩ := extend b hlt g
    exact ⟨advance step⟩

end Erdos743.GoodSequence

/- # Packing disjoint bare two-edge paths in a finite tree -/

namespace Erdos743.BarePaths

open SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (T : SimpleGraph V) [DecidableRel T.Adj]

/-- The leaves of a tree with at least two vertices. -/
def leafVertices : Finset V := Finset.univ.filter fun x => T.degree x = 1

/-- A center together with all its neighbors. -/
def closedN (x : V) : Finset V := insert x (T.neighborFinset x)

@[simp] theorem mem_closedN {x z : V} : z ∈ closedN T x ↔ z = x ∨ T.Adj x z := by
  simp [closedN]

private def nonTwo : Finset V := Finset.univ.filter fun x => T.degree x ≠ 2

private def branchVertices : Finset V := Finset.univ.filter fun x => 3 ≤ T.degree x

/-- Charge each excluded vertex and each branch incidence to its degree excess. -/
private theorem exceptional_charge [Nontrivial V] (ht : T.IsTree) :
    (nonTwo T).card + (∑ x ∈ branchVertices T, T.degree x) + 8 ≤ 5 * (leafVertices T).card := by
  have charge (x : V) : (if T.degree x ≠ 2 then 1 else 0) + (if 3 ≤ T.degree x then T.degree x else 0) + 8 ≤
      (if T.degree x = 1 then 5 else 0) + 4 * T.degree x := by
    have := ht.preconnected.degree_pos_of_nontrivial x
    split_ifs <;> omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ => charge x)
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum, T.sum_degrees_eq_twice_card_edges,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one] at h
  change (nonTwo T).card + (∑ x ∈ branchVertices T, T.degree x) + _ ≤ (leafVertices T).card * 5 + _ at h
  have := ht.card_edgeFinset
  omega

open Finset in
/-- A maximal packing of branch-free centers covers all eligible centers within distance two. -/
theorem exists_bare_path_packing (ht : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    ∃ Y : Finset V, (∀ y ∈ Y, T.degree y = 2) ∧
      (Y : Set V).PairwiseDisjoint (closedN T) ∧
      Fintype.card V + 8 ≤ 5 * Y.card + 5 * (leafVertices T).card := by
  classical
  let : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  let E := nonTwo T ∪ (branchVertices T).biUnion (fun x => T.neighborFinset x)
  let S := Finset.univ \ E
  have hgood : ∀ x ∈ S, T.degree x = 2 ∧ ∀ z, T.Adj x z → T.degree z ≤ 2 := by
    intro x hx
    have hE : x ∉ E := (Finset.mem_sdiff.mp hx).2
    constructor
    · by_contra h
      exact hE (Finset.mem_union_left _ (by simp [nonTwo, h]))
    · intro z hxz
      by_contra h
      have hb : z ∈ branchVertices T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      exact hE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨z, hb, (mem_neighborFinset T z x).mpr hxz.symm⟩))
  have hEcard : E.card + 8 ≤ 5 * (leafVertices T).card := by
    have hEunion := Finset.card_union_le (nonTwo T)
      ((branchVertices T).biUnion (fun x => T.neighborFinset x))
    have hb := Finset.card_biUnion_le (s := branchVertices T) (t := fun x => T.neighborFinset x)
    simp only [card_neighborFinset_eq_degree] at hb
    have hB := exceptional_charge T ht
    change E.card ≤ _ at hEunion
    omega
  have hScard : S.card + E.card = Fintype.card V := by
    exact (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)).trans Finset.card_univ
  let ball (x : V) := insert x ((T.neighborFinset x).biUnion fun z =>
    insert z (T.neighborFinset z \ {x}))
  have ball_card (x : V) (hx : x ∈ S) : (ball x).card ≤ 5 := by
    have step : ∀ z ∈ T.neighborFinset x, (insert z (T.neighborFinset z \ {x})).card ≤ 2 := by
      intro z hz
      have a := (mem_neighborFinset T x z).mp hz
      have le := (hgood x hx).2 z a
      apply (card_insert_le ..).trans
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset T z x).mpr a.symm)),
        card_singleton, card_neighborFinset_eq_degree]
      omega
    calc
      _ ≤ (∑ z ∈ T.neighborFinset x, (insert z (T.neighborFinset z \ {x})).card) + 1 :=
        (card_insert_le ..).trans (Nat.add_le_add_right card_biUnion_le 1)
      _ ≤ (∑ _z ∈ T.neighborFinset x, 2) + 1 := Nat.add_le_add_right (sum_le_sum step) 1
      _ = 5 := by simp [(hgood x hx).1]
  have overlap {x y : V} (h : ¬ Disjoint (closedN T x) (closedN T y)) : x ∈ ball y := by
    obtain ⟨z, hx, hy⟩ := not_disjoint_iff.mp h
    by_cases e : x = y
    · exact e.symm ▸ mem_insert_self ..
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    rcases (mem_closedN T).mp hy with rfl | hy
    · have a := ((mem_closedN T).mp hx).resolve_left (Ne.symm e)
      exact ⟨x, (mem_neighborFinset T _ x).mpr a.symm, mem_insert_self ..⟩
    · refine ⟨z, (mem_neighborFinset T y z).mpr hy, ?_⟩
      rcases (mem_closedN T).mp hx with rfl | hx
      · exact mem_insert_self ..
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset T z x).mpr hx.symm,
          fun he => e (mem_singleton.mp he)⟩)
  let packs := S.powerset.filter fun (P : Finset V) => (P : Set V).PairwiseDisjoint (closedN T)
  obtain ⟨Y, hmax⟩ := packs.exists_maximal ⟨∅, by simp [packs]⟩
  obtain ⟨hYsub, hY⟩ := mem_filter.mp hmax.prop
  have hsub := mem_powerset.mp hYsub
  have cover : S ⊆ Y.biUnion ball := by
    intro x hx
    by_contra out
    have hd (y : V) (hy : y ∈ Y) : Disjoint (closedN T x) (closedN T y) := by
      by_contra h
      exact out (mem_biUnion.mpr ⟨y, hy, overlap h⟩)
    have hp : insert x Y ∈ packs := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsub), ?_⟩
      rw [coe_insert]
      exact hY.insert fun y hy _ => hd y hy
    have eq := hmax.eq_of_le hp (subset_insert x Y)
    exact out (mem_biUnion.mpr ⟨x, eq.symm ▸ mem_insert_self x Y, mem_insert_self ..⟩)
  have hcount : S.card ≤ 5 * Y.card := (card_le_card cover).trans (card_biUnion_le.trans
    ((sum_le_sum fun x hx => ball_card x (hsub hx)).trans (by simp [Nat.mul_comm])))
  exact ⟨Y, fun x hx => (hgood x (hsub hx)).1, hY, by omega⟩

/-- Deleting all packed sets that meet `D` costs at most `D.card` centers. -/
theorem card_filter_disjoint_add_ge {A : Type*} (Y : Finset A) (D : Finset V) (N : A → Finset V)
    (hY : (Y : Set A).PairwiseDisjoint N) :
    Y.card ≤ (Y.filter fun y => Disjoint (N y) D).card + D.card := by
  classical
  let bad := Y.filter fun y => ¬ Disjoint (N y) D
  have hp (y : bad) : ∃ x : D, x.val ∈ N y.val := by
    by_contra! h
    apply (Finset.mem_filter.mp y.property).2
    exact Finset.disjoint_left.mpr (fun _ hx hD => h ⟨_, hD⟩ hx)
  let f : bad → D := fun y => Classical.choose (hp y)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hd := hY (Finset.mem_filter.mp x.property).1 (Finset.mem_filter.mp y.property).1 hne
    have hx : (f x).val ∈ N x.val := Classical.choose_spec (hp x)
    have hy : (f y).val ∈ N y.val := Classical.choose_spec (hp y)
    exact (Finset.disjoint_left.mp hd) hx (by simpa only [hxy] using hy)
  have hcard := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_finsetCard, Nat.card_eq_finsetCard] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := Y) fun y => Disjoint (N y) D
  change _ + bad.card = _ at hsplit
  omega

end Erdos743.BarePaths

/- Edge and degree budgets for the available host in JM §4.7. -/

namespace Erdos743.HostDegreeBudget

open Finset SimpleGraph Erdos743.OrderedGoodStep
open Largest743.OrderedStage (rightDegree rightNeighbors mem_rightNeighbors)
open Erdos743.BarePaths (leafVertices)
open scoped Classical

/-- Each vertex of degree at least three contributes its excess over two to the leaf count. -/
theorem leaves_eq_surplus {U : Type*} [Fintype U] [DecidableEq U] [Nontrivial U]
    (T : SimpleGraph U) [DecidableRel T.Adj] (hT : T.IsTree) :
    (leafVertices T).card = 2 + ∑ v, (T.degree v - 2) := by
  have split (v : U) : T.degree v + (if T.degree v = 1 then 1 else 0) = 2 + (T.degree v - 2) := by
    have pos := hT.preconnected.degree_pos_of_nontrivial v
    split <;> omega
  have h := sum_congr rfl (fun v (_ : v ∈ (univ : Finset U)) => split v)
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, T.sum_degrees_eq_twice_card_edges] at h
  change 2 * T.edgeFinset.card + (∑ _ ∈ leafVertices T, (1 : ℕ)) = _ at h
  simp only [edge_card_eq_ncard, sum_const, card_univ, smul_eq_mul, Nat.mul_one] at h
  have hcard := hT.card_edgeFinset
  simp only [edge_card_eq_ncard] at hcard
  omega

/-- Every source degree is bounded by the number of leaves in a nontrivial finite tree. -/
theorem source_degree_le_leaves {U : Type*} [Fintype U] [Nontrivial U]
    (T : SimpleGraph U) (hT : T.IsTree) (u : U) : T.degree u ≤ (leafVertices T).card := by
  classical
  have h := Finset.single_le_sum (f := fun v => T.degree v - 2) (fun _ _ => Nat.zero_le _) (mem_univ u)
  have hl := leaves_eq_surplus T hT
  omega

/-- A forest occupies at most one host order of edges even if isolated host
vertices are retained. -/
theorem forest_edge_card_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    (hF : F.IsAcyclic) : F.edgeFinset.card ≤ Fintype.card V := by
  classical
  by_cases hV : Nonempty V
  · let : Nonempty V := hV
    obtain ⟨T, hFT, hT⟩ := exists_maximal_isAcyclic_of_le_isAcyclic
      (G := (⊤ : SimpleGraph V)) le_top hF
    have htree := (connected_top.maximal_le_isAcyclic_iff_isTree le_top).mp hT
    have hcard := htree.card_edgeFinset
    have hle := Finset.card_le_card (edgeFinset_mono hFT)
    omega
  · let : IsEmpty V := not_nonempty_iff.mp hV
    simp [SimpleGraph.edgeFinset]

theorem mapped_tree_edge_card_le {U V : Type*} [Fintype U] [Fintype V]
    (T : SimpleGraph U) (hT : T.IsTree) (e : U ↪ V) (N : ℕ) (hN : Fintype.card U ≤ N) :
    (T.map e).edgeFinset.card ≤ N := by
  classical
  rw [SimpleGraph.card_edgeFinset_map]
  have h := hT.card_edgeFinset
  omega

/-- The actual protected set can use cross-degree and a higher threshold. -/
noncomputable def highCross {n : ℕ} (K : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (threshold : ℕ) : Finset (Fin n) := X.filter (fun v => threshold ≤ crossDegree K X v)

/-- Charge a set of large degrees to the full edge count. -/
theorem degree_charge {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (t c : ℕ) (large : ∀ v ∈ A, t ≤ c * G.degree v) :
    A.card * t ≤ (2*c) * G.edgeFinset.card := calc
  _ = ∑ _v ∈ A, t := by simp
  _ ≤ ∑ v ∈ A, c * G.degree v := sum_le_sum large
  _ ≤ ∑ v, c * G.degree v := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  _ = _ := by rw [← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]; ac_rfl

theorem high_subset_card {V : Type*} [Fintype V] {a : ℕ} (K : SimpleGraph V)
    [DecidableRel K.Adj] (H : Finset V) (hH : ∀ v ∈ H, Fintype.card V ≤ 200 * K.degree v)
    (hK : K.edgeFinset.card ≤ a * Fintype.card V) : H.card ≤ 400 * a := by
  by_cases hn : 0 < Fintype.card V
  · exact Nat.le_of_mul_le_mul_right ((degree_charge K H _ 200 hH).trans
      (show 400 * K.edgeFinset.card ≤ _ by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hK)) hn
  · have := card_le_univ H
    omega

theorem highCross_card {n a : ℕ} (K : SimpleGraph (Fin n)) (X : Finset (Fin n))
    (q : ℕ) (hq : n ≤ 200 * q) (hK : K.edgeFinset.card ≤ a * n) :
    (highCross K X q).card ≤ 400 * a := by
  classical
  apply high_subset_card K _ ?_ (by simpa only [Fintype.card_fin, edge_card_eq_ncard] using hK)
  intro v hv
  have hh := (Finset.mem_filter.mp hv).2
  have hd := crossDegree_le_degree K X v
  simp only [Fintype.card_fin, degree_eq_ncard] at hd ⊢
  omega

theorem pair_threshold_ge (n L : ℕ) (hL : 400 * L + 200 ≤ n) :
    n ≤ 200 * (n / 100 - 2 * L) := by omega

theorem highCross_disjoint_reserve {n : ℕ} (K : SimpleGraph (Fin n))
    (X A : Finset (Fin n)) (s L : ℕ) (hn : 400 * L + 400 * s + 200 ≤ n)
    (hA : ∀ x ∈ A, crossDegree K X x ≤ n / 200 + 2 * s) :
    Disjoint (highCross K X (n / 100 - 2 * L)) A := by
  apply Finset.disjoint_left.mpr
  intro x hx ha
  have hhi := (Finset.mem_filter.mp hx).2
  have hlo := hA x ha
  omega

variable {n : ℕ}

/-- All cross neighbours of a point before `X` are rightward. -/
theorem cross_le_right (K : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n)
    (h : ∀ w ∈ X, v < w) : crossDegree K X v ≤ rightDegree K v := by
  classical
  unfold crossDegree rightDegree
  apply Finset.card_le_card
  intro w hw
  have hw' := Finset.mem_inter.mp hw
  exact mem_rightNeighbors.mpr ⟨(mem_neighborFinset _ _ _).mp hw'.1, h w hw'.2⟩

end Erdos743.HostDegreeBudget

/- Reserve high-degree hosts and other trees' connector slots for the last subtree. -/

namespace Erdos743.CoverForbidden

open SimpleGraph
open scoped Classical BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

def marked (X assist slots : Finset V) : Finset V := X.filter fun v =>
  v ∉ assist ∧ (Fintype.card V ≤ 200*H.degree v ∨ v ∈ slots)

@[simp] lemma mem_marked (X assist slots : Finset V) {v : V} :
    v ∈ marked H X assist slots ↔ v ∈ X ∧ v ∉ assist ∧ (Fintype.card V ≤ 200*H.degree v ∨ v ∈ slots) := by simp [marked]

lemma outside_assist (X assist slots : Finset V) : Disjoint (marked H X assist slots) assist := by
  exact Finset.disjoint_left.mpr fun _ h => ((mem_marked ..).mp h).2.1

lemma card_le (X assist slots : Finset V) {t : ℕ}
    (edges : H.edgeFinset.card ≤ t * Fintype.card V) : (marked H X assist slots).card ≤ 400*t + slots.card := by
  let large := X.filter fun v => Fintype.card V ≤ 200*H.degree v
  have hc := HostDegreeBudget.high_subset_card H large (fun _ hv => (Finset.mem_filter.mp hv).2) edges
  have inside : marked H X assist slots ⊆ large ∪ slots := by
    intro v hv; obtain ⟨hx,_,hg | hs⟩ := (mem_marked ..).mp hv
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,hg⟩)
    · exact Finset.mem_union_right _ hs
  exact ((Finset.card_le_card inside).trans (Finset.card_union_le large slots)).trans (Nat.add_le_add_right hc _)

end Erdos743.CoverForbidden

namespace Erdos743.TreePrescribedPieces

open SimpleGraph
open TreePieces

variable {V : Type*} (G : SimpleGraph V)

/-- Vertices of an induced piece with an edge leaving it. -/
def boundary (S : Set V) : Set V := {v ∈ S | ∃ w ∉ S, G.Adj v w}

/-- Ambient connectors include the vertices already prescribed by the caller. -/
def _root_.Erdos743.CoverEndSourcePrep.markedBoundary (U S : Set V) : Set V := boundary G S ∪ (S ∩ U)

open Erdos743.CoverEndSourcePrep (markedBoundary)

private theorem marked_subset (U S : Set V) : markedBoundary G U S ⊆ S :=
  fun _ h => h.elim And.left And.left

@[simp] theorem markedBoundary_univ (U : Set V) : markedBoundary G U Set.univ = U := by
  ext x
  simp [markedBoundary, boundary]

/-- Project the third mark to the path between the first two. Each other mark
then belongs to a different component after deleting the projection. -/
private theorem separate_three (hG : G.IsTree) (a b c : V) :
    ∃ s : V, ∀ C : G.ComponentCompl {s},
      ¬ (a ∈ C ∧ b ∈ C) ∧ ¬ (a ∈ C ∧ c ∈ C) ∧ ¬ (b ∈ C ∧ c ∈ C) := by
  obtain ⟨p,hp⟩ := hG.connected.exists_isPath a b
  let K : Set V := {v | v ∈ p.support}
  let R := coreRetract G hG K p.connected_induce_support
  let s := (R.root c).val
  have apart (C : G.ComponentCompl {s}) (hc : c ∈ C) {x : V} (hx : x ∈ K) (hxC : x ∈ C) : False := by
    have off {y : V} (h : y ∉ ({s} : Set V)) (hy : R.root y = R.root c) : y ∉ K :=
      fun hk => h (congrArg Subtype.val ((R.on_core y hk).symm.trans hy))
    have eq := component_closed G (A := {y | R.root y = R.root c}) C hc rfl
      (fun {_ _} h _ he adj => (R.exterior_eq (off h he) adj).symm.trans he) hxC
    exact off (ComponentCompl.notMem_of_mem hxC) eq hx
  refine ⟨s,fun C => ⟨?_,fun h => apart C h.2 p.start_mem_support h.1,
    fun h => apart C h.2 p.end_mem_support h.1⟩⟩
  rintro ⟨ha,hb⟩
  obtain ⟨na,ha⟩ := ComponentCompl.mem_supp_iff.mp ha
  obtain ⟨nb,hb⟩ := ComponentCompl.mem_supp_iff.mp hb
  obtain ⟨q,hq⟩ := (ConnectedComponent.exact (ha.trans hb.symm)).exists_isPath
  let i : G.induce ({s} : Set V)ᶜ ↪g G := SimpleGraph.Embedding.induce _
  have eq : p = q.map i.toHom := congrArg Subtype.val
    ((hG.isAcyclic.subsingleton_path a b).elim ⟨p,hp⟩ ⟨q.map i.toHom,hq.map i.injective⟩)
  have hs : s ∈ p.support := (R.root c).property
  rw [(congrArg (fun w : G.Walk a b => w.support) eq).trans (Walk.support_map i.toHom q)] at hs
  obtain ⟨y,_,e⟩ := List.mem_map.mp hs
  exact y.property (Set.mem_singleton_iff.mpr (show y.val = s from e))

private theorem mem_lift {S : Set V} {U : Set S} (v : S) :
    v.val ∈ Subtype.val '' U ↔ v ∈ U := by
  constructor
  · rintro ⟨w, hw, he⟩; exact Subtype.ext he ▸ hw
  · exact Set.mem_image_of_mem _

private theorem lift_boundary (U : Set V) {S : Set V} (P : Set S) :
    markedBoundary G U (Subtype.val '' P) ⊆ Subtype.val ''
      ((P ∩ Subtype.val ⁻¹' markedBoundary G U S) ∪ boundary (G.induce S) P) := by
  rintro _ (⟨⟨v, hv, rfl⟩, w, hw, hvw⟩ | ⟨⟨v, hv, rfl⟩, hmark⟩)
  swap
  · exact ⟨v, Or.inl ⟨hv, Or.inr ⟨v.property, hmark⟩⟩, rfl⟩
  refine ⟨v, ?_, rfl⟩
  by_cases hwS : w ∈ S
  · exact Or.inr ⟨hv, ⟨w, hwS⟩, fun h => hw ((mem_lift ⟨w, hwS⟩).2 h), hvw⟩
  · exact Or.inl ⟨hv, Or.inl ⟨v.property, w, hwS, hvw⟩⟩

private theorem boundary_split_subset (U : Set V) {S A B : Set V} {s : V}
    (hA : A ⊆ S) (hi : A ∩ B = {s}) (he : ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v →
      (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    markedBoundary G U A ⊆ insert s (markedBoundary G U S ∩ A) := by
  rintro v (⟨hv, w, hw, hvw⟩ | ⟨hv, hm⟩)
  swap
  · exact Or.inr ⟨Or.inr ⟨hA hv, hm⟩, hv⟩
  by_cases hwS : w ∈ S
  · have hvB : v ∈ B := ((he (hA hv) hwS hvw).resolve_left (fun h => hw h.2)).1
    left
    have hmem : v ∈ A ∩ B := ⟨hv, hvB⟩
    exact Set.mem_singleton_iff.mp (hi ▸ hmem)
  · exact Or.inr ⟨Or.inl ⟨hA hv, w, hwS, hvw⟩, hv⟩

private theorem boundary_split_three [Finite V] (U : Set V) {S A : Set V} {s : V}
    (hS : (markedBoundary G U S).ncard ≤ 2)
    (hA : markedBoundary G U A ⊆ insert s (markedBoundary G U S ∩ A)) :
    (markedBoundary G U A).ncard ≤ 3 :=
  (Set.ncard_le_ncard hA).trans ((Set.ncard_insert_le _ _).trans
    (Nat.add_le_add_right ((Set.ncard_inter_le_ncard_left _ _).trans hS) _))

open Finset
open scoped Classical

/-- Bounds on only the selected trees; the unselected pieces need not be exported. -/
structure Pieces {I : Type*} (U S : Set V) (P : I → Set V) : Prop where
  subset : ∀ i, P i ⊆ S
  connected : ∀ i, (G.induce (P i)).Connected
  marked : ∀ i, (markedBoundary G U (P i)).ncard ≤ 2
  nontrivial : ∀ i, (P i).Nontrivial
  separated : Pairwise fun i j => (P i ∩ P j).Subsingleton

private structure Pool (U S : Set V) (P : Finset (Set V)) : Prop where
  good : ∀ A ∈ P, A ⊆ S ∧ (G.induce A).Connected ∧ (markedBoundary G U A).ncard ≤ 2
  cover : ∀ ⦃x⦄, x ∈ S → ∃ A ∈ P, x ∈ A
  separated : (P : Set (Set V)).Pairwise fun A B => (A ∩ B).Subsingleton

private theorem Pool.singleton {U S : Set V} (conn : (G.induce S).Connected)
    (marks : (markedBoundary G U S).ncard ≤ 2) : Pool G U S {S} := by
  refine ⟨?_, fun x hx => ⟨S,mem_singleton_self _,hx⟩, ?_⟩
  · intro A h; obtain rfl := mem_singleton.mp h; exact ⟨Set.Subset.rfl,conn,marks⟩
  · rw [coe_singleton]; exact Set.pairwise_singleton _ _

private theorem Pool.replace {U S u : Set V} {P Q : Finset (Set V)} (D : Pool G U S P)
    (hu : u ∈ P) (E : Pool G U u Q) : Pool G U S (P.erase u ∪ Q) := by
  refine ⟨?_,?_,?_⟩
  · intro A h
    rcases mem_union.mp h with h | h
    · exact D.good A (mem_of_mem_erase h)
    · obtain ⟨sub,con,marks⟩ := E.good A h
      exact ⟨sub.trans (D.good u hu).1,con,marks⟩
  · intro x hx
    obtain ⟨A,hA,hx⟩ := D.cover hx
    by_cases he : A = u
    · obtain ⟨B,hB,hx⟩ := E.cover (he ▸ hx)
      exact ⟨B,mem_union_right _ hB,hx⟩
    · exact ⟨A,mem_union_left _ (mem_erase.mpr ⟨he,hA⟩),hx⟩
  · rw [coe_union, Set.pairwise_union]
    refine ⟨fun A ha B hb ne => D.separated (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne,
      E.separated,fun A hA B hB _ => ?_⟩
    obtain ⟨ne,hA⟩ := mem_erase.mp hA
    have h := (D.separated hA hu ne).anti (Set.inter_subset_inter_right _ (E.good B hB).1)
    exact ⟨h,by rwa [Set.inter_comm]⟩

private theorem Pool.capacity [Finite V] {U S : Set V} {P : Finset (Set V)} (D : Pool G U S P) :
    S.ncard ≤ ∑ A ∈ P, A.ncard :=
  (Set.ncard_le_ncard (show S ⊆ ⋃ A ∈ P, A from fun x hx => by
    obtain ⟨A,hA,hx⟩ := D.cover hx
    exact Set.mem_iUnion₂.mpr ⟨A,hA,hx⟩)).trans (P.set_ncard_biUnion_le id)

/-- Recut a connected reservoir with at most three marked boundary vertices. -/
private theorem split_three_boundary [Finite V] (U : Set V) {S : Set V}
    (ht : (G.induce S).IsTree) (hB : (markedBoundary G U S).ncard ≤ 3) :
    ∃ Q : Finset (Set V), Q.card ≤ 3 ∧ Pool G U S Q := by
  classical
  let T := G.induce S
  let M : Set S := Subtype.val ⁻¹' markedBoundary G U S
  let _ := Fintype.ofFinite M
  have him : Subtype.val '' M = markedBoundary G U S := by
    rw [Set.image_preimage_eq_inter_range, Subtype.range_coe]
    exact Set.inter_eq_left.mpr (marked_subset G U S)
  obtain ⟨emb⟩ : Nonempty (M ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq,
      ← Set.ncard_image_of_injective M Subtype.val_injective, him]
    exact hB)
  obtain ⟨v⟩ := ht.connected.nonempty
  let mark : Fin 3 → S := Function.extend emb Subtype.val (fun _ => v)
  have mem_mark {x : S} (hx : x ∈ M) : ∃ i, x = mark i :=
    ⟨emb ⟨x,hx⟩, (emb.injective.extend_apply Subtype.val _ ⟨x,hx⟩).symm⟩
  obtain ⟨s,hs⟩ := separate_three T ht (mark 0) (mark 1) (mark 2)
  have merge (C : T.ComponentCompl {s}) (i j : Fin 3)
      (hi : mark i ∈ C) (hj : mark j ∈ C) : i = j := by
    have h := hs C
    fin_cases i <;> fin_cases j <;> first | rfl | grind
  let tag (C : T.ComponentCompl {s}) : Fin 3 :=
    if h : ∃ i, mark i ∈ C then h.choose else 0
  have htag (C : T.ComponentCompl {s}) (i : Fin 3)
      (hi : mark i ∈ C) : tag C = i := by
    have h : ∃ j, mark j ∈ C := ⟨i,hi⟩
    exact (dif_pos h).trans (merge C h.choose i h.choose_spec hi)
  let P (i : Fin 3) := branchPiece T s {C | tag C = i}
  let A (i : Fin 3) := Subtype.val '' P i
  have bound (i) : ((P i ∩ M) ∪ boundary T (P i)).ncard ≤ 2 := by
    have sub : (P i ∩ M) ∪ boundary T (P i) ⊆ {s,mark i} := by
      rintro x (⟨hx, hm⟩ | ⟨hx,y,hy,hxy⟩)
      · rcases hx with h | ⟨C,hC,hxC⟩
        · exact Or.inl h
        · obtain ⟨j,rfl⟩ := mem_mark hm
          exact Or.inr (congrArg mark ((htag C j hxC).symm.trans hC))
      · left
        by_contra hxs
        exact hy (branchPiece_closed T s _ hx hxs (fun e => hy (Or.inl e)) hxy)
    exact (Set.ncard_le_ncard sub).trans (by simpa using Set.ncard_insert_le s ({mark i} : Set S))
  refine ⟨univ.image A, card_image_le.trans (by simp), ⟨?_,?_,?_⟩⟩
  · intro X hX
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    refine ⟨?_,connected_subtype_image G _ (branchPiece_connected T ht.connected s _),
      (Set.ncard_le_ncard (lift_boundary G U (P i))).trans ?_⟩
    · rintro _ ⟨x,_,rfl⟩; exact x.property
    · rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact bound i
  · intro x hx
    let x' : S := ⟨x,hx⟩
    by_cases h : x' = s
    · exact ⟨A 0,mem_image_of_mem _ (mem_univ _),⟨x',Or.inl h,rfl⟩⟩
    · let i := tag (T.componentComplMk (show x' ∉ ({s} : Set S) from h))
      exact ⟨A i,mem_image_of_mem _ (mem_univ _),⟨x',(mem_branchPiece T s _ h).mpr rfl,rfl⟩⟩
  · intro X hX Y hY ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hX
    obtain ⟨j,_,rfl⟩ := mem_image.mp hY
    rw [show A i ∩ A j = Subtype.val '' (P i ∩ P j) from (Set.image_inter Subtype.val_injective).symm]
    apply Set.Subsingleton.image
    apply (Set.subsingleton_singleton (a := s)).anti
    intro x hx
    by_contra h
    exact ne (congrArg A (((mem_branchPiece T s _ h).mp hx.1).symm.trans ((mem_branchPiece T s _ h).mp hx.2)))

/-- Select a piece of the requested size and retain a cover for later requests. -/
private theorem one_prescribed_piece [Finite V] (hG : G.IsTree) (U : Set V) {S : Set V}
    (hS : (G.induce S).Connected) (hB : (markedBoundary G U S).ncard ≤ 2)
    (m : ℕ) (hm : 2 ≤ m) (hmS : m ≤ S.ncard) :
    ∃ (P : Finset (Set V)) (A : Set V), A ∈ P ∧ P.card ≤ 4 ∧ Pool G U S P ∧
      m ≤ A.ncard ∧ A.ncard ≤ 2*m := by
  classical
  by_cases hsmall : S.ncard ≤ 2*m
  · exact ⟨{S},S,mem_singleton_self _,by simp,Pool.singleton G hS hB,hmS,hsmall⟩
  let M := markedBoundary G U S
  obtain ⟨t, hM⟩ : ∃ t : S, (M \ {t.val}).ncard ≤ 1 := by
    rcases M.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · exact ⟨Classical.choice hS.nonempty, by simp [h]⟩
    · refine ⟨⟨v, marked_subset G U S hv⟩, ?_⟩
      have hc := Set.ncard_sdiff_singleton_add_one hv
      change M.ncard ≤ 2 at hB
      change (M \ {v}).ncard ≤ 1
      omega
  obtain ⟨s, A, B, htB, ha, hb, hAl, hAr, hAc, hBc, hu, hi, he⟩ :=
    two_subtree_separator_induced G ⟨hS, hG.isAcyclic.induce S⟩ t m (by omega) (by omega)
  have hgood : (markedBoundary G U A).ncard ≤ 2 := by
    refine (Set.ncard_le_ncard ?_).trans ((Set.ncard_insert_le s (M \ {t.val})).trans (by omega))
    intro v hv
    rcases boundary_split_subset G U ha hi he hv with h | ⟨hvM, hvA⟩
    · exact Or.inl h
    · by_cases h : v = t.val
      · subst v
        have hs : t.val ∈ ({s} : Set V) := hi ▸ (show t.val ∈ A ∩ B from ⟨hvA, htB⟩)
        exact Or.inl (Set.mem_singleton_iff.mp hs)
      · exact Or.inr ⟨hvM, h⟩
  have hb' := boundary_split_subset G U hb ((Set.inter_comm _ _).trans hi)
    (fun _ _ hu hv adj => (he hu hv adj).symm)
  obtain ⟨Q, count, D⟩ := split_three_boundary G U ⟨hBc, hG.isAcyclic.induce B⟩
    (boundary_split_three G U hB hb')
  have subA : A ⊆ S := hu ▸ Set.subset_union_left
  refine ⟨insert A Q,A,mem_insert_self _ _,(card_insert_le _ _).trans (Nat.add_le_add_right count 1),
    ⟨?_,?_,?_⟩,hAl.le,hAr⟩
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact ⟨subA,hAc,hgood⟩
    · obtain ⟨sub,con,marks⟩ := D.good X hX
      exact ⟨sub.trans (hu ▸ Set.subset_union_right),con,marks⟩
  · intro x hx
    rcases (hu.symm ▸ hx : x ∈ A ∪ B) with hx | hx
    · exact ⟨A,mem_insert_self _ _,hx⟩
    · obtain ⟨X,hX,hx⟩ := D.cover hx
      exact ⟨X,mem_insert_of_mem hX,hx⟩
  · rw [coe_insert, Set.pairwise_insert]
    refine ⟨D.separated,fun X hX _ => ?_⟩
    have h : (A ∩ X).Subsingleton :=
      (Set.subsingleton_singleton (a := s)).anti (hi ▸ Set.inter_subset_inter_right _ (D.good X hX).1)
    exact ⟨h,by rwa [Set.inter_comm]⟩

theorem prescribed_pieces [Finite V] (hG : G.IsTree) (U : Set V)
    {I : Type*} [Fintype I] (m : I → ℕ) (hm : ∀ i, 2 ≤ m i)
    {S : Set V} (hS : (G.induce S).Connected) (hB : (markedBoundary G U S).ncard ≤ 2)
    (hcap : 4 * (∑ i, m i) ≤ S.ncard) :
    ∃ P : I → Set V, Pieces G U S P ∧ ∀ i, m i ≤ (P i).ncard ∧ (P i).ncard ≤ 2*m i := by
  classical
  have build (t : Finset I) : ∃ (P : Finset (Set V)) (f : I → Set V),
      P.card ≤ 3*t.card+1 ∧ Pool G U S P ∧ Set.InjOn f ↑t ∧
      ∀ i ∈ t, f i ∈ P ∧ m i ≤ (f i).ncard ∧ (f i).ncard ≤ 2*m i := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨{S},fun _ => S,by simp,Pool.singleton G hS hB,by simp,by simp⟩
      obtain ⟨a,ha,least⟩ := t.exists_min_image m ht
      let s := t.erase a
      have fresh : a ∉ s := notMem_erase a t
      have add : insert a s = t := insert_erase ha
      obtain ⟨P,f,count,D,inj,hf⟩ := ih s (erase_ssubset ha)
      let X := s.image f
      have subX : X ⊆ P := by
        intro A hA; obtain ⟨i,hi,rfl⟩ := mem_image.mp hA; exact (hf i hi).1
      have remCount : (P \ X).card ≤ 2*s.card+1 := by
        have h := card_sdiff_add_card_eq_card subX
        rw [card_image_of_injOn inj] at h
        omega
      have occupied : ∑ A ∈ X, A.ncard ≤ 2*∑ i ∈ s, m i := by
        rw [mul_sum, sum_image inj]
        exact sum_le_sum fun i hi => (hf i hi).2.2
      have room : ∃ u ∈ P \ X, m a ≤ u.ncard := by
        by_contra! small
        have rem : ∑ A ∈ P \ X, A.ncard < (2*s.card+1)*m a := calc
          _ ≤ ∑ _ ∈ P \ X, (m a-1) := sum_le_sum fun A hA => Nat.le_pred_of_lt (small A hA)
          _ ≤ (2*s.card+1)*(m a-1) := by simpa using Nat.mul_le_mul_right (m a-1) remCount
          _ < _ := Nat.mul_lt_mul_of_pos_left (by have := hm a; omega) (by omega)
        have sum := sum_sdiff subX (f := Set.ncard)
        have mass := D.capacity
        have order := sum_le_sum (s := s) (f := fun _ => m a) (g := m)
          (fun i hi => least i (mem_of_mem_erase hi))
        simp only [sum_const, smul_eq_mul] at order
        have used := sum_le_univ_sum_of_nonneg (s := insert a s) (f := m) (fun _ => Nat.zero_le _)
        rw [sum_insert fresh] at used
        have budget : 2*(∑ i ∈ s, m i)+(2*s.card+1)*m a ≤ S.ncard := by
          rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
          omega
        omega
      obtain ⟨u,hu,fit⟩ := room
      obtain ⟨hu,hunused⟩ := mem_sdiff.mp hu
      obtain ⟨Q,A,hA,countQ,E,hlo,hhi⟩ := one_prescribed_piece G hG U (D.good u hu).2.1 (D.good u hu).2.2 (m a) (hm a) fit
      have old {i} (hi : i ∈ s) : f i ∈ P.erase u :=
        mem_erase.mpr ⟨(fun eq => hunused (mem_image.mpr ⟨i,hi,eq⟩)),(hf i hi).1⟩
      have away {i} (hi : i ∈ s) : f i ≠ A := by
        intro eq
        have h := (D.separated (hf i hi).1 hu (mem_erase.mp (old hi)).1).anti
          (Set.inter_subset_inter_right (f i) (E.good A hA).1)
        rw [eq,Set.inter_self] at h
        have := Set.ncard_le_one_iff_subsingleton.mpr h
        have := hm a
        omega
      rw [← add]
      refine ⟨P.erase u ∪ Q,Function.update f a A,?_,Pool.replace G D hu E,?_,?_⟩
      · have c := (card_union_le (P.erase u) Q)
        have d := card_erase_add_one hu
        rw [card_insert_of_notMem fresh]; omega
      · rw [coe_insert, Set.injOn_insert fresh]
        have keep (i) (hi : i ∈ s) : Function.update f a A i = f i :=
          Function.update_of_ne (by intro e; exact fresh (e ▸ hi)) _ _
        refine ⟨fun i hi j hj e => inj hi hj (by rwa [keep i hi,keep j hj] at e),?_⟩
        rintro ⟨i,hi,e⟩
        rw [keep i hi,Function.update_self] at e
        exact away hi e
      · intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simpa only [Function.update_self] using And.intro (mem_union_right (P.erase u) hA) ⟨hlo,hhi⟩
        · rw [Function.update_of_ne (by intro e; exact fresh (e ▸ hi))]
          exact ⟨mem_union_left _ (old hi),(hf i hi).2⟩
  obtain ⟨P,f,_,D,inj,hf⟩ := build univ
  have mem (i : I) := (hf i (mem_univ i)).1
  exact ⟨f,⟨fun i => (D.good _ (mem i)).1,fun i => (D.good _ (mem i)).2.1,
    fun i => (D.good _ (mem i)).2.2,
    fun i => Set.one_lt_ncard_iff_nontrivial.mp ((hm i).trans (hf i (mem_univ i)).2.1),
    fun i j ne => D.separated (mem i) (mem j)
      (fun e => ne (inj (mem_univ i) (mem_univ j) e))⟩,fun i => (hf i (mem_univ i)).2⟩

end Erdos743.TreePrescribedPieces

namespace Erdos743.CoverEndSourcePrep

open SimpleGraph TreePrescribedPieces

variable {V : Type*} (T : SimpleGraph V)

/-- The unmarked leaves of a piece with no neighbour outside that piece. -/
def nonconnectorLeaves (U S : Set V) : Set V :=
  {x | x ∈ S ∧ x ∉ markedBoundary T U S ∧ ∃! y, T.Adj x y}

noncomputable abbrev leafCount (U S : Set V) : ℕ := (nonconnectorLeaves T U S).ncard

theorem markedBoundary_subset (U S : Set V) : markedBoundary T U S ⊆ S :=
  fun _ h => h.elim (fun h => h.1) (fun h => h.1)

theorem mark_mem_boundary (U S : Set V) {v : V} (hv : v ∈ S) (hu : v ∈ U) :
    v ∈ markedBoundary T U S := Or.inr ⟨hv, hu⟩

theorem markedBoundary_restrict {U A S : Set V} (hAS : A ⊆ S) :
    A ∩ markedBoundary T U S ⊆ markedBoundary T U A := by
  rintro x ⟨hx, hb | hb⟩
  · obtain ⟨-, y, hy, hxy⟩ := hb
    exact Or.inl ⟨hx, y, fun h => hy (hAS h), hxy⟩
  · exact Or.inr ⟨hx, hb.2⟩

/-- A vertex shared by two selected trees is a connector of both. -/
theorem overlap_mem_markedBoundary (U : Set V) {S : Set V}
    {J : Type*} {P : J → Set V} (D : Pieces T U S P) {i j : J}
    (hij : i ≠ j) {x : V} (hxi : x ∈ P i) (hxj : x ∈ P j) :
    x ∈ markedBoundary T U (P i) := by
  let : Nontrivial (P j) := (D.nontrivial j).coe_sort
  obtain ⟨y, hxy⟩ := (D.connected j).preconnected.exists_adj_of_nontrivial ⟨x, hxj⟩
  have hxy' : T.Adj x y.val := hxy
  exact Or.inl ⟨hxi, y.val,
    fun hy => hxy'.ne (D.separated hij ⟨hxi, hxj⟩ ⟨hy, y.property⟩), hxy'⟩

theorem adj_mem_of_nonconnector {U S : Set V} {x y : V} (hx : x ∈ S)
    (hb : x ∉ markedBoundary T U S) (hxy : T.Adj x y) : y ∈ S := by
  by_contra hy
  exact hb (Or.inl ⟨hx, y, hy, hxy⟩)

/-- For a nonconnector, the degree-one predicate is the same in the ambient
tree and the induced piece. -/
theorem mem_nonconnectorLeaves_iff {U S : Set V} (x : S) :
    x.val ∈ nonconnectorLeaves T U S ↔
      x.val ∉ markedBoundary T U S ∧ ∃! y, (T.induce S).Adj x y := by
  constructor
  · rintro ⟨hx, hb, y, hy, huniq⟩
    exact ⟨hb, ⟨y, adj_mem_of_nonconnector T hx hb hy⟩, hy,
      fun z hz => Subtype.ext (huniq z.val hz)⟩
  · rintro ⟨hb, y, hy, huniq⟩
    refine ⟨x.property, hb, y.val, hy, fun z hz => ?_⟩
    exact congrArg Subtype.val (huniq ⟨z, adj_mem_of_nonconnector T x.property hb hz⟩ hz)

theorem nonconnectorLeaves_mono {U A S : Set V} (hsub : A ⊆ S) :
    nonconnectorLeaves T U A ⊆ nonconnectorLeaves T U S := by
  rintro x ⟨hx, hb, hu⟩
  refine ⟨hsub hx, ?_, hu⟩
  rintro (⟨-, y, hy, hxy⟩ | ⟨-, hxU⟩)
  · exact hy (hsub (adj_mem_of_nonconnector T hx hb hxy))
  · exact hb (Or.inr ⟨hx, hxU⟩)

/-- A nonconnector leaf belongs to at most one nonsingleton piece. In
particular it cannot be charged twice in the gap count. -/
theorem sum_leafCount_le [Finite V] {U S : Set V} {I : Type*} [Fintype I]
    {P : I → Set V} (D : Pieces T U S P) :
    (∑ i, leafCount T U (P i)) ≤ leafCount T U S := by
  classical
  have hdis : Pairwise (fun i j : I => Disjoint (nonconnectorLeaves T U (P i))
      (nonconnectorLeaves T U (P j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro x ⟨hxi, hbi, y, hxy, -⟩ ⟨hxj, hbj, -⟩
    exact hxy.ne (D.separated hij ⟨hxi, hxj⟩
      ⟨adj_mem_of_nonconnector T hxi hbi hxy, adj_mem_of_nonconnector T hxj hbj hxy⟩)
  have hsub : (⋃ i, nonconnectorLeaves T U (P i)) ⊆ nonconnectorLeaves T U S := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact nonconnectorLeaves_mono T (D.subset i) hi
  have hcard := Set.ncard_iUnion_of_finite
    (fun i => (nonconnectorLeaves T U (P i)).toFinite) hdis
  rw [finsum_eq_sum_of_fintype] at hcard
  rw [← hcard]
  exact Set.ncard_le_ncard hsub

/-- Two outer pieces with an ordered leaf count and the requested gap pieces. -/
structure SourceLayout {I : Type*} [Fintype I] (U : Set V) (n : ℕ) (m : I → ℕ) where
  P : Fin 2 → Set V
  pieces : Pieces T U Set.univ P
  size₁ : n ≤ 1000 * (P 0).ncard ∧ 100 * (P 0).ncard ≤ n
  size₂ : n ≤ 1000 * (P 1).ncard ∧ 100 * (P 1).ncard ≤ n
  leaf_order : leafCount T U (P 0) ≤ leafCount T U (P 1)
  Q : I → Set V
  gap_pieces : Pieces T U (P 0) Q
  gap_size : ∀ i, 1000000 * (m i + 1) ≤ (Q i).ncard
  gap_leaf_budget : (∑ i, leafCount T U (Q i)) ≤ leafCount T U (P 0)

namespace SourceLayout

variable {T} {I : Type*} [Fintype I] {U : Set V} {n : ℕ} {m : I → ℕ}
  (L : SourceLayout T U n m)

abbrev F₁ : Set V := L.P 0
abbrev F₂ : Set V := L.P 1
abbrev gapPiece (i : I) : Set V := L.Q i
abbrev gapConnector (i : I) : Set V := markedBoundary T U (L.gapPiece i)
def gapInterior (i : I) : Set V := L.gapPiece i \ L.gapConnector i

/-- Pre-embed only the vertices that are not interiors of requested end
pieces. -/
def gapSeed : Set V :=
  U ∪ markedBoundary T U L.F₂ ∪ (L.F₁ \ ⋃ i, L.gapInterior i)

theorem gapSeed_inter (i : I) : L.gapSeed ∩ L.gapPiece i = L.gapConnector i := by
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    have hx₁ : x ∈ L.F₁ := L.gap_pieces.subset i hxi
    rcases hx with (hx | hx) | ⟨-, hx⟩
    · exact mark_mem_boundary T U _ hxi hx
    · have hx₂ : x ∈ L.F₂ := markedBoundary_subset T U _ hx
      have hf := overlap_mem_markedBoundary T U L.pieces (by decide : (0 : Fin 2) ≠ 1) hx₁ hx₂
      exact markedBoundary_restrict T (L.gap_pieces.subset i) ⟨hxi, hf⟩
    · by_contra h
      exact hx (Set.mem_iUnion.mpr ⟨i, hxi, h⟩)
  · intro hx
    have hxi : x ∈ L.gapPiece i := markedBoundary_subset T U _ hx
    refine ⟨Or.inr ⟨L.gap_pieces.subset i hxi, ?_⟩, hxi⟩
    intro h
    obtain ⟨j, hxj, hnj⟩ := Set.mem_iUnion.mp h
    by_cases he : j = i
    · exact hnj (he.symm ▸ hx)
    · exact hnj (overlap_mem_markedBoundary T U L.gap_pieces he hxj hxi)

theorem gapSeed_union :
    L.gapSeed ∪ (⋃ i, L.gapPiece i) = U ∪ markedBoundary T U L.F₂ ∪ L.F₁ := by
  ext x
  constructor
  · rintro (((h | h) | ⟨h, -⟩) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact Or.inr (L.gap_pieces.subset i hi)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · by_cases hx : x ∈ ⋃ i, L.gapInterior i
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi.1⟩)
      · exact Or.inl (Or.inr ⟨h, hx⟩)

theorem gapSeed_ncard_le [Finite V] (hU : U.ncard ≤ 2) :
    L.gapSeed.ncard ≤ L.F₁.ncard + 4 := by
  have hsub : L.gapSeed ⊆ U ∪ markedBoundary T U L.F₂ ∪ L.F₁ := by
    rintro x (hx | ⟨hx, -⟩)
    · exact Or.inl hx
    · exact Or.inr hx
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  have hU₂ := Set.ncard_union_le U (markedBoundary T U L.F₂)
  have h₂ : (markedBoundary T U L.F₂).ncard ≤ 2 := L.pieces.marked 1
  omega

end SourceLayout

/-- Source-side preparation for JM §6.5. `m` is the vector of host colour class
sizes; the budget is precisely the bound derived from the lower size of the
first small piece. No host graph or embedding enters this construction. -/
theorem source_layout [Finite V] (hT : T.IsTree) {I : Type*} [Fintype I] (U : Set V)
    (n : ℕ) (hn : 2000 ≤ n) (hsize : 99 * n ≤ 100 * Nat.card V) (hU : U.ncard ≤ 2)
    (m : I → ℕ) (hbudget : 150000000000 * (∑ i, (m i + 1)) ≤ n) :
    Nonempty (SourceLayout T U n m) := by
  classical
  have hu : (markedBoundary T U Set.univ).ncard ≤ 2 := by simpa using hU
  have hconn : (T.induce (Set.univ : Set V)).Connected :=
    (SimpleGraph.induceUnivIso T).connected_iff.mpr hT.connected
  let M := (n + 999) / 1000
  obtain ⟨F, DF, sizes⟩ := prescribed_pieces T hT U (fun _ : Fin 2 => M)
    (fun _ => by dsimp [M]; omega) hconn hu (by rw [Set.ncard_univ, Fin.sum_univ_two]; dsimp [M]; omega)
  have hsmall (i : Fin 2) : n ≤ 1000 * (F i).ncard ∧ 100 * (F i).ncard ≤ n := by
    obtain ⟨lo,hi⟩ := sizes i
    dsimp [M] at lo hi
    omega
  let e : Fin 2 ≃ Fin 2 :=
    if leafCount T U (F 0) ≤ leafCount T U (F 1) then Equiv.refl _
    else Equiv.swap 0 1
  have hsort : leafCount T U (F (e 0)) ≤ leafCount T U (F (e 1)) := by
    dsimp only [e]
    split_ifs with h
    · exact h
    · have h' : leafCount T U (F 1) ≤ leafCount T U (F 0) :=
        le_of_not_ge h
      simpa using h'
  let req (i : I) := 1000000 * (m i + 1)
  have hcap : 4 * (∑ i, req i) ≤ (F (e 0)).ncard := by
    simp only [req, ← Finset.mul_sum, ← Nat.mul_assoc]
    norm_num
    have h := (hsmall (e 0)).1
    omega
  obtain ⟨Q,DQ,hw⟩ := prescribed_pieces T hT U req (fun i => by dsimp [req]; omega)
    (DF.connected (e 0)) (DF.marked (e 0)) hcap
  exact ⟨⟨F ∘ e, ⟨fun i => DF.subset (e i),fun i => DF.connected (e i),fun i => DF.marked (e i),
    fun i => DF.nontrivial (e i),fun i j ne => DF.separated (e.injective.ne ne)⟩, hsmall (e 0), hsmall (e 1), hsort,
    Q, DQ, fun i => (hw i).1, sum_leafCount_le T DQ⟩⟩

theorem source_layout_of_total [Finite V] (hT : T.IsTree) {I : Type*} [Fintype I]
    (U : Set V) (n r : ℕ) (hn : 2000 ≤ n) (hsize : 99 * n ≤ 100 * Nat.card V)
    (hU : U.ncard ≤ 2) (m : I → ℕ) (hm : (∑ i, m i) ≤ r)
    (hI : Fintype.card I ≤ r) (hr : 300000000000 * r ≤ n) :
    Nonempty (SourceLayout T U n m) := by
  apply source_layout T hT U n hn hsize hU m
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_one]
  omega

end Erdos743.CoverEndSourcePrep

namespace Erdos743.HostDegreeBudget
open SimpleGraph Finset BarePaths
open scoped Classical

/-- A connected induced subtree has no more leaves than the ambient tree. -/
theorem subtree_leaves {U : Type*} [Fintype U] [DecidableEq U] {T : SimpleGraph U} [DecidableRel T.Adj]
    (tree : T.IsTree) (P : Set U) [Fintype P] [DecidableRel (T.induce P).Adj] (piece : (T.induce P).IsTree) :
    (leafVertices (T.induce P)).card ≤ (leafVertices T).card := by
  classical
  cases subsingleton_or_nontrivial P with
  | inl h =>
    simp [leafVertices]
  | inr h =>
    let : Nontrivial U := (show Function.Injective (Subtype.val : P → U) from Subtype.val_injective).nontrivial
    rw [leaves_eq_surplus _ piece,leaves_eq_surplus _ tree]
    apply Nat.add_le_add_left
    let j : P ↪ U := Function.Embedding.subtype _
    calc
      _ ≤ ∑ x : P, (T.degree x.val - 2) := sum_le_sum fun x _ => Nat.sub_le_sub_right (by
        rw [degree_eq_ncard, degree_eq_ncard, ← Set.ncard_image_of_injective _ (@Subtype.val_injective _ P)]
        exact Set.ncard_le_ncard (by rintro _ ⟨v,hv,rfl⟩; exact hv)) 2
      _ = ∑ x ∈ univ.map j, (T.degree x - 2) := (sum_map univ j (fun x => T.degree x - 2)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)

end Erdos743.HostDegreeBudget

/- One numerical hierarchy for the ranked source sizes, end pools, and protected completion. -/

namespace Erdos743.OrderedScale

open scoped Classical

abbrev L : ℕ := 100000000
abbrev D : ℕ := 1000000000000000
lemma cover_source {n s : ℕ} (fit : D*s ≤ n) : 300000000000*s ≤ n := by dsimp [D] at fit; omega

lemma end_order {n s k a b f : ℕ} (fit : D*s ≤ n)
    (hk : n ≤ k+2*s) (ha : a ≤ 4*s+2) (hb : b ≤ 4*s) (hF : k ≤ f+a+b) (hs : 0 < s) :
    99*n ≤ 100*f := by dsimp [D] at fit; omega

/-- The protected-degree threshold is strictly above the reserve budget throughout the sweep. -/
theorem pair_threshold_room {n s i : ℕ} (hs : 0 < s) (fit : OrderedScale.D * s ≤ n) (hi : i ≤ s) :
    400 * (n / OrderedScale.L) + 400 * i + 200 ≤ n := by
  have div := Nat.div_mul_le_self n OrderedScale.L
  dsimp [OrderedScale.D, OrderedScale.L] at *
  omega

end Erdos743.OrderedScale

/- Pad an arbitrary subset of the largest orders to equally many stars and few-leaf trees. -/

namespace Erdos743.OrderPadding

open SimpleGraph
open scoped Classical

lemma filler (k : ℕ) (hk : 2 ≤ k) : ∃ T : SimpleGraph (Fin k), T.IsTree ∧
    (Finset.univ.filter (fun v => T.degree v = 1)).card ≤ 2 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have conn : (pathGraph k).Connected := ⟨pathGraph_preconnected _⟩
  obtain ⟨T, sub, tree⟩ := conn.exists_isTree_le
  refine ⟨T, tree, ?_⟩
  have two (v : Fin k) : T.degree v ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    by_contra! h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    have one {w : Fin k} (hw : w ∈ T.neighborFinset v) := pathGraph_adj.mp (sub ((mem_neighborFinset ..).mp hw))
    have ha' := one ha; have hb' := one hb; have hc' := one hc
    simp only [← Fin.val_ne_iff] at hab hac hbc
    omega
  have bound : ∑ v : Fin k, (T.degree v + if T.degree v = 1 then 1 else 0) ≤ ∑ _v : Fin k, 2 := by
    apply Finset.sum_le_sum; intro v _; have := two v; split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_boole, T.sum_degrees_eq_twice_card_edges] at bound
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_id] at bound
  have h := tree.card_edgeFinset
  rw [Fintype.card_fin] at h
  omega

lemma balanced {n r s : ℕ} (rs : r ≤ s) (sn : 2*s ≤ n) (P B : Finset ℕ)
    (disj : Disjoint P B) (range : ∀ k ∈ P ∪ B, 2 ≤ k ∧ k ≤ n ∧ n < k+r) :
    ∃ Q Z : Finset ℕ, P ⊆ Q ∧ B ⊆ Z ∧ Disjoint Q Z ∧ Q ∪ Z = Finset.Ioc (n-2*s) n ∧ Q.card = s ∧ Z.card = s := by
  let I := Finset.Ioc (n-2*s) n
  let J := Finset.Ioc (n-r) n
  have jsub : P ∪ B ⊆ J := by intro k hk; have h := range k hk; exact Finset.mem_Ioc.mpr ⟨by omega, h.2.1⟩
  have isub : J ⊆ I := by intro k hk; obtain ⟨lo,hi⟩ := Finset.mem_Ioc.mp hk; exact Finset.mem_Ioc.mpr ⟨by omega, hi⟩
  have jp : P ⊆ J := Finset.union_subset_iff.mp jsub |>.1
  have jb : B ⊆ J := Finset.union_subset_iff.mp jsub |>.2
  have pi := jp.trans isub
  have ic : I.card = 2*s := by dsimp [I]; rw [Nat.card_Ioc]; omega
  have jc : J.card ≤ r := by dsimp [J]; rw [Nat.card_Ioc]; omega
  have fit : s ≤ (I \ P).card := by rw [Finset.card_sdiff_of_subset pi, ic]; have := Finset.card_le_card jp; omega
  have bsub : B ⊆ I \ P := fun k hk => Finset.mem_sdiff.mpr ⟨isub (jb hk), fun hp => Finset.disjoint_left.mp disj hp hk⟩
  obtain ⟨Z, bz, avail, zsize⟩ := Finset.exists_subsuperset_card_eq bsub ((Finset.card_le_card jb).trans (jc.trans rs)) fit
  have zi := avail.trans Finset.sdiff_subset
  refine ⟨I \ Z, Z, ?_, bz, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset zi, ?_, zsize⟩
  · intro x hx; exact Finset.mem_sdiff.mpr ⟨pi hx, fun hz => (Finset.mem_sdiff.mp (avail hz)).2 hx⟩
  · rw [Finset.card_sdiff_of_subset zi, ic, zsize]; omega

end Erdos743.OrderPadding

/- Restrict a balanced ordered packing to the original orders, without changing host labels. -/

namespace Erdos743.OrderPadding

open SimpleGraph Filter
open scoped Classical

def Balanced (L D N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ s, Odd s → D*s ≤ n → ∀ Q Z : Finset ℕ, Disjoint Q Z →
    Q ∪ Z = Finset.Ioc (n-2*s) n → Q.card = s → Z.card = s →
    ∀ U : (k : ℕ) → SimpleGraph (Fin k),
      (∀ k ∈ Q, (U k).IsTree ∧ (Finset.univ.filter (fun v => (U k).degree v = 1)).card ≤ n/L) →
      ∃ (F : ℕ → SimpleGraph (Fin n)) (C : ℕ → Fin n),
        (∀ k ∈ Q, ∃ f : Fin k ↪ Fin n, F k = (U k).map f) ∧
        (Q : Set ℕ).Pairwise (fun i j => Disjoint (F i) (F j)) ∧ Set.InjOn C (Z : Set ℕ) ∧
        (∀ v, n/5 ≤ ((Q.sup F)ᶜ.neighborSet v).ncard) ∧
        ∀ i ∈ Z, i-1 ≤ (Finset.univ.filter (fun v => (Q.sup F)ᶜ.Adj (C i) v ∧ C i < v)).card

lemma balanced_implies_h1 {L D N : ℕ} (hL : 2 ≤ L) (pack : Balanced L D N) :
    OMA.R_Erdos743_erdos_743_variants_largest_trees_R1.H1 := by
  let K := max D 4
  have hD : D ≤ K := le_max_left ..
  have hK : 4 ≤ K := le_max_right ..
  refine ⟨L, 3*K, hL, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (max N (max K (2*L)))] with n hn
  have hN : N ≤ n := (le_max_left ..).trans hn
  have nK : K ≤ n := (le_max_left ..).trans ((le_max_right ..).trans hn)
  have nL : 2*L ≤ n := (le_max_right ..).trans ((le_max_right ..).trans hn)
  intro r hr P B disj range T few
  let s := 2*r+1
  have small : K*s ≤ n := by
    by_cases hz : r = 0
    · simpa [s, hz] using nK
    · have le : s ≤ 3*r := by dsimp [s]; omega
      exact (Nat.mul_le_mul_left K le).trans (by simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using hr)
  have four := (Nat.mul_le_mul_right s hK).trans small
  obtain ⟨Q, Z, pq, bz, sep, orders, qs, zs⟩ := balanced (show r ≤ s by dsimp [s]; omega) (by omega : 2*s ≤ n) P B disj range
  let U (k : ℕ) := if k ∈ P then T k else if h : 2 ≤ k then (filler k h).choose else ⊥
  have orig (k) (hk : k ∈ P) : U k = T k := by simp only [U, if_pos hk]
  have inputs (k) (hk : k ∈ Q) : (U k).IsTree ∧ (Finset.univ.filter (fun v => (U k).degree v = 1)).card ≤ n/L := by
    by_cases hp : k ∈ P
    · rw [orig k hp]; exact few k hp
    · have hkr : k ∈ Finset.Ioc (n-2*s) n := orders ▸ Finset.mem_union_left Z hk
      have l := (Finset.mem_Ioc.mp hkr).1
      have sPos : 0 < s := Nat.succ_pos _
      have h2 : 2 ≤ k := by omega
      have b := (filler k h2).choose_spec
      rw [show U k = (filler k h2).choose by simp only [U, if_neg hp, dif_pos h2]]
      exact ⟨b.1, b.2.trans ((Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr nL)⟩
  obtain ⟨F, C, full, pairs, inj, degree, right⟩ := pack n hN s ⟨r,rfl⟩ ((Nat.mul_le_mul_right s hD).trans small) Q Z sep orders qs zs U inputs
  have residual : (Q.sup F)ᶜ ≤ (P.sup F)ᶜ := compl_le_compl (Finset.sup_mono pq)
  refine ⟨F,C,?_,fun _ hi _ hj ne => pairs (pq hi) (pq hj) ne,inj.mono bz,?_,?_⟩
  · intro k hk; rw [← orig k hk]; exact full k (pq hk)
  · intro v; exact (degree v).trans (Set.ncard_le_ncard (fun _ hw => residual hw))
  · intro i hi; apply (right i (bz hi)).trans; apply Finset.card_le_card
    intro v hv; obtain ⟨hm, adj, lt⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hm, residual adj, lt⟩

end Erdos743.OrderPadding

namespace Erdos743.DirectReserve

open Finset SimpleGraph OrderedLayout InitialRanked StarCompletion GoodSequence RankedInput
open scoped Classical

private theorem transfer {U : Family} {a k n : ℕ} (e : a = k) (f : Fin a ↪ Fin n) :
    ∃ f' : Fin k ↪ Fin n, (U a).map f = (U k).map f' := by
  subst k
  exact ⟨f, rfl⟩

theorem finish {n s h : ℕ} {Q Z : Finset ℕ} (sep : Disjoint Q Z)
    (orders : Q ∪ Z = Ioc (n-2*s) n) (U : Family)
    (S := signs n s Z) (labels : S = signs n s Z) {hp : (univ \ S).card = 2*h+1}
    {seed : Initial n S hp U} (g : GoodPrefix hp U seed h le_rfl)
    (room : 20*(n/100+2*(2*h+1)+S.card) ≤ n) :
    ∃ (F : ℕ → SimpleGraph (Fin n)) (C : ℕ → Fin n),
      (∀ k ∈ Q, ∃ f : Fin k ↪ Fin n, F k = (U k).map f) ∧
      (Q : Set ℕ).Pairwise (fun i j => Disjoint (F i) (F j)) ∧ Set.InjOn C (Z : Set ℕ) ∧
      (∀ v, n/5 ≤ ((Q.sup F)ᶜ.neighborSet v).ncard) ∧
      ∀ i ∈ Z, i-1 ≤ (univ.filter (fun v => (Q.sup F)ᶜ.Adj (C i) v ∧ C i < v)).card := by
  classical
  let rank (k : ℕ) (hk : k ∈ Q ∪ Z) : Fin (2*s) := ⟨n-k, by
    have := mem_Ioc.mp (orders ▸ hk); omega⟩
  have order (k) (hk : k ∈ Q ∪ Z) : n - (rank k hk).val = k :=
    Nat.sub_sub_self (mem_Ioc.mp (orders ▸ hk)).2
  have entry (B : Finset (Fin (2*s))) (k) (hk : k ∈ Q ∪ Z) (ha : rank k hk ∈ B) :
      ∃ j : Fin B.card, n-(B.orderEmbOfFin rfl j).val = k := by
    let e := B.orderIsoOfFin rfl
    exact ⟨e.symm ⟨_,ha⟩, (congrArg (fun a : B => n-a.val.val) (e.apply_symm_apply ⟨_,ha⟩)).trans (order k hk)⟩
  have path (k) (hk : k ∈ Q) : ∃ j : PathIndex S, kind n S j = k := by
    refine entry (univ \ S) k (mem_union_left _ hk) (mem_sdiff.mpr ⟨mem_univ _, ?_⟩)
    rw [labels]
    intro hm
    exact disjoint_left.mp sep hk (order k (mem_union_left _ hk) ▸ (mem_filter.mp hm).2)
  have star (k) (hk : k ∈ Z) : ∃ j : Fin S.card, n - (OrderedH1.starRank S j).val = k := by
    refine entry S k (mem_union_right _ hk) ?_
    rw [labels]
    exact mem_filter.mpr ⟨mem_univ _, (order k (mem_union_right _ hk)).symm ▸ hk⟩
  have fit (j : PathIndex S) : j ∈ stages S h := mem_stages.mpr (hp ▸ j.isLt)
  let F (k : ℕ) := if hk : k ∈ Q then g.graphs (path k hk).choose else ⊥
  let c := center S (show S.card ≤ n by omega)
  let C (k : ℕ) : Fin n := if hk : k ∈ Z then c (star k hk).choose else ⟨0, by omega⟩
  have sub : Q.sup F ≤ g.completed := Finset.sup_le fun k hk => by
    rw [show F k = _ from dif_pos hk]; exact g.copy_le (fit _)
  refine ⟨F, C, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨e, eq⟩ := g.packing.realized _ (fit (path k hk).choose)
    rw [show F k = _ from dif_pos hk, eq]
    exact transfer (U := U) (path k hk).choose_spec e
  · intro k hk l hl ne; rw [show F k = _ from dif_pos hk, show F l = _ from dif_pos hl]
    apply g.packing.disjoint (fit _) (fit _)
    exact fun eq => ne ((path k hk).choose_spec.symm.trans ((congrArg (kind n S) eq).trans (path l hl).choose_spec))
  · intro k hk l hl eq
    rw [show C k = _ from dif_pos hk, show C l = _ from dif_pos hl] at eq
    exact (star k hk).choose_spec.symm.trans ((congrArg (fun j => n-(OrderedH1.starRank S j).val) (c.injective eq)).trans (star l hl).choose_spec)
  · intro v
    have hd := (OrderedGoodStep.crossDegree_mono (le_sup_left : g.completed ≤ g.occupied) _ v).trans
      (g.globalF6 v)
    have ht := GoodTerminal.degree_le_crossDegree_add g.completed (show S.card ≤ n by omega) v
    have hc : n/5 ≤ g.completedᶜ.degree v := by rw [degree_compl, Fintype.card_fin]; omega
    exact (hc.trans_eq (Set.ncard_eq_toFinset_card' _).symm).trans
      (Set.ncard_le_ncard fun _ hw => (compl_le_compl sub) hw)
  · intro k hk
    let i := (star k hk).choose
    let m := prefixCount S i
    have quota : Largest743.OrderedStage.rightDegree g.completed (c i) ≤ m :=
      (g.quota (c i) i.isLt).trans (min_le_right ..)
    have split : (c i).val + m = (OrderedH1.starRank S i).val := OrderedH1.pathPrefixCount_rank_sum S i
    have value : n-(OrderedH1.starRank S i).val = k := (star k hk).choose_spec
    have bound := (mem_Ioc.mp (orders ▸ mem_union_right Q hk)).2
    have fitRank : (OrderedH1.starRank S i).val ≤ n := by
      have hc := card_sdiff_add_card_eq_card (subset_univ S)
      rw [hp, card_univ, Fintype.card_fin] at hc
      have := (OrderedH1.starRank S i).isLt
      omega
    have free := OrderedH1.rightDegree_compl_reserve _ _ m k (by omega) bound quota
    rw [show C k = c i from dif_pos hk]
    exact free.trans (Finset.card_le_card fun w hw => by
      obtain ⟨adj, lt⟩ := Largest743.OrderedStage.mem_rightNeighbors.mp hw
      exact mem_filter.mpr ⟨mem_univ _, (compl_le_compl sub) adj, lt⟩)

end Erdos743.DirectReserve

/- The only remaining input to the ordered packing is extension of an actual pair prefix. -/

namespace Erdos743.Outer743

open Finset SimpleGraph OrderedScale RankedInput InitialRanked GoodSequence
open StarCompletion (PathIndex)
open scoped Classical

/-- Extend one prefix that already packs its assigned trees, at one fixed size cutoff. -/
def PairExtension (N : ℕ) : Prop :=
  ∀ {n s h : ℕ}, N ≤ n → 2*L ≤ n → D*s ≤ n → s = 2*h+1 →
    ∀ (S : Finset (Fin (2*s))), S.card = s → ∀ (hp : (univ \ S).card = 2*h+1)
    (U : Family) (src : Sources n s h S hp U),
    (∀ i : PathIndex S, (U (kind n S i)).IsTree ∧
      (BarePaths.leafVertices (U (kind n S i))).card ≤ n/L) →
    ∀ b (hb : b < h) (old : GoodPrefix hp U src.seed b hb.le), Nonempty (PairUpdate old hb)

lemma h1_of_extension {N : ℕ} (ext : PairExtension N) :
    OMA.R_Erdos743_erdos_743_variants_largest_trees_R1.H1 := by
  apply OrderPadding.balanced_implies_h1 (L := L) (D := D) (N := max N (2*L)) (by decide)
  intro n hn s hs hfit Q Z hsep hu _ hZ U trees
  obtain ⟨h,oh⟩ := hs
  have hn₀ := (le_max_left ..).trans hn
  have hn₁ := (le_max_right ..).trans hn
  have room : 200*s ≤ n := (Nat.mul_le_mul_right s (by decide : 200 ≤ D)).trans hfit
  let S := signs n s Z
  obtain ⟨sc,_,inQ⟩ := ranks (by omega : 2*s ≤ n) Q Z hsep hu hZ
  obtain ⟨hp,⟨src⟩⟩ := sources oh room hsep hu hZ U (fun k hk => (trees k hk).1)
  have inputs (i : PathIndex S) : (U (kind n S i)).IsTree ∧
      (BarePaths.leafVertices (U (kind n S i))).card ≤ n/L := trees _ (inQ i)
  have deg (i : PathIndex S) (v : Fin (kind n S i)) : (U (kind n S i)).degree v ≤ n/L := by
    have hj := (OrderedH1.pathRank S i).isLt
    have hh : 1 < kind n S i := by dsimp [kind]; omega
    let : Nontrivial (Fin (kind n S i)) := Fin.nontrivial_iff_two_le.mpr hh
    exact (HostDegreeBudget.source_degree_le_leaves _ (inputs i).1 v).trans (inputs i).2
  have hd : n/L + n/L ≤ n/200 := by dsimp [L]; omega
  obtain ⟨full⟩ := reach_terminal src.seed
    (base hp (sc.trans oh) (by rw [← oh]) (oh ▸ room) U src.seed (inputs _).1 _ hd deg)
    (ext hn₀ hn₁ hfit oh S sc hp U src inputs)
  have finalRoom : 20*(n/100+2*(2*h+1)+S.card) ≤ n := by
    change (signs n s Z).card = s at sc
    change 20*(n/100+2*(2*h+1)+(signs n s Z).card) ≤ n
    omega
  exact DirectReserve.finish hsep hu U S rfl full finalRoom

end Erdos743.Outer743

/- Host colour classes for the proper and artificial two-piece ends. -/
namespace JMCoverEnd

open Finset SimpleGraph
open scoped Classical

theorem partition_cover_cliques {V : Type*} [DecidableEq V] (G H : SimpleGraph V) (W : Finset V)
    (c : (H.induce (W : Set V)).Coloring (Fin 2))
    (complete : ∀ u v, u ≠ v → G.Adj u v ∨ H.Adj u v) :
    ∃ A B : Finset V, A ∪ B = W ∧ Disjoint A B ∧
      (∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, u ≠ v → G.Adj u v) := by
  classical
  let part (i : Fin 2) := (W.attach.filter fun z => c z = i).image Subtype.val
  have mem (i : Fin 2) (z : V) : z ∈ part i ↔ ∃ hz : z ∈ W, c ⟨z,hz⟩ = i := by
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact ⟨a.property,(mem_filter.mp ha).2⟩
    · rintro ⟨hz,h⟩
      exact mem_image.mpr ⟨⟨z,hz⟩,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩
  have clique (i : Fin 2) (u) (hu : u ∈ part i) (v) (hv : v ∈ part i) (hne : u ≠ v) : G.Adj u v := by
    obtain ⟨hu,eu⟩ := (mem i u).mp hu
    obtain ⟨hv,ev⟩ := (mem i v).mp hv
    have hH (h : H.Adj u v) : (H.induce (W : Set V)).Adj ⟨u,hu⟩ ⟨v,hv⟩ := h
    exact (complete u v hne).resolve_right fun h => c.valid (hH h) (eu.trans ev.symm)
  refine ⟨part 0,part 1,?_,disjoint_left.mpr ?_,clique 0,clique 1⟩
  · apply subset_antisymm (union_subset (fun z h => ((mem 0 z).mp h).1) (fun z h => ((mem 1 z).mp h).1))
    intro z hz
    have col : c ⟨z,hz⟩ = 0 ∨ c ⟨z,hz⟩ = 1 := by generalize c ⟨z,hz⟩ = i; fin_cases i <;> simp
    exact mem_union.mpr (col.imp (fun h => (mem 0 z).mpr ⟨hz,h⟩) (fun h => (mem 1 z).mpr ⟨hz,h⟩))
  · intro z ha hb
    exact (by decide : (0 : Fin 2) ≠ 1) (((mem 0 z).mp ha).2.symm.trans ((mem 1 z).mp hb).2)

end JMCoverEnd

/- Gluing the two embeddings that share the degree-two turnaround of an
artificial end. The graph is the union of the two induced halves; no edge
through their interiors is introduced by the gluing. -/
namespace JMCoverEnd

open Finset SimpleGraph
open scoped Classical

variable {A B V : Type*}

/-- The source-side count of rightward neighbours for an actual map. -/
def rightSet {U : Type*} [LT V] (T : SimpleGraph U) (f : U → V) (u : U) : Set U :=
  {v | T.Adj u v ∧ f u < f v}

end JMCoverEnd

/- The rightmost attachment reserve and the good core-image pool in
Janzer–Montgomery, Lemma 6.4 (arXiv:2403.10515v1). -/
namespace JMCoverEnd

open Finset SimpleGraph
open scoped Classical

/-- Split a finite ordered set by taking precisely its last `q` positions. -/
theorem exists_rightmost_reserve {V : Type*} [LinearOrder V] (S : Finset V)
    (q : ℕ) (hq : q ≤ S.card) : ∃ R ⊆ S, R.card = q ∧
      ∀ y ∈ S \ R, ∀ z ∈ R, y < z := by
  classical
  by_cases hz : q = 0
  · subst q
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  let c : Fin S.card := ⟨S.card - q, by omega⟩
  let e := S.orderEmbOfFin rfl
  let R := (Ici c).map e.toEmbedding
  have hsub : R ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (S.orderIsoOfFin rfl i).2
  refine ⟨R, hsub, ?_, ?_⟩
  · change ((Ici c).map e.toEmbedding).card = q
    rw [card_map, Fin.card_Ici]
    change S.card - (S.card - q) = q
    omega
  · intro y hy z hz
    obtain ⟨i, hi⟩ := (S.orderIsoOfFin rfl).surjective ⟨y, (mem_sdiff.mp hy).1⟩
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hz
    have he : e i = y := congrArg Subtype.val hi
    have hic : i < c := lt_of_not_ge fun h =>
      (mem_sdiff.mp hy).2 (mem_map.mpr ⟨i, mem_Ici.mpr h, he⟩)
    rw [← he]
    exact e.strictMono (hic.trans_le (mem_Ici.mp hj))

end JMCoverEnd

/- Connected source core selection and pendant decomposition for
Janzer–Montgomery, Lemma 6.4. Unlike the earlier use of Lemma 3.4, this step
does not require one pendant piece to contain half the removed vertices. -/
namespace JMCoverEnd

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {T : SimpleGraph V}

/-- A component of the complement of the source core, as a set in the
original source type. -/
def pendantSet (T : SimpleGraph V) (S : Set V)
    (i : (T.induce Sᶜ).ConnectedComponent) : Set V := Subtype.val '' i.supp

theorem pendantSet_disjoint (S : Set V) (i : (T.induce Sᶜ).ConnectedComponent) :
    Disjoint S (pendantSet T S i) := by
  apply Set.disjoint_left.mpr
  rintro v hv ⟨a, _, rfl⟩
  exact a.property hv

/-- Every outside component has exactly one attachment edge to a connected
core in a tree. The first coordinate is the core endpoint. -/
theorem pendantSet_attachment (hT : T.IsTree) (S : Set V)
    (hS : (T.induce S).Connected) (i : (T.induce Sᶜ).ConnectedComponent) :
    ∃! e : V × V, e.1 ∈ S ∧ e.2 ∈ pendantSet T S i ∧ T.Adj e.1 e.2 := by
  have hs := Set.nonempty_coe_sort.mp hS.nonempty
  obtain ⟨⟨y,x⟩,hy,hx,he⟩ := ComponentCompl.exists_adj_boundary_pair hT.connected.preconnected hs i
  rw [pendantSet, Erdos743.TreePieces.component_vertices T i]
  refine ⟨(x,y), ⟨hx,hy,he.symm⟩, ?_⟩
  rintro ⟨a,b⟩ ⟨ha,hb,e⟩
  exact Prod.ext_iff.mpr (Erdos743.TreePieces.component_edge T i hT.isAcyclic hS.preconnected hx ha hy hb he.symm e)

end JMCoverEnd

/-!
A single constructive step in the greedy extension argument of Janzer--Montgomery,
Lemma 6.2. The forbidden-neighbour graph `H` and the available-edge graph `G` are
assumed complementary on distinct vertices.
-/

namespace Erdos743.SmallEnd

open SimpleGraph

noncomputable def forbiddenNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun w => H.Adj v w

@[simp] theorem mem_forbiddenNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {v w : V} :
    w ∈ forbiddenNeighbors H v ↔ H.Adj v w := by
  classical
  simp [forbiddenNeighbors]

theorem card_forbiddenNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (forbiddenNeighbors G v).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp

noncomputable def sourceNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) (x : α) : Finset α := by
  classical
  exact Finset.univ.filter fun y => T.Adj x y

@[simp] theorem mem_sourceNeighbors {α : Type*} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} {x y : α} :
    y ∈ sourceNeighbors T x ↔ T.Adj x y := by
  classical
  simp [sourceNeighbors]

theorem update_inj {A B : Type*} [DecidableEq A] [DecidableEq B] {s : Finset A} {f : A → B}
    {x : A} {v : B} (hx : x ∉ s) (fresh : v ∉ s.image f) (inj : Set.InjOn f s) :
    Set.InjOn (Function.update f x v) (insert x (s : Set A)) := by
  have same (y : A) (hy : y ∈ s) := Function.update_of_ne (ne_of_mem_of_not_mem hy hx) v f
  apply (Set.injOn_insert hx).mpr
  refine ⟨fun a ha b hb h => inj ha hb (by rwa [same a ha, same b hb] at h), ?_⟩
  rintro ⟨y, hy, eq⟩
  exact fresh (Finset.mem_image.mpr ⟨y, hy, by simpa only [Function.update_self, same y hy] using eq⟩)

theorem update_adj {A B : Type*} [DecidableEq A] {T : SimpleGraph A} {G : SimpleGraph B}
    {s : Finset A} {f : A → B} {x : A} {v : B} (hx : x ∉ s)
    (old : ∀ ⦃a b⦄, a ∈ s → b ∈ s → T.Adj a b → G.Adj (f a) (f b))
    (at_x : ∀ y ∈ s, T.Adj x y → G.Adj (f y) v) :
    ∀ ⦃a b⦄, a ∈ insert x s → b ∈ insert x s → T.Adj a b →
      G.Adj (Function.update f x v a) (Function.update f x v b) := by
  have same (y : A) (hy : y ∈ s) := Function.update_of_ne (ne_of_mem_of_not_mem hy hx) v f
  intro a b ha hb edge
  simp only [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (edge.ne rfl).elim
  · simpa only [Function.update_self, same b hb] using (at_x b hb edge).symm
  · simpa only [Function.update_self, same a ha] using at_x a ha edge.symm
  · simpa only [same a ha, same b hb] using old ha hb edge

end Erdos743.SmallEnd

/- # Earlier neighbors in an acyclic graph -/

namespace ComponentNeighbours

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- Two neighbors of a vertex outside an induced set cannot be in the same
component of that induced graph: otherwise a path starting at the outside
vertex would have two distinct choices for its first edge. -/
theorem component_injOn (hT : T.IsAcyclic) (A : Set V) {v : V} (hv : v ∉ A) :
    Set.InjOn (T.induce A).connectedComponentMk {x : A | T.Adj v x.val} := by
  intro x hx y hy hxy
  obtain ⟨p, hp⟩ := (ConnectedComponent.exact hxy).exists_isPath
  let incl : T.induce A ↪g T := Embedding.induce A
  let q := p.map incl.toHom
  have hq : q.IsPath := hp.map incl.injective
  have hvq : v ∉ q.support := by
    intro hm
    change v ∈ (p.map incl.toHom).support at hm
    rw [Walk.support_map] at hm
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hm
    change z.val = v at hz
    exact hv (hz ▸ z.property)
  have hcons : (Walk.cons hx q).IsPath := hq.cons hvq
  have he := hT.eq_snd_of_adj_start hcons hy (Walk.end_mem_support _)
  exact Subtype.ext (he.trans (Walk.snd_cons q hx)).symm

/-- The number of neighbors of an unused vertex in a finite prefix is at most
the number of components induced by the prefix. -/
theorem card_earlier_neighbors_le [DecidableRel T.Adj] (hT : T.IsAcyclic)
    (S : Finset V) {v : V} (hv : v ∉ S) :
    (S.filter (T.Adj v)).card ≤ Nat.card (T.induce (S : Set V)).ConnectedComponent := by
  let neighborInS : (S.filter (T.Adj v)) → (S : Set V) :=
    fun x => ⟨x.val, (Finset.mem_filter.mp x.property).1⟩
  let comp := (T.induce (S : Set V)).connectedComponentMk ∘ neighborInS
  have hc : Function.Injective comp := by
    intro x y hxy
    have he := component_injOn hT (S : Set V) hv
      (x₁ := neighborInS x) (Finset.mem_filter.mp x.property).2
      (x₂ := neighborInS y) (Finset.mem_filter.mp y.property).2 hxy
    exact Subtype.ext (congrArg (fun z : (S : Set V) => z.val) he)
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective comp hc

end ComponentNeighbours

namespace JMCoverEnd
open SimpleGraph

theorem component_seed {U : Type*} [Finite U] (T : SimpleGraph U) (D : Set U) :
    Nat.card (T.induce D).ConnectedComponent ≤ D.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective _ (fun c => c.exists_rep)

/-- The initial piece count is bounded by the number of prescribed vertices. -/
theorem end_component_le_card {U : Type*} [Fintype U] (T : SimpleGraph U)
    (D : Finset U) : Nat.card (T.induce (D : Set U)).ConnectedComponent ≤ D.card := by
  simpa only [Set.ncard_coe_finset] using component_seed T (D : Set U)

end JMCoverEnd

/- # Progressive orders with a component bound -/

namespace Erdos743.SmallEnd

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- Inserting a vertex with a neighbor in the old prefix cannot create a
component, since every new component contains some old vertex. -/
theorem component_card_insert_le [DecidableEq V] (S : Finset V)
    {x y : V} (hy : y ∈ S) (hxy : T.Adj x y) :
    Nat.card (T.induce ((insert x S : Finset V) : Set V)).ConnectedComponent ≤
      Nat.card (T.induce (S : Set V)).ConnectedComponent := by
  let φ : T.induce (S : Set V) →g T.induce ((insert x S : Finset V) : Set V) :=
    (T.induceHomOfLE (fun _ hz => Finset.mem_insert_of_mem hz)).toHom
  apply Nat.card_le_card_of_surjective (ConnectedComponent.map φ)
  change ∀ c, ∃ c', ConnectedComponent.map φ c' = c
  rw [ConnectedComponent.forall]
  intro z
  by_cases hz : z.val ∈ S
  · exact ⟨(T.induce (S : Set V)).connectedComponentMk ⟨z.val, hz⟩, rfl⟩
  · refine ⟨(T.induce (S : Set V)).connectedComponentMk ⟨y, hy⟩, ?_⟩
    rw [ConnectedComponent.map_mk]
    apply ConnectedComponent.connectedComponentMk_eq_of_adj
    change T.Adj y z.val
    have hzx := (Finset.mem_insert.mp z.property).resolve_right hz
    simpa only [hzx] using hxy.symm

open Finset
variable [Fintype V] [DecidableEq V] {κ : ℕ}

/-- An extension from a finite source domain to a fixed target, adding one vertex at a time. -/
inductive Sweep (T : SimpleGraph V) (κ : ℕ) (target : Finset V) : Finset V → Prop
  | done : Sweep T κ target target
  | step {s : Finset V} {x : V} (fresh : x ∉ s) (count : (sourceNeighbors T x ∩ s).card ≤ κ)
      (next : Sweep T κ target (insert x s)) : Sweep T κ target s

variable {D E : Finset V}

theorem Sweep.subset (path : Sweep T κ E D) : D ⊆ E := by
  induction path with
  | done => exact Subset.rfl
  | step _ _ _ ih => exact (subset_insert ..).trans ih

theorem Sweep.inter (path : Sweep T κ E D) (A : Finset V) : Sweep T κ (E ∩ A) (D ∩ A) := by
  induction path with
  | done => exact .done
  | @step s x fresh count _ ih =>
    by_cases hx : x ∈ A
    · rw [insert_inter_of_mem hx] at ih
      exact .step (fun hm => fresh (mem_inter.mp hm).1)
        ((card_le_card (inter_subset_inter Subset.rfl inter_subset_left)).trans count) ih
    · simpa only [insert_inter_of_notMem hx] using ih

theorem sweep_univ (tree : T.IsTree) (hk : 1 ≤ κ) (s : Finset V)
    (hc : Nat.card (T.induce (s : Set V)).ConnectedComponent ≤ κ) : Sweep T κ univ s := by
  classical
  by_cases full : s = univ
  · subst s; exact .done
  obtain ⟨w,hw⟩ := not_forall.mp (fun h => full (eq_univ_of_forall h))
  obtain ⟨x,hx,next⟩ : ∃ x ∉ s, Nat.card (T.induce ((insert x s : Finset V) : Set V)).ConnectedComponent ≤ κ := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
    · exact ⟨w,hw,(JMCoverEnd.end_component_le_card T _).trans (by simpa using hk)⟩
    · let C := T.componentComplMk (K := (s : Set V)) hw
      obtain ⟨⟨x,y⟩,hx,hy,he⟩ := C.exists_adj_boundary_pair tree.preconnected ⟨u,hu⟩
      exact ⟨x,fun h => Set.disjoint_left.mp C.disjoint_right h hx,(component_card_insert_le s hy he).trans hc⟩
  have small := (ComponentNeighbours.card_earlier_neighbors_le tree.isAcyclic s hx).trans hc
  have count : sourceNeighbors T x ∩ s = s.filter (T.Adj x) := by ext; simp [and_comm]
  exact .step hx (count ▸ small) (sweep_univ tree hk _ next)
termination_by (univ \ s).card
decreasing_by
  rw [sdiff_insert]
  exact card_erase_lt_of_mem (mem_sdiff.mpr ⟨mem_univ _,hx⟩)

theorem sweep_to (tree : T.IsTree) (hk : 1 ≤ κ) (sub : D ⊆ E)
    (hc : Nat.card (T.induce (D : Set V)).ConnectedComponent ≤ κ) : Sweep T κ E D := by
  simpa only [univ_inter, inter_eq_left.mpr sub] using (sweep_univ tree hk D hc).inter E

end Erdos743.SmallEnd

namespace Erdos743.CompleteEndSchedule

open SimpleGraph Set
open TreePrescribedPieces
open scoped Classical

variable {U V : Type*}

/-- An injective host map preserving all edges of the source induced on `S`. -/
structure Partial (T : SimpleGraph U) (G : SimpleGraph V) (S : Set U) where
  map : S ↪ V
  adj : ∀ ⦃x y : S⦄, T.Adj x.val y.val → G.Adj (map x) (map y)

namespace Partial

variable {T : SimpleGraph U} {G : SimpleGraph V} {S P Q : Set U}

/-- The occupied images, excluding source vertices retained in the next piece. -/
def occupied (e : Partial T G S) (P : Set U) : Set V :=
  e.map '' {x : S | x.val ∉ P}

/-- Agreement on the image of every already embedded source vertex. -/
def Extends (e : Partial T G Q) (f : Partial T G S) (h : S ⊆ Q) : Prop :=
  ∀ x : S, e.map ⟨x.val, h x.property⟩ = f.map x

theorem glueCompatible (f : Partial T G S) (g : Partial T G P)
    (hboundary : ∀ {x y}, x ∈ P → y ∈ S \ P → T.Adj x y → x ∈ S)
    (hagree : ∀ (x : S) (hp : x.val ∈ P), g.map ⟨x.val, hp⟩ = f.map x)
    (hfresh : Disjoint (range g.map) (f.occupied P)) :
    ∃ e : Partial T G (S ∪ P), e.Extends f subset_union_left ∧
      e.Extends g subset_union_right ∧ range e.map = range f.map ∪ range g.map := by
  have cross (a : S) (b : P) : f.map a = g.map b ↔ a.val = b.val := by
    constructor
    · intro eq
      by_cases h : a.val ∈ P
      · exact congrArg Subtype.val (g.map.injective ((hagree a h).trans eq))
      · exact (Set.disjoint_left.mp hfresh ⟨b,eq.symm⟩ ⟨a,h,rfl⟩).elim
    · intro eq
      have h : a.val ∈ P := eq ▸ b.property
      exact (hagree a h).symm.trans (congrArg g.map (Subtype.ext eq))
  obtain ⟨m, left, right⟩ := Largest743.OrderedStage.patchUnion f.map g.map cross
  have side {x y : (S ∪ P : Set U)} (h : T.Adj x.val y.val) :
      (x.val ∈ S ∧ y.val ∈ S) ∨ (x.val ∈ P ∧ y.val ∈ P) := by
    have cx := x.property
    have cy := y.property
    by_cases xp : x.val ∈ P <;> by_cases yp : y.val ∈ P
    · exact Or.inr ⟨xp,yp⟩
    · exact Or.inl ⟨hboundary xp ⟨cy.resolve_right yp,yp⟩ h,cy.resolve_right yp⟩
    · exact Or.inl ⟨cx.resolve_right xp,hboundary yp ⟨cx.resolve_right xp,xp⟩ h.symm⟩
    · exact Or.inl ⟨cx.resolve_right xp,cy.resolve_right yp⟩
  let e : Partial T G (S ∪ P) := ⟨m, by
    intro x y h
    rcases side h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact (left ⟨_,hx⟩).symm ▸ (left ⟨_,hy⟩).symm ▸ f.adj (x := ⟨_,hx⟩) (y := ⟨_,hy⟩) h
    · exact (right ⟨_,hx⟩).symm ▸ (right ⟨_,hy⟩).symm ▸ g.adj (x := ⟨_,hx⟩) (y := ⟨_,hy⟩) h⟩
  refine ⟨e,left,right,Set.Subset.antisymm ?_ (Set.union_subset (fun _ ⟨x,h⟩ => ⟨_,(left x).trans h⟩)
    (fun _ ⟨y,h⟩ => ⟨_,(right y).trans h⟩))⟩
  rintro _ ⟨x,rfl⟩
  exact x.property.imp (fun h => ⟨⟨_,h⟩,(left ⟨_,h⟩).symm⟩) (fun h => ⟨⟨_,h⟩,(right ⟨_,h⟩).symm⟩)

theorem glue (f : Partial T G S) (g : Partial T G P)
    (hboundary : boundary T P ⊆ S)
    (hagree : ∀ (x : S) (hp : x.val ∈ P), g.map ⟨x.val, hp⟩ = f.map x)
    (hfresh : Disjoint (range g.map) (f.occupied P)) :
    ∃ e : Partial T G (S ∪ P), e.Extends f subset_union_left ∧
      e.Extends g subset_union_right ∧ range e.map = range f.map ∪ range g.map :=
  f.glueCompatible g (fun hx hy h => hboundary ⟨hx,_,hy.2,h⟩) hagree hfresh

end Partial
end Erdos743.CompleteEndSchedule

/- Local scheduling for the finite partial maps in JM Lemma 6.3. -/

namespace JMCoverEnd

open SimpleGraph Finset
open scoped Classical

/-- A finite partial graph embedding, represented by a total function whose
values outside the domain are irrelevant. -/
structure EndPartial {U V : Type*} (T : SimpleGraph U) (G : SimpleGraph V)
    (D : Finset U) (f : U → V) : Prop where
  inj : Set.InjOn f (D : Set U)
  adj : ∀ ⦃x y⦄, x ∈ D → y ∈ D → T.Adj x y → G.Adj (f x) (f y)

section
open Erdos743.SmallEnd
variable {U V : Type*} [DecidableEq U] [DecidableEq V]
variable {T : SimpleGraph U} {G H : SimpleGraph V} {D E : Finset U} {f : U → V}

theorem EndPartial.push {x : U} {v : V} (p : EndPartial T G D f) (hx : x ∉ D) (free : v ∉ D.image f)
    (edge : ∀ y ∈ D, T.Adj x y → G.Adj (f y) v) : EndPartial T G (insert x D) (Function.update f x v) :=
  ⟨by simpa only [coe_insert] using update_inj hx free p.inj, update_adj hx p.adj edge⟩

variable [Fintype U] [Fintype V]

theorem legalPool {U V : Type*} [DecidableEq V] [Fintype V] (G H : SimpleGraph V) (d κ : ℕ)
    (complete : ∀ v w, v ≠ w → G.Adj v w ∨ H.Adj v w)
    (deg : ∀ v, (forbiddenNeighbors H v).card ≤ d) (D Y : Finset U) (f : U → V)
    (sub : Y ⊆ D) (X : Finset V) (bound : Y.card ≤ κ) :
    ∃ Q : Finset V, X.card ≤ Q.card + D.card + κ*d ∧
      ∀ v ∈ Q, v ∈ X ∧ v ∉ D.image f ∧ ∀ y ∈ Y, G.Adj (f y) v := by
  let bad := Y.biUnion (fun y => forbiddenNeighbors H (f y))
  let excluded := D.image f ∪ bad
  have mass : bad.card ≤ κ*d := card_biUnion_le.trans ((sum_le_sum fun y _ => deg (f y)).trans
    (by simpa using Nat.mul_le_mul_right d bound))
  have size := (card_union_le (D.image f) bad).trans (Nat.add_le_add card_image_le mass)
  have room : X.card ≤ (X \ excluded).card + excluded.card := card_le_card_sdiff_add_card
  refine ⟨X \ excluded,by dsimp [excluded] at room ⊢; omega,?_⟩
  intro v hv
  obtain ⟨yes,no⟩ := mem_sdiff.mp hv
  have fresh := fun h => no (mem_union_left bad h)
  refine ⟨yes,fresh,fun y hy => (complete _ _ (fun h => fresh (mem_image.mpr ⟨y,sub hy,h⟩))).resolve_right ?_⟩
  exact fun h => no (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_forbiddenNeighbors.mpr h⟩))

private theorem embed_sweep {κ d : ℕ} (path : Sweep T κ E D) (p : EndPartial T G D f)
    (complete : ∀ v w, v ≠ w → G.Adj v w ∨ H.Adj v w)
    (deg : ∀ v, (forbiddenNeighbors H v).card ≤ d) (X : Finset V) (room : E.card + κ*d ≤ X.card) :
    ∃ g : U → V, EndPartial T G E g ∧ (∀ x ∈ D, g x = f x) ∧ ∀ x ∈ E \ D, g x ∈ X := by
  induction path generalizing f with
  | done => exact ⟨f,p,fun _ _ => rfl,by simp⟩
  | @step s x hx count tail ih =>
    have h := card_le_card tail.subset
    rw [card_insert_of_notMem hx] at h
    obtain ⟨Q,mass,spec⟩ := legalPool G H d κ complete deg s (sourceNeighbors T x ∩ s) f inter_subset_right X count
    obtain ⟨v,hvQ⟩ := card_pos.mp (by omega : 0 < Q.card)
    obtain ⟨hv,free,edge⟩ := spec v hvQ
    obtain ⟨g,pg,eq,new⟩ := ih (p.push hx free fun y hy he => edge y (mem_inter.mpr ⟨mem_sourceNeighbors.mpr he,hy⟩))
    refine ⟨g,pg,fun y hy => (eq y (mem_insert_of_mem hy)).trans (Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _),?_⟩
    intro y hy
    by_cases he : y = x
    · subst y
      simpa only [eq x (mem_insert_self x s),Function.update_self] using hv
    · exact new y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,fun hm => (mem_insert.mp hm).elim he (mem_sdiff.mp hy).2⟩)
end

/-- A finite partial map can be extended by greedy target embedding. New
vertices are mapped into the specified pool, independently of the old images. -/
theorem EndPartial.extend {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
    {T : SimpleGraph U} (ht : T.IsTree) {G H : SimpleGraph V} {d κ : ℕ}
    (complete : ∀ a b, a ≠ b → G.Adj a b ∨ H.Adj a b)
    (hdeg : ∀ a, (univ.filter fun b => H.Adj a b).card ≤ d)
    {D E : Finset U} {f : U → V} (hf : EndPartial T G D f) (hDE : D ⊆ E)
    (hκ : 1 ≤ κ) (hcomp : Nat.card (T.induce (D : Set U)).ConnectedComponent ≤ κ)
    (X : Finset V) (hbudget : E.card + κ * d ≤ X.card) :
    ∃ g : U → V, EndPartial T G E g ∧ (∀ x ∈ D, g x = f x) ∧
      ∀ x ∈ E \ D, g x ∈ X := by
  exact embed_sweep (Erdos743.SmallEnd.sweep_to ht hκ hDE hcomp) hf complete hdeg X hbudget

/-- Add one actual induced-subtree embedding to a partial map. The two pieces agree on overlap, and
no source edge crosses between their exclusive vertices. -/
theorem EndPartial.append {U V : Type*} [Fintype U] [DecidableEq U]
    {T : SimpleGraph U} {G : SimpleGraph V} {D P : Finset U} {f : U → V}
    (hf : EndPartial T G D f) (F : (P : Set U) ↪ V) (hF : (T.induce (P : Set U)).map F ≤ G)
    (hAgree : ∀ x : (P : Set U), x.val ∈ D → F x = f x.val)
    (hAvoid : ∀ x : (P : Set U), ∀ y ∈ D \ P, F x ≠ f y)
    (separate : ∀ x ∈ P \ D, ∀ y ∈ D \ P, ¬ T.Adj x y) :
    ∃ g : U → V, EndPartial T G (D ∪ P) g ∧
      (∀ x ∈ D, g x = f x) ∧ (∀ x : (P : Set U), g x.val = F x) := by
  classical
  let old : Erdos743.CompleteEndSchedule.Partial T G (↑D : Set U) :=
    ⟨⟨fun x => f x, fun x y he => Subtype.ext (hf.inj x.property y.property he)⟩,
      fun {x y} h => hf.adj x.property y.property h⟩
  let new : Erdos743.CompleteEndSchedule.Partial T G (↑P : Set U) :=
    ⟨F,fun {_ _} h => hF (map_adj_apply.mpr h)⟩
  obtain ⟨m,left,right,_⟩ := old.glueCompatible new (fun hp hy adj => Classical.byContradiction fun hd =>
    separate _ (mem_sdiff.mpr ⟨hp,hd⟩) _ (mem_sdiff.mpr hy) adj)
    (fun x hp => hAgree ⟨_,hp⟩ x.property) (Set.disjoint_left.mpr (by
      rintro z ⟨x,rfl⟩ ⟨y, hp, eq⟩
      exact hAvoid x _ (mem_sdiff.mpr ⟨y.property,hp⟩) eq.symm))
  let g (x : U) := if h : x ∈ (↑D ∪ ↑P : Set U) then m.map ⟨x,h⟩ else f x
  have step {x : U} (h : x ∈ D ∪ P) : g x = m.map ⟨x,mem_union.mp h⟩ := dif_pos _
  refine ⟨g,⟨?_,?_⟩,fun x hx => (step (mem_union_left _ hx)).trans (left ⟨_,hx⟩),
    fun x => (step (mem_union_right _ x.property)).trans (right x)⟩
  · intro x hx y hy eq
    exact congrArg Subtype.val (m.map.injective ((step hx).symm.trans (eq.trans (step hy))))
  · intro x y hx hy h; rw [step hx,step hy]; exact m.adj h

/-- A vertex in a closed induced piece has no more rightward neighbours in
the full map than in that piece. -/
theorem rightSet_le_of_closed {U V : Type*} [Finite U] [LinearOrder V]
    {T : SimpleGraph U} {P : Set U} {f : U → V} (F : P → V)
    (hF : ∀ x : P, f x.val = F x) (x : P) (hclosed : ∀ y, T.Adj x.val y → y ∈ P) :
    (rightSet T f x.val).ncard ≤ (rightSet (T.induce P) F x).ncard := by
  have hsub : rightSet T f x.val ⊆ Subtype.val '' rightSet (T.induce P) F x := by
    intro y hy
    exact ⟨⟨y, hclosed y hy.1⟩, ⟨hy.1, (hF x) ▸ (hF ⟨y, hclosed y hy.1⟩) ▸ hy.2⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (Set.toFinite _))

end JMCoverEnd

namespace JMCoverEnd
open SimpleGraph
abbrev LeavesWith {U : Type*} (T : SimpleGraph U) (p : U → Prop) :=
  {u : U // p u ∧ ∃! v, T.Adj u v}

end JMCoverEnd

/- A covering step consumes a genuine local end embedding, retaining the
already mapped vertices and excluding their occupied images. -/
namespace JMCoverEnd

open SimpleGraph Finset
open Erdos743.CoverEndSourcePrep
open scoped Classical

/-- Restrict the marked ambient boundary to the induced vertex type. -/
noncomputable def pieceConnectors {U : Type*} [DecidableEq U] (T : SimpleGraph U)
    (M : Set U) (P : Finset U) : Finset (P : Set U) :=
  P.attach.filter fun x => x.val ∈ markedBoundary T M (P : Set U)

@[simp] theorem mem_pieceConnectors {U : Type*} [DecidableEq U] (T : SimpleGraph U)
    (M : Set U) (P : Finset U) (x : (P : Set U)) :
    x ∈ pieceConnectors T M P ↔ x.val ∈ markedBoundary T M (P : Set U) := by
  classical
  simp [pieceConnectors]

theorem pieceConnectors_card {U : Type*} [Finite U] [DecidableEq U] (T : SimpleGraph U)
    (M : Set U) (P : Finset U) : (pieceConnectors T M P).card =
      (markedBoundary T M (P : Set U)).ncard := by
  classical
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (mem_pieceConnectors T M P a).mp ha
  · intro hx
    exact ⟨⟨x, markedBoundary_subset T M _ hx⟩, (mem_pieceConnectors T M P _).mpr hx, rfl⟩

theorem piece_leaf_budget {U : Type*} [Finite U] [DecidableEq U] (T : SimpleGraph U)
    (M : Set U) (P : Finset U) :
    Nat.card (LeavesWith (T.induce (P : Set U)) fun x => x ∉ pieceConnectors T M P) ≤
      leafCount T M (P : Set U) := by
  classical
  rw [leafCount, ← Nat.card_coe_set_eq]
  let f (x : LeavesWith (T.induce (P : Set U)) (fun x => x ∉ pieceConnectors T M P)) :
      nonconnectorLeaves T M (P : Set U) :=
    ⟨x.val.val, (mem_nonconnectorLeaves_iff T x.val).mpr
      ⟨fun h => x.property.1 ((mem_pieceConnectors T M P x.val).mpr h), x.property.2⟩⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (Subtype.val : nonconnectorLeaves T M (P : Set U) → U) h)))

end JMCoverEnd

/- The source dichotomy used to select a covering route in JM Lemma 6.3. -/

namespace JMCoverEnd

open SimpleGraph Finset
open scoped Classical

/-- The actual source classification from the number of connectors and the
length of their unique path. -/
inductive EndKind {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) (C : Finset U) : Prop where
  | proper (P : Finset U) (hCP : C ⊆ P) (hP : (T.induce (P : Set U)).Connected)
      (hshort : 100 * P.card ≤ 99 * Fintype.card U) : EndKind T C
  | artificial (u v : U) (p : T.Walk u v) (hp : p.IsPath) (hC : C = {u, v})
      (hlen : 6 ≤ p.length) (hlong : 99 * Fintype.card U ≤ 100 * (p.length + 1)) : EndKind T C

/-- Small connector sets yield a short connected core or a long path.
For zero or one connector a single vertex is a valid core. -/
theorem endKind_of_small_connectors {U : Type*} [Fintype U] [DecidableEq U]
    (T : SimpleGraph U) (ht : T.IsTree) (C : Finset U) (hC : C.card ≤ 2)
    (hLarge : 8 ≤ Fintype.card U) : EndKind T C := by
  classical
  have small (u : U) (hu : C ⊆ {u}) : EndKind T C := by
    refine .proper {u} hu ?_ (by simp only [card_singleton]; omega)
    rw [connected_iff_exists_forall_reachable]
    let root : ↥((↑({u} : Finset U)) : Set U) := ⟨u, mem_singleton_self _⟩
    refine ⟨root, fun w => ?_⟩
    have h : w = root := Subtype.ext (mem_singleton.mp w.property)
    rw [h]
  by_cases hzero : C = ∅
  · obtain ⟨u⟩ := ht.connected.nonempty
    exact small u (hzero.symm ▸ empty_subset _)
  by_cases hone : C.card = 1
  · obtain ⟨u, hu⟩ := card_eq_one.mp hone
    exact small u (hu.symm ▸ Subset.rfl)
  have hpos : 0 < C.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hzero)
  obtain ⟨u, v, _huv, rfl⟩ := card_eq_two.mp (show C.card = 2 by omega)
  obtain ⟨p, hp⟩ := ht.connected.exists_isPath u v
  by_cases hlong : 99 * Fintype.card U ≤ 100 * (p.length + 1)
  · exact .artificial u v p hp rfl (by omega) hlong
  · let P := p.support.toFinset
    have hP (x : U) : x ∈ P ↔ x ∈ p.support := List.mem_toFinset
    have hsub : ({u, v} : Finset U) ⊆ P := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (hP _).mpr p.start_mem_support
      · obtain rfl := mem_singleton.mp hx
        exact (hP _).mpr p.end_mem_support
    have hconn : (T.induce (P : Set U)).Connected := by
      have he : (P : Set U) = {x | x ∈ p.support} := Set.ext hP
      rw [he]
      exact p.connected_induce_support
    have hcard : P.card = p.length + 1 :=
      (List.toFinset_card_of_nodup hp.support_nodup).trans p.length_support
    exact .proper P hsub hconn (by rw [hcard]; omega)

end JMCoverEnd

/- Select a proper-end source core from the connector path and add its
connector neighbours. Each extra core vertex is charged to a different
original leaf outside the path. -/
namespace JMCoverEnd

open SimpleGraph Finset
open scoped Classical

/-- In any tree, an outside component of a connected core contains a leaf
of the whole tree, not just a leaf of the induced component. -/
theorem pendantSet_contains_leaf {U : Type*} [Finite U] (T : SimpleGraph U)
    (hT : T.IsTree) (S : Set U) (hS : (T.induce S).Connected)
    (i : (T.induce Sᶜ).ConnectedComponent) :
    ∃ z ∈ pendantSet T S i, ∃! y, T.Adj z y := by
  classical
  let F := (pendantSet T S i).toFinite.toFinset
  obtain ⟨u, hu⟩ := i.nonempty_supp
  have hF : F.Nonempty := ⟨u.val, (pendantSet T S i).toFinite.mem_toFinset.mpr ⟨u, hu, rfl⟩⟩
  obtain ⟨⟨r, b⟩, hrb, hUnique⟩ := pendantSet_attachment hT S hS i
  obtain ⟨z, hz, hmax⟩ := exists_max_image F (T.dist r) hF
  have hz' : z ∈ pendantSet T S i := (pendantSet T S i).toFinite.mem_toFinset.mp hz
  have hzr : z ≠ r := fun he => Set.disjoint_left.mp (pendantSet_disjoint S i) hrb.1 (he ▸ hz')
  obtain ⟨p, hp, hu⟩ := RootExposure.unique_parent hT hzr
  refine ⟨z, hz', p, hp.1, ?_⟩
  intro y hy
  apply hu
  refine ⟨hy, ?_⟩
  by_cases hyS : y ∈ S
  · have h := hUnique (y, z) ⟨hyS, hz', hy.symm⟩
    have hyr : y = r := congrArg Prod.fst h
    subst y
    have hpos : T.dist r z ≠ 0 := fun h => hzr ((hT.connected.dist_eq_zero_iff.mp h).symm)
    simp only [SimpleGraph.dist_self]
    omega
  · have hy' : y ∈ pendantSet T S i := by
      obtain ⟨a, ha, rfl⟩ := hz'
      let y' : ↑(Sᶜ) := ⟨y, hyS⟩
      have h : (T.induce Sᶜ).Adj a y' := hy
      exact ⟨y', (i.mem_supp_congr_adj h).mp ha, rfl⟩
    have hle := hmax y ((pendantSet T S i).toFinite.mem_toFinset.mpr hy')
    have hstep := RootExposure.edge_levels hT r hy
    omega

theorem attachment_card {U : Type*} [Fintype U] {T : SimpleGraph U}
    (ht : T.IsTree) {K : Finset U} (conn : (T.induce (K : Set U)).Connected)
    (J : Finset U) (cross : ∀ x ∈ J, x ∉ K ∧ ∃ y ∈ K, T.Adj x y) :
    J.card ≤ Nat.card {u : U // u ∉ K ∧ ∃! v, T.Adj u v} := by
  classical
  let i (x : J) : T.ComponentCompl K := T.componentComplMk (cross x x.property).1
  have mem (x : J) : x.val ∈ i x := T.componentComplMk_mem _
  choose leaf hleaf degree using fun c : T.ComponentCompl K => pendantSet_contains_leaf T ht K conn c
  have inC (c : T.ComponentCompl K) : leaf c ∈ c := by
    obtain ⟨v, hv, e⟩ := hleaf c
    exact e ▸ ⟨v.property, hv⟩
  let f (x : J) : {u : U // u ∉ K ∧ ∃! v, T.Adj u v} :=
    ⟨leaf (i x), ComponentCompl.notMem_of_mem (inC _), degree _⟩
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_le_card_of_injective f
  intro x y eq
  have e : leaf (i x) = leaf (i y) := congrArg Subtype.val eq
  have same : i x = i y := ComponentCompl.pairwise_disjoint.eq
    (Set.not_disjoint_iff.mpr ⟨_, inC (i x), e.symm ▸ inC (i y)⟩)
  obtain ⟨p,hp,hpx⟩ := (cross x x.property).2
  obtain ⟨q,hq,hqy⟩ := (cross y y.property).2
  exact Subtype.ext (Erdos743.TreePieces.component_edge T (i x) ht.isAcyclic conn.preconnected
    hp hq (mem x) (same.symm ▸ mem y) hpx.symm hqy.symm).2.symm

/-- The connector path plus all neighbours of the connectors is connected.
The count of new vertices is at most the number of original leaves outside
that path. -/
theorem connector_core_size {U : Type*} [Fintype U] (T : SimpleGraph U)
    (hT : T.IsTree) (P C : Finset U) (hP : (T.induce (P : Set U)).Connected)
    (hC : C ⊆ P) :
    ∃ B : Finset U, P ⊆ B ∧ (T.induce (B : Set U)).Connected ∧
      (∀ v, v ∈ B ↔ v ∈ P ∨ ∃ u ∈ C, T.Adj u v) ∧
      (∀ u ∈ C, ∀ v, T.Adj u v → v ∈ B) ∧
      B.card ≤ P.card + Nat.card {u : U // u ∉ P ∧ ∃! v, T.Adj u v} := by
  classical
  let N := univ.filter fun v => v ∉ P ∧ ∃ u ∈ C, T.Adj u v
  let B := P ∪ N
  have hPB : P ⊆ B := subset_union_left
  have hN (v : N) : v.val ∉ P ∧ ∃ u ∈ C, T.Adj u v.val := (mem_filter.mp v.property).2
  have hBound : N.card ≤ Nat.card {u : U // u ∉ P ∧ ∃! v, T.Adj u v} := by
    apply attachment_card hT hP
    intro x hx
    obtain ⟨hn,u,hu,e⟩ := hN ⟨x,hx⟩
    exact ⟨hn,u,hC hu,e.symm⟩
  have hconn : (T.induce (B : Set U)).Connected := by
    obtain ⟨r⟩ := hP.nonempty
    let j : T.induce (P : Set U) →g T.induce (B : Set U) :=
      ⟨fun a => ⟨a.val, hPB a.property⟩, fun h => h⟩
    rw [connected_iff_exists_forall_reachable]
    refine ⟨j r, ?_⟩
    intro v
    obtain hv | hv := mem_union.mp v.property
    · exact (hP r ⟨v.val, hv⟩).map j
    · obtain ⟨u, hu, huv⟩ := (hN ⟨v.val, hv⟩).2
      have h := (hP r ⟨u, hC hu⟩).map j
      have hAdj : (T.induce (B : Set U)).Adj (j ⟨u, hC hu⟩) v := huv
      exact h.trans hAdj.reachable
  refine ⟨B, hPB, hconn, ?_, ?_, (card_union_le P N).trans (Nat.add_le_add_left hBound _)⟩
  · intro v
    change v ∈ P ∪ N ↔ _
    simp only [mem_union, N, mem_filter, mem_univ, true_and]
    tauto
  · intro u hu v huv
    by_cases hv : v ∈ P
    · exact hPB hv
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv, u, hu, huv⟩)

end JMCoverEnd

/- # One global ordered filling for the single-clique proper end -/

namespace JMCoverEnd

open Finset SimpleGraph
open scoped Classical

/-- Embed a core and pairwise disjoint exterior blocks into disjoint pools. -/
theorem assembleBlocks {I U V : Type*} {K : Finset U} {X : Finset V}
    (A : I → Finset U) (W : I → Finset V)
    (core : ∀ x, x ∈ K ↔ ∀ i, x ∉ A i)
    (own : ∀ {x i j}, x ∈ A i → x ∈ A j → i = j)
    (sep : Pairwise fun i j => Disjoint (W i) (W j)) (late : ∀ i, Disjoint (W i) X)
    (f : K ↪ V) (fm : ∀ x, f x ∈ X) (e : ∀ i, A i ↪ V) (em : ∀ i x, e i x ∈ W i) :
    ∃ F : U ↪ V, (∀ x : K, F x = f x) ∧ (∀ i (x : A i), F x = e i x) ∧
      (∀ x, F x ∈ X ∨ ∃ i, F x ∈ W i) ∧ (∀ i x, F x ∈ W i ↔ x ∈ A i) := by
  classical
  let S : Option I → Set U := fun i => i.elim K (fun j => A j)
  let B : Option I → Set V := fun i => i.elim X (fun j => W j)
  have part (x : U) : ∃! i, x ∈ S i := by
    by_cases hx : x ∈ K
    · refine ⟨none,hx,?_⟩
      rintro (_ | j) hj
      · rfl
      · exact ((core x).mp hx j hj).elim
    · obtain ⟨i,hi⟩ : ∃ i, x ∈ A i := by simpa only [core, not_forall, not_not] using hx
      refine ⟨some i,hi,?_⟩
      rintro (_ | j) hj
      · exact (hx hj).elim
      · exact congrArg some (own hj hi)
  have separate : Pairwise fun i j => Disjoint (B i) (B j) := by
    rintro (_ | i) (_ | j) h
    · exact (h rfl).elim
    · exact Finset.disjoint_coe.mpr (late j).symm
    · exact Finset.disjoint_coe.mpr (late i)
    · exact Finset.disjoint_coe.mpr (sep (fun eq => h (congrArg some eq)))
  let E := Set.sigmaEquiv S part
  let localMap : ∀ i, S i ↪ B i
    | none => f.codRestrict _ fm
    | some i => (e i).codRestrict _ (em i)
  let F := E.symm.toEmbedding.trans
    ((Function.Embedding.sigmaMap (Function.Embedding.refl _) localMap).trans (Function.Embedding.sigmaSet separate))
  have eq (i) (x : S i) : F x.val = (localMap i x).val := by
    change F (E ⟨i,x⟩) = _
    simp [F]; rfl
  have rng (x) : (x ∈ K ∧ F x ∈ X) ∨ ∃ i, x ∈ A i ∧ F x ∈ W i := by
    obtain ⟨⟨(_ | i),a⟩,rfl⟩ := E.surjective x
    · exact Or.inl ⟨a.property,(eq none a).symm ▸ fm a⟩
    · exact Or.inr ⟨i,a.property,(eq (some i) a).symm ▸ em i a⟩
  refine ⟨F,eq none,fun i => eq (some i),fun x => (rng x).imp And.right (fun ⟨i,_,h⟩ => ⟨i,h⟩),?_⟩
  intro i x
  refine ⟨fun h => ?_,fun h => (eq (some i) ⟨x,h⟩).symm ▸ em i ⟨x,h⟩⟩
  obtain ⟨_,hx⟩ | ⟨j,hx,hw⟩ := rng x
  · exact (Finset.disjoint_left.mp (late i) h hx).elim
  by_cases same : i = j
  · exact same.symm ▸ hx
  · exact (Finset.disjoint_left.mp (sep same) h hw).elim

theorem tree_path_length {U : Type*} {T : SimpleGraph U} {u v : U} (ht : T.IsTree) (p : T.Walk u v) (hp : p.IsPath) :
    T.dist u v = p.length := by
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist u v
  have eq : q = p := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim
    ⟨q, q.isPath_of_length_eq_dist hq⟩ ⟨p, hp⟩)
  exact hq.symm.trans (congrArg Walk.length eq)

/-- A tree edge out of a connected core points away from any root in that core. -/
theorem outside_deeper {U : Type*} {T : SimpleGraph U} (ht : T.IsTree)
    {K : Set U} (conn : (T.induce K).Connected) {r x y : U}
    (hr : r ∈ K) (hx : x ∉ K) (hy : y ∈ K) (edge : T.Adj x y) :
    T.dist r y < T.dist r x := by
  obtain ⟨q,hq⟩ := (conn ⟨r,hr⟩ ⟨y,hy⟩).exists_isPath
  let i : T.induce K ↪g T := Embedding.induce _
  let p : T.Walk r y := q.map i.toHom
  have hp : p.IsPath := hq.map i.injective
  have hn : x ∉ p.support := by
    change x ∉ (q.map i.toHom).support
    rw [Walk.support_map]
    rintro h
    obtain ⟨a,_,e⟩ := List.mem_map.mp h
    exact hx (show x ∈ K from e ▸ a.property)
  rw [tree_path_length ht p hp,tree_path_length ht (p.concat edge.symm) (hp.concat hn edge.symm),Walk.length_concat]
  exact Nat.lt_succ_self _

/-- Fill a host block in reverse key order, breaking ties by a finite enumeration. -/
theorem ordered_fill {U V : Type*} [LinearOrder V] (A : Finset U) (Y : Finset V)
    (depth : U → ℕ) (size : A.card = Y.card) :
    ∃ f : A ↪ V, Set.range f = (Y : Set V) ∧ ∀ x y : A, depth y < depth x → f x < f y := by
  classical
  obtain ⟨e,mono⟩ := RootExposure.keyRank (fun x : A => depth x)
  let o := Y.orderIsoOfFin (size.symm.trans (Fintype.card_coe A).symm)
  let f := (e.trans Fin.revPerm).trans o.toEquiv
  refine ⟨f.toEmbedding.trans (Function.Embedding.subtype _),?_,fun x y h =>
    o.strictMono (Fin.rev_lt_rev.mpr (mono h))⟩
  change Set.range (Subtype.val ∘ f) = (Y : Set V)
  rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,Subtype.range_coe]

end JMCoverEnd

/- One connected core and its ordered exterior in a tree. -/

namespace JMCoverEnd.Fringe

open Finset SimpleGraph
open scoped Classical

variable {U : Type*} [Fintype U] [DecidableEq U]

abbrev outside (K : Finset U) : Finset U := univ \ K

noncomputable def roots (T : SimpleGraph U) (K : Finset U) : Finset U :=
  (outside K).filter fun x => ∃ y ∈ K, T.Adj x y

private theorem has_parent (T : SimpleGraph U) (K : Finset U) (x : roots T K) :
    ∃ y : K, T.Adj x.val y.val := by
  obtain ⟨y,hy,e⟩ := (mem_filter.mp x.property).2
  exact ⟨⟨y,hy⟩,e⟩

noncomputable def parent (T : SimpleGraph U) (K : Finset U) (x : roots T K) : K :=
  (has_parent T K x).choose

theorem parent_adj (T : SimpleGraph U) (K : Finset U) (x : roots T K) : T.Adj x.val (parent T K x).val :=
  (has_parent T K x).choose_spec

/-- Place the remaining vertices in reverse depth order after the boundary roots have received their reserved labels. -/
theorem fill {V : Type*} [LinearOrder V] (T : SimpleGraph U) (hT : T.IsTree)
    (K : Finset U) (kc : (T.induce (K : Set U)).Connected) (t : U) (kt : t ∈ K)
    (G : SimpleGraph V) (W X R : Finset V) (rwSub : R ⊆ W)
    (last : ∀ a ∈ W \ R, ∀ b ∈ R, a < b)
    (balance : (outside K).card + R.card = W.card + (roots T K).card)
    (hWclique : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → G.Adj a b)
    (horder : ∀ a ∈ W, ∀ b ∈ X, a < b)
    (f : K ↪ V) (fm : ∀ x, f x ∈ X) (fe : ∀ {a b : K}, T.Adj a.val b.val → G.Adj (f a) (f b))
    (b : roots T K ↪ V) (bm : ∀ x, b x ∈ R) (be : ∀ x, G.Adj (f (parent T K x)) (b x)) :
    ∃ F : U ↪ V, (∀ x : K, F x.val = f x) ∧ T.map F ≤ G ∧
      (∀ x ∈ K, F x ∈ X) ∧ (∀ x ∉ K, F x ∈ W) ∧ ∀ x ∉ K, ∃! y, T.Adj x y ∧ F x < F y := by
  classical
  let O := outside K
  let J := roots T K
  let L := O \ J
  let Y := W \ R
  have jo : J ⊆ O := filter_subset _ _
  have ko {x : U} (hx : x ∈ O) : x ∉ K := (mem_sdiff.mp hx).2
  have om {x : U} (hx : x ∉ K) : x ∈ O := mem_sdiff.mpr ⟨mem_univ _, hx⟩
  have inL {x : U} (hk : x ∉ K) (hj : x ∉ J) : x ∈ L := mem_sdiff.mpr ⟨om hk,hj⟩
  have cy : L.card = Y.card := by
    have h₁ := card_sdiff_add_card_eq_card jo
    have h₂ := card_sdiff_add_card_eq_card rwSub
    change L.card + J.card = O.card at h₁
    change Y.card + R.card = W.card at h₂
    change O.card + R.card = W.card + J.card at balance
    omega
  obtain ⟨l,lr,ll⟩ := JMCoverEnd.ordered_fill L Y (T.dist t) cy
  have lm (x : L) : l x ∈ Y := show l x ∈ (Y : Set V) from lr ▸ Set.mem_range_self x
  let A : Bool → Finset U | false => J | true => L
  let B : Bool → Finset V | false => R | true => Y
  let label : ∀ i, A i ↪ V | false => b | true => l
  have cut {x} (hi : x ∈ J) : x ∉ K := ko (jo hi)
  have core (x) : x ∈ K ↔ ∀ i, x ∉ A i := by
    refine ⟨fun hk i => ?_,fun h => by_contradiction fun hk => ?_⟩
    · cases i
      · exact fun hi => cut hi hk
      · exact fun hi => ko (mem_sdiff.mp hi).1 hk
    · by_cases hj : x ∈ J
      · exact h false hj
      · exact h true (inL hk hj)
  have own {x i j} (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
    cases i <;> cases j <;> first | rfl | exact ((mem_sdiff.mp hi).2 hj).elim | exact ((mem_sdiff.mp hj).2 hi).elim
  have sep : Pairwise fun i j => Disjoint (B i) (B j) := by
    have dj : Disjoint R Y := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
    intro i j h; cases i <;> cases j <;> first | exact (h rfl).elim | exact dj | exact dj.symm
  have wx : Disjoint W X := disjoint_left.mpr fun z hw hx => (horder z hw z hx).false
  have late (i) : Disjoint (B i) X := by
    cases i
    · exact wx.mono_left rwSub
    · exact wx.mono_left sdiff_subset
  obtain ⟨F,fk,localEq,_,color⟩ := JMCoverEnd.assembleBlocks A B core own sep late f fm label (by
    intro i; cases i; exact bm; exact lm)
  have fj (x : J) : F x = b x := localEq false x
  have fl (x : L) : F x = l x := localEq true x
  have fX {x : U} (hx : x ∈ K) : F x ∈ X := (fk ⟨x,hx⟩).symm ▸ fm ⟨x,hx⟩
  have fW {x : U} (hx : x ∉ K) : F x ∈ W := by
    by_cases hj : x ∈ J
    · exact rwSub ((color false x).mpr hj)
    · exact (mem_sdiff.mp ((color true x).mpr (inL hx hj))).1
  have down {x y : U} (hx : x ∉ K) (hy : y ∈ K) (e : T.Adj x y) : T.dist t y < T.dist t x :=
    JMCoverEnd.outside_deeper hT kc kt hx hy e
  have noBase {x} (hx : x ∉ K) : x ≠ t := fun eq => hx (eq.symm ▸ kt)
  let p := parent T K
  have hp := parent_adj T K
  have parent_unique (x : J) (y : U) (e : T.Adj x.val y) (lt : T.dist t y < T.dist t x.val) :
      y = (p x).val := by
    obtain ⟨z,_,uniq⟩ := RootExposure.unique_parent hT (noBase (cut x.property))
    exact (uniq y ⟨e,lt⟩).trans (uniq _ ⟨hp x,down (cut x.property) (p x).property (hp x)⟩).symm
  have cross {x y : U} (hx : x ∉ K) (hy : y ∈ K) (e : T.Adj x y) : G.Adj (F y) (F x) := by
    let a : J := ⟨x,mem_filter.mpr ⟨om hx,y,hy,e⟩⟩
    have h : p a = ⟨y,hy⟩ := Subtype.ext (parent_unique a y e (down hx hy e)).symm
    rw [fk ⟨y,hy⟩,fj a,← h]
    exact be a
  have rise {x y : U} (hx : x ∉ K) (e : T.Adj x y) (dep : T.dist t y < T.dist t x) : F x < F y := by
    by_cases hy : y ∈ K
    · exact horder _ (fW hx) _ (fX hy)
    have nx : x ∉ J := fun h => hy ((parent_unique ⟨x,h⟩ y e dep).symm ▸ (p ⟨x,h⟩).property)
    let a : L := ⟨x,inL hx nx⟩
    rw [fl a]
    by_cases hj : y ∈ J
    · rw [fj ⟨y,hj⟩]; exact last _ (lm a) _ (bm ⟨y,hj⟩)
    · rw [fl ⟨y,inL hy hj⟩]; exact ll a ⟨y,inL hy hj⟩ dep
  refine ⟨F,fk,(map_le_iff_le_comap ..).mpr ?_,fun _ => fX,fun _ => fW,?_⟩
  · intro x y e
    change G.Adj (F x) (F y)
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
    · rw [fk ⟨x,hx⟩,fk ⟨y,hy⟩]; exact fe e
    · exact cross hy hx e.symm
    · exact (cross hx hy e).symm
    · exact hWclique _ (fW hx) _ (fW hy) (F.injective.ne e.ne)
  intro x hx
  obtain ⟨y,hy,uniq⟩ := RootExposure.unique_parent hT (noBase hx)
  refine ⟨y,⟨hy.1,rise hx hy.1 hy.2⟩,?_⟩
  rintro z ⟨e,lt⟩
  apply uniq z
  refine ⟨e,?_⟩
  rcases RootExposure.edge_levels hT t e with hh | hh
  · have nz : z ∉ K := fun h => (down hx h e).not_ge (by omega)
    exact ((rise nz e.symm (by omega)).not_gt lt).elim
  · omega

end JMCoverEnd.Fringe

/- Direct proper-end embedding with a connected core and unpinned fringe roots. -/
namespace JMCoverEnd

open Finset SimpleGraph
open scoped Classical

/-- Each bad row misses at least `g + 1` reserve vertices. -/
private theorem reserve_bad {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X R : Finset V) (m g q : ℕ)
    (hR : R.card = m + g) (hsize : R.card ≤ 101 * (g + 1))
    (hmiss : ∀ z ∈ R, (X.filter fun x => ¬ G.Adj z x).card ≤ q) :
    (X \ X.filter (fun x => m ≤ (R.filter (G.Adj x)).card)).card ≤ 101 * q := by
  classical
  let Q := X \ X.filter (fun x => m ≤ (R.filter (G.Adj x)).card)
  have hb (x : V) (hx : x ∈ Q) : g + 1 ≤ (R.filter fun z => ¬ G.Adj x z).card := by
    have hs := card_filter_add_card_filter_not (s := R) (G.Adj x)
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    have ht : ¬ m ≤ (R.filter (G.Adj x)).card := fun h => hn (mem_filter.mpr ⟨hx, h⟩)
    omega
  have hbound : Q.card * (g + 1) ≤ R.card * q := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using card_nsmul_le_card_nsmul (s := Q) (t := R)
      (fun x z => ¬ G.Adj x z) hb (fun z hz =>
        (card_le_card (filter_subset_filter _ sdiff_subset)).trans (by simpa only [G.adj_comm] using hmiss z hz))
  exact Nat.le_of_mul_le_mul_right
    (hbound.trans ((Nat.mul_le_mul_right q hsize).trans_eq (by ac_rfl))) (by omega)

private theorem inject_into_pools {I V : Type*} [Fintype I] [DecidableEq V]
    (pool : I → Finset V) (room : ∀ i, Fintype.card I ≤ (pool i).card) :
    ∃ f : I ↪ V, ∀ i, f i ∈ pool i := by
  classical
  obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_exists_injective pool).mp (fun S => by
    obtain rfl | ⟨i, hi⟩ := S.eq_empty_or_nonempty
    · simp
    exact (card_le_univ S).trans ((room i).trans (card_le_card (subset_biUnion_of_mem pool hi))))
  exact ⟨⟨f, inj⟩, mem⟩

open Erdos743.CoverEndSourcePrep

/-- A pendant region can be filled from its own host clique after its complement has been placed. -/
structure ProperWing {U V : Type*} [DecidableEq U] [LinearOrder V] (T : SimpleGraph U) (G : SimpleGraph V)
    (M : Set U) (P : Finset U) (W X : Finset V) (q δ : ℕ) where
  cut : Finset U
  inside : cut ⊆ P
  unmarked : ∀ x ∈ cut, x ∉ markedBoundary T M (P : Set U)
  mass : W.card ≤ cut.card + δ
  good : Finset V
  bad : (X \ good).card ≤ 101*q
  fill (f : U → V) (valid : EndPartial T G (P \ cut) f)
    (inX : ∀ x ∈ P \ cut, f x ∈ X) (fresh : ∀ x ∈ P \ cut, x ∉ M → f x ∈ good) :
    ∃ e : (P : Set U) ↪ V, (∀ x : (P : Set U), x.val ∉ cut → e x = f x.val) ∧
      (∀ x : (P : Set U), x.val ∈ cut → e x ∈ W) ∧ (T.induce (P : Set U)).map e ≤ G ∧
      ∀ x : (P : Set U), x.val ∈ cut → (rightSet (T.induce (P : Set U)) e x).ncard ≤ 1

/-- Select the pendant region and its reserve before the shared core is placed. -/
theorem properWing {U V : Type*} [Finite U] [DecidableEq U] [LinearOrder V]
    (T : SimpleGraph U) (G : SimpleGraph V) (M : Set U) (P : Finset U)
    (W X : Finset V) (q : ℕ) (ht : (T.induce (P : Set U)).IsTree)
    (K₀ : Finset (P : Set U)) (hC : pieceConnectors T M P ⊆ K₀)
    (hK : ((T.induce (P : Set U)).induce (K₀ : Set (P : Set U))).Connected)
    (hShort : 100 * K₀.card ≤ 99 * P.card) (hSize : 20000 * W.card ≤ P.card)
    (hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.Adj u v)
    (hmiss : ∀ u ∈ W, (X.filter fun v => ¬ G.Adj u v).card ≤ q)
    (hLater : ∀ u ∈ W, ∀ v ∈ X, u < v) :
    Nonempty (ProperWing T G M P W X q ((leafCount T M (P : Set U) - 1) / 100)) := by
  classical
  let S := T.induce (P : Set U)
  let C := pieceConnectors T M P
  let ℓ := leafCount T M (P : Set U)
  let g := min W.card ((ℓ - 1) / 100)
  have hg : g ≤ (ℓ - 1) / 100 := min_le_right ..
  have hgW : g ≤ W.card := min_le_left ..
  have cardP : Fintype.card (P : Set U) = P.card := Fintype.card_coe P
  rw [← cardP] at hShort hSize
  obtain ⟨B, hKB, hB, _, hBC, hBsize⟩ := connector_core_size S ht K₀ C hK hC
  have leaf_bound (A : Finset (P : Set U)) (hCA : C ⊆ A) :
      Nat.card {u : (P : Set U) // u ∉ A ∧ ∃! v, S.Adj u v} ≤ ℓ :=
    (Nat.card_mono (Set.toFinite {u : (P : Set U) | u ∉ C ∧ ∃! v, S.Adj u v})
      (fun _ h => ⟨fun hu => h.1 (hCA hu),h.2⟩)).trans (piece_leaf_budget T M P)
  have hspace : B.card + (W.card - g) ≤ Fintype.card (P : Set U) := by
    by_cases h : W.card ≤ (ℓ - 1) / 100
    · simpa [g, min_eq_left h] using card_le_univ B
    · have upper := leaf_bound K₀ hC
      have low := (Nat.div_lt_iff_lt_mul (by decide : 0 < 100)).mp (Nat.lt_of_not_ge h)
      omega
  obtain ⟨K, bK, ck, kc⟩ := Erdos743.TreePieces.exists_connected_core_extension S ht.connected
    B hB (Fintype.card (P : Set U) - (W.card - g))
    (Nat.le_sub_of_add_le hspace) (Nat.sub_le ..)
  have cK : C ⊆ K := hC.trans (hKB.trans bK)
  let J := Fringe.roots S K
  have jSpec (x : (P : Set U)) (hx : x ∈ J) :
      x ∉ K ∧ ∃ y ∈ K, S.Adj x y := by
    simpa only [J, Fringe.roots, Fringe.outside, mem_filter, mem_sdiff, mem_univ, true_and] using hx
  have jLeaf : J.card ≤ ℓ := (attachment_card ht kc J jSpec).trans (leaf_bound K cK)
  have outside_card : (Fringe.outside K).card = W.card - g := by
    rw [Fringe.outside, card_sdiff_of_subset (subset_univ K), card_univ, ck]
    omega
  have jReserve : J.card + g ≤ W.card := by
    have h := card_le_card (filter_subset _ _ : J ⊆ Fringe.outside K)
    rw [outside_card] at h
    exact (Nat.le_sub_iff_add_le hgW).mp h
  have bound : J.card + g ≤ 101 * (g + 1) := by omega
  obtain ⟨R, rwSub, cr, last⟩ := exists_rightmost_reserve W (J.card + g) jReserve
  let good := X.filter fun v => J.card ≤ (R.filter (G.Adj v)).card
  have bad : (X \ good).card ≤ 101 * q :=
    reserve_bad G X R J.card g q cr (cr ▸ bound) (fun z hz => hmiss z (rwSub hz))
  let val : (P : Set U) ↪ U := ⟨Subtype.val, Subtype.val_injective⟩
  let cut := (Fringe.outside K).map val
  have memCut (x : (P : Set U)) : x.val ∈ cut ↔ x ∉ K := by
    change val x ∈ (Fringe.outside K).map val ↔ _
    simp [Fringe.outside]
  refine ⟨⟨cut, ?_, ?_, ?_, good, bad, ?_⟩⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.property
  · intro x hx hm
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact (mem_sdiff.mp hy).2 (cK ((mem_pieceConnectors T M P y).mpr hm))
  · change W.card ≤ ((Fringe.outside K).map val).card + (ℓ - 1) / 100
    rw [card_map, outside_card]
    omega
  · intro f valid inX fresh
    have inCore (x : K) : x.val.val ∈ P \ cut :=
      mem_sdiff.mpr ⟨x.val.property, fun h => (memCut x.val).mp h x.property⟩
    let φ : K ↪ V := ⟨fun x => f x.val.val, fun a b e =>
      Subtype.ext (Subtype.ext (valid.inj (inCore a) (inCore b) e))⟩
    have sees (x : J) : φ (Fringe.parent S K x) ∈ good := by
      let y := Fringe.parent S K x
      apply fresh _ (inCore y)
      intro hm
      have hc : y.val ∈ C := (mem_pieceConnectors T M P y.val).mpr
        (mark_mem_boundary T M _ y.val.property hm)
      exact (jSpec x x.property).1 (bK (hBC y.val hc x (Fringe.parent_adj S K x).symm))
    obtain ⟨b, hb⟩ := inject_into_pools (fun x : J => R.filter (G.Adj (φ (Fringe.parent S K x))))
      (fun x => by rw [Fintype.card_coe]; exact (mem_filter.mp (sees x)).2)
    obtain ⟨⟨t, kt⟩⟩ := kc.nonempty
    obtain ⟨F, hF, hmap, _, hW, hright⟩ := Fringe.fill S ht K kc t kt G W X R rwSub last
      (by change (Fringe.outside K).card + R.card = W.card + J.card; rw [outside_card,cr]; omega)
      hclique hLater φ (fun x => inX _ (inCore x))
      (fun {a b : K} e => valid.adj (inCore a) (inCore b) e) b
      (fun x => (mem_filter.mp (hb x)).1) (fun x => (mem_filter.mp (hb x)).2)
    refine ⟨F, ?_, fun x hx => hW x ((memCut x).mp hx), hmap, ?_⟩
    · intro x hx
      exact hF ⟨x, by by_contra h; exact hx ((memCut x).mpr h)⟩
    · intro x hx
      obtain ⟨_, _, unique⟩ := hright x ((memCut x).mp hx)
      exact (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb =>
        (unique a ha).trans (unique b hb).symm

end JMCoverEnd

/- Map a selected source piece into either one host clique or a two-colour
host at a turn, reusing the common partial-map assembly. -/
namespace JMCoverEnd

open SimpleGraph Finset
open Erdos743.CoverEndSourcePrep
open scoped Classical

/-- Host constraints for the local end construction. -/
structure EndHost {V : Type*} [Fintype V] [LinearOrder V]
    (G H : SimpleGraph V) (W X : Finset V) (d q : ℕ) : Prop where
  complete : ∀ a b, a ≠ b → G.Adj a b ∨ H.Adj a b
  degree : ∀ a, (univ.filter fun b => H.Adj a b).card ≤ d
  later : ∀ a ∈ W, ∀ b ∈ X, a < b
  missing : ∀ a ∈ W, (X.filter fun b => ¬ G.Adj a b).card ≤ q

end JMCoverEnd

/- Combine local coverage certificates and extend into the later pool.
The rightward-degree bound only needs to hold for extensions of the certificate. -/
namespace JMCoverEnd

open SimpleGraph Finset
open scoped Classical

structure EndCoverage {U V : Type*} [DecidableEq U] [LinearOrder V]
    (T : SimpleGraph U) (G : SimpleGraph V) (D : Finset U) (f : U → V)
    (W X : Finset V) (r : V → ℕ) (g : ℕ) : Prop where
  embedding : EndPartial T G D f
  range : ∀ u ∈ D, f u ∈ W ∨ f u ∈ X
  gap : (W.filter fun z => z ∉ f '' (D : Set U)).card ≤ g
  right : ∀ f' : U → V, (∀ x ∈ D, f' x = f x) → ∀ u ∈ D, f u ∈ W →
    (rightSet T f' u).ncard ≤ r (f' u)

theorem EndCoverage.initial {U V : Type*} [DecidableEq U] [LinearOrder V]
    {T : SimpleGraph U} {G : SimpleGraph V} {D : Finset U} {f : U → V}
    (hf : EndPartial T G D f) (X : Finset V) (r : V → ℕ) (hX : ∀ u ∈ D, f u ∈ X) :
    EndCoverage T G D f ∅ X r 0 :=
  ⟨hf, fun u hu => Or.inr (hX u hu), by simp, fun _ _ _ _ hv => (notMem_empty _ hv).elim⟩

/-- Adding a connected piece can create at most one new component. -/
theorem component_attach {U : Type*} [Finite U] (T : SimpleGraph U) (D A : Set U)
    (hA : (T.induce A).Preconnected) :
    Nat.card (T.induce (D ∪ A)).ConnectedComponent ≤ Nat.card (T.induce D).ConnectedComponent + 1 := by
  rcases A.eq_empty_or_nonempty with empty | ⟨v,hv⟩
  · rw [empty, Set.union_empty]
    exact Nat.le_succ _
  let a : A := ⟨v,hv⟩
  let i := (T.induceHomOfLE (Set.subset_union_left (s := D) (t := A))).toHom
  let j := (T.induceHomOfLE (Set.subset_union_right (s := D) (t := A))).toHom
  let cover : Option (T.induce D).ConnectedComponent → (T.induce (D ∪ A)).ConnectedComponent
    | none => (T.induce (D ∪ A)).connectedComponentMk (j a)
    | some c => c.map i
  rw [← Finite.card_option]
  apply Nat.card_le_card_of_surjective cover
  intro c
  obtain ⟨x,rfl⟩ := c.exists_rep
  rcases x.property with h | h
  · exact ⟨some ((T.induce D).connectedComponentMk ⟨x.val,h⟩),rfl⟩
  · exact ⟨none, ConnectedComponent.sound ((hA a ⟨x.val,h⟩).map j)⟩

/-- Finish an assembled local cover in the later pool without changing its
actual coverage and rightward counts. -/
theorem EndCoverage.finish {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [LinearOrder V]
    {T : SimpleGraph U} {G H : SimpleGraph V} {D : Finset U} {f : U → V} {W X : Finset V}
    {r : V → ℕ} {g d κ : ℕ} (h : EndCoverage T G D f W X r g) (ht : T.IsTree)
    (complete : ∀ a b, a ≠ b → G.Adj a b ∨ H.Adj a b)
    (hdeg : ∀ a, (univ.filter fun b => H.Adj a b).card ≤ d)
    (hLater : ∀ a ∈ W, ∀ b ∈ X, a < b)
    (hκ : 1 ≤ κ) (hcomp : Nat.card (T.induce (D : Set U)).ConnectedComponent ≤ κ)
    (hBudget : Fintype.card U + κ * d ≤ X.card) :
    ∃ F : U ↪ V, (∀ x ∈ D, F x = f x) ∧ T.map F ≤ G ∧
      Set.range F ⊆ (↑W : Set V) ∪ ↑X ∧
      (W.filter fun z => z ∉ Set.range F).card ≤ g ∧
      ∀ x, F x ∈ W → (rightSet T F x).ncard ≤ r (F x) := by
  classical
  obtain ⟨f', hf', hagree, hX⟩ := h.embedding.extend ht complete hdeg (E := univ) (subset_univ D) hκ hcomp X
    (by simpa only [card_univ] using hBudget)
  let F : U ↪ V := ⟨f', by simpa only [coe_univ, Set.injOn_univ] using hf'.inj⟩
  have hFX : ∀ x ∉ D, F x ∈ X := fun x hx => hX x (mem_sdiff.mpr ⟨mem_univ _, hx⟩)
  have hFagree (x : U) (hx : x ∈ D) : F x = f x := hagree x hx
  refine ⟨F, hFagree, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨_, x, y, he, rfl, rfl⟩
    exact hf'.adj (mem_univ _) (mem_univ _) he
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ D
    · rw [hFagree x hx]; exact h.range x hx
    · exact Or.inr (hFX x hx)
  · apply (card_le_card ?_).trans h.gap
    intro z hz
    obtain ⟨hw, hnot⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hw, by
      rintro ⟨x, hx, rfl⟩
      exact hnot ⟨x, hFagree x hx⟩⟩
  · intro x hx
    have hD : x ∈ D := by
      by_contra hNot
      exact (lt_irrefl _) (hLater _ hx _ (hFX x hNot))
    exact h.right F hFagree x hD (hFagree x hD ▸ hx)

end JMCoverEnd

namespace JMCoverEnd.Spine

open SimpleGraph Erdos743.TreePieces
open scoped Classical

variable {U : Type*} {T : SimpleGraph U} {u v : U}

structure Projection (p : T.Walk u v) where
  rank : U → Fin (p.length + 1)
  at_spine : ∀ i : Fin (p.length + 1), rank (p.getVert i) = i
  connect : ∀ x, ∃ q : T.Walk x (p.getVert (rank x)), ∀ y ∈ q.support, rank y = rank x
  cross : ∀ {x y}, T.Adj x y → rank x < rank y →
    (rank x).val + 1 = (rank y).val ∧ x = p.getVert (rank x) ∧ y = p.getVert (rank y)

theorem dist_start (ht : T.IsTree) (p : T.Walk u v) (hp : p.IsPath) {i : ℕ}
    (hi : i ≤ p.length) : T.dist u (p.getVert i) = i := by
  rw [tree_path_length ht _ (hp.take i), Walk.take_length, min_eq_left hi]

theorem dist_end (ht : T.IsTree) (p : T.Walk u v) (hp : p.IsPath) (i : ℕ) :
    T.dist v (p.getVert i) = p.length - i := by
  rw [SimpleGraph.dist_comm, tree_path_length ht _ (hp.drop i), Walk.drop_length]

noncomputable def project (ht : T.IsTree) (p : T.Walk u v) (hp : p.IsPath) : Projection p := by
  let K : Set U := {x | x ∈ p.support}
  let R := coreRetract T ht K p.connected_induce_support
  let node (i : Fin (p.length + 1)) : K := ⟨p.getVert i, p.getVert_mem_support i⟩
  let e := Equiv.ofBijective node ⟨fun i j h => Fin.ext (hp.getVert_injOn
    (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) (congrArg Subtype.val h)), by
      rintro ⟨x,hx⟩
      obtain ⟨i,hi,hle⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      exact ⟨⟨i,Nat.lt_succ_iff.mpr hle⟩,Subtype.ext hi⟩⟩
  let rank (x : U) := e.symm (R.root x)
  have identified (x : U) : p.getVert (rank x) = (R.root x).val :=
    congrArg Subtype.val (e.apply_symm_apply (R.root x))
  refine ⟨rank, fun i => (congrArg e.symm (R.on_core _ (node i).property)).trans
      (e.symm_apply_apply i), ?_, ?_⟩
  · intro x
    obtain ⟨q,hq⟩ := R.connect x
    rw [identified]
    exact ⟨q,fun y hy => congrArg e.symm (hq y hy)⟩
  · intro x y h lt
    have hx : x ∈ K := by by_contra nx; exact lt.ne (congrArg e.symm (R.exterior_eq nx h))
    have hy : y ∈ K := by by_contra ny; exact lt.ne (congrArg e.symm (R.exterior_eq ny h.symm).symm)
    have at_x : p.getVert (rank x) = x := (identified x).trans (congrArg Subtype.val (R.on_core x hx))
    have at_y : p.getVert (rank y) = y := (identified y).trans (congrArg Subtype.val (R.on_core y hy))
    have step := ht.dist_eq_dist_add_one_of_adj u h
    rw [← at_x, ← at_y, dist_start ht p hp (Nat.lt_succ_iff.mp (rank x).isLt),
      dist_start ht p hp (Nat.lt_succ_iff.mp (rank y).isLt)] at step
    exact ⟨by change (rank x).val < (rank y).val at lt; omega, at_x.symm, at_y.symm⟩

namespace Projection
variable {p : T.Walk u v} (P : Projection p)

def interval (a b : ℕ) : Set U := {x | a ≤ (P.rank x).val ∧ (P.rank x).val < b}

@[simp] theorem mem_interval {a b : ℕ} {x : U} :
    x ∈ P.interval a b ↔ a ≤ (P.rank x).val ∧ (P.rank x).val < b := Iff.rfl

theorem rank_getVert {i : ℕ} (hi : i ≤ p.length) : (P.rank (p.getVert i)).val = i :=
  congrArg Fin.val (P.at_spine ⟨i, by omega⟩)

theorem spine_mem_interval {a b i : ℕ} (hi : i ≤ p.length) :
    p.getVert i ∈ P.interval a b ↔ a ≤ i ∧ i < b := by
  rw [mem_interval, P.rank_getVert hi]

@[simp] theorem rank_start : (P.rank u).val = 0 := by
  simpa only [Walk.getVert_zero] using P.rank_getVert (Nat.zero_le _)

@[simp] theorem rank_end : (P.rank v).val = p.length := by
  simpa only [Walk.getVert_length] using P.rank_getVert (le_refl p.length)

/-- Interior guard vertices at distance at least two in rank neither coincide
with nor meet either endpoint, including when endpoints have branches. -/
theorem away_from_pins {x : U} (hleft : 2 ≤ (P.rank x).val)
    (hright : (P.rank x).val + 2 ≤ p.length) :
    x ≠ u ∧ x ≠ v ∧ ¬ T.Adj u x ∧ ¬ T.Adj v x := by
  have hu := P.rank_start
  have hv := P.rank_end
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; rw [h, hu] at hleft; omega
  · intro h; rw [h, hv] at hright; omega
  · intro h
    have e := (P.cross h (show (P.rank u).val < (P.rank x).val by omega)).1
    omega
  · intro h
    have e := (P.cross h.symm (show (P.rank x).val < (P.rank v).val by omega)).1
    omega

theorem interval_tree (ht : T.IsTree) {a b : ℕ} (hab : a < b) (ha : a ≤ p.length) :
    (T.induce (P.interval a b)).IsTree := by
  let I := P.interval a b
  let z : I := ⟨p.getVert a, (P.spine_mem_interval ha).mpr ⟨le_rfl,hab⟩⟩
  have hr (i : ℕ) (hlo : a ≤ i) (hi : i ≤ p.length) (hhi : i < b) :
      (T.induce I).Reachable z ⟨p.getVert i, (P.spine_mem_interval hi).mpr ⟨hlo,hhi⟩⟩ := by
    induction i, hlo using Nat.le_induction with
    | base => exact .rfl
    | succ i h ih =>
      exact (ih (by omega) (by omega)).trans (Adj.reachable (p.adj_getVert_succ (by omega)))
  refine ⟨(connected_iff_exists_forall_reachable _).mpr ⟨z, ?_⟩,ht.isAcyclic.induce I⟩
  rintro ⟨x,hx⟩
  obtain ⟨q,hq⟩ := P.connect x
  exact (hr (P.rank x).val hx.1 (Nat.lt_succ_iff.mp (P.rank x).isLt) hx.2).trans
    ⟨(q.induce I (fun y hy => P.mem_interval.mpr ((hq y hy).symm ▸ P.mem_interval.mp hx))).reverse⟩

/-- Edges leaving a consecutive union of atoms are its two boundary spine edges. -/
theorem interval_exit {a b : ℕ} {x y : U} (hx : x ∈ P.interval a b)
    (hy : y ∉ P.interval a b) (e : T.Adj x y) :
    (0 < a ∧ x = p.getVert a ∧ y = p.getVert (a-1)) ∨
      (b ≤ p.length ∧ x = p.getVert (b-1) ∧ y = p.getVert b) := by
  have hr := P.mem_interval.mp hx
  have hs := mt P.mem_interval.mpr hy
  by_cases lo : (P.rank y).val < a
  · obtain ⟨step, ey, ex⟩ := P.cross e.symm (show P.rank y < P.rank x from by omega)
    exact Or.inl ⟨by omega, ex.trans (congrArg p.getVert (by omega)),
      ey.trans (congrArg p.getVert (by omega))⟩
  · obtain ⟨step, ex, ey⟩ := P.cross e (show P.rank x < P.rank y from by omega)
    exact Or.inr ⟨by have := (P.rank y).isLt; omega,
      ex.trans (congrArg p.getVert (by omega)), ey.trans (congrArg p.getVert (by omega))⟩

theorem singleton_degree [Finite U] {i : ℕ} (hi : i ≤ p.length)
    (hS : P.interval i (i+1) = {p.getVert i}) : (T.neighborSet (p.getVert i)).ncard ≤ 2 := by
  have hx : p.getVert i ∈ P.interval i (i+1) := (P.spine_mem_interval hi).mpr ⟨le_rfl, by omega⟩
  refine (Set.ncard_le_ncard (t := {p.getVert (i-1),p.getVert (i+1)}) ?_).trans ?_
  · intro y e
    have hy : y ∉ P.interval i (i+1) := by simpa only [hS, Set.mem_singleton_iff] using e.ne.symm
    rcases P.interval_exit hx hy e with ⟨_,_,h⟩ | ⟨_,_,h⟩
    · exact Or.inl h
    · exact Or.inr h
  · simpa using Set.ncard_insert_le (p.getVert (i-1)) {p.getVert (i+1)}

noncomputable def cut (i : Fin (p.length + 2)) : ℕ := (P.interval 0 i).ncard

theorem cut_bound [Fintype U] (i : Fin (p.length + 2)) : P.cut i ≤ Fintype.card U := by
  simpa [cut] using Set.ncard_le_ncard (Set.subset_univ (P.interval 0 i))

theorem interval_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    P.interval a b ∪ P.interval b c = P.interval a c := by
  ext x
  simp only [Set.mem_union, mem_interval]
  omega

theorem interval_disjoint {a b c d : ℕ} (hbc : b ≤ c) :
    Disjoint (P.interval a b) (P.interval c d) := Set.disjoint_left.mpr fun _ hl hr =>
  (P.mem_interval.mp hl).2.not_ge (hbc.trans (P.mem_interval.mp hr).1)

theorem card_interval [Finite U] {a b : Fin (p.length + 2)} (hab : a ≤ b) :
    (P.interval a b).ncard = P.cut b - P.cut a := by
  have hc := Set.ncard_union_eq (P.interval_disjoint (a := 0) (b := a) (d := b) le_rfl)
    (Set.toFinite _) (Set.toFinite _)
  rw [P.interval_split (Nat.zero_le a) hab] at hc
  dsimp only [cut]
  omega

theorem cut_strict [Finite U] : StrictMono P.cut := by
  intro a b lt
  have ha : a.val ≤ p.length := by have := b.isLt; change a.val < b.val at lt; omega
  have pos : 0 < (P.interval a b).ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    ⟨p.getVert a, (P.spine_mem_interval ha).mpr ⟨le_rfl,lt⟩⟩
  rw [P.card_interval lt.le] at pos
  omega

theorem singleton_interval [Finite U] {a b : Fin (p.length + 2)}
    (hab : a < b) (hcard : P.cut b - P.cut a = 1) : P.interval a b = {p.getVert a} := by
  have ha : a.val ≤ p.length := by have := b.isLt; change a.val < b.val at hab; omega
  obtain ⟨x,ex⟩ := Set.ncard_eq_one.mp ((P.card_interval hab.le).trans hcard)
  have hx : p.getVert a ∈ ({x} : Set U) := ex ▸ (P.spine_mem_interval ha).mpr ⟨le_rfl,hab⟩
  exact (Set.mem_singleton_iff.mp hx).symm ▸ ex

end Projection

end JMCoverEnd.Spine

/- # Exact placement of a finite pattern among cumulative spine cuts -/

namespace Erdos743.Tube

open Finset

theorem tube_indices {n p : ℕ} (cut : Fin (p+1) → ℕ) (strict : StrictMono cut)
    (bound : ∀ i, cut i ≤ n) (dense : 99*n ≤ 100*p) (a b : ℕ)
    (large : 80000*(a+1+b) ≤ n) :
    ∃ l t u r : Fin (p+1), 2 ≤ l.val ∧ l ≤ t ∧ u.val = t.val+1 ∧
      u ≤ r ∧ r.val+2 ≤ p ∧ cut t = cut l+a ∧ cut u = cut t+1 ∧ cut r = cut u+b := by
  classical
  let lo : Fin (p+1) := ⟨2, by omega⟩
  let hi : Fin (p+1) := ⟨p-2, by omega⟩
  let good := (Icc lo hi).map ⟨cut,strict.injective⟩
  let gaps := range (n+1) \ good
  have hgood : good ⊆ range (n+1) := by
    rintro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (bound i))
  have ngaps : gaps.card = n+1-(p-3) := by
    rw [card_sdiff_of_subset hgood, card_range, card_map, Fin.card_Icc]
    dsimp [lo, hi]
    omega
  let starts := range (n-(a+b))
  let k : Fin 4 → ℕ := ![0,a,a+1,a+1+b]
  let blocked (i : Fin 4) := starts.filter fun s => s+k i ∈ gaps
  have pop : (univ.biUnion blocked).card ≤ 4*gaps.card := card_biUnion_le.trans
    ((sum_le_sum fun i _ => card_le_card_of_injOn (·+k i) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => Nat.add_right_cancel e)).trans (by simp))
  have room : (univ.biUnion blocked).card < starts.card := by
    rw [ngaps] at pop
    change _ < (range _).card
    rw [card_range]
    omega
  obtain ⟨s,hs,clear⟩ := not_subset.mp (fun h => room.not_ge (card_le_card h))
  have hit (i : Fin 4) : ∃ j ∈ Icc lo hi, cut j = s+k i := by
    have lim := mem_range.mp hs
    have hi : k i ≤ a+1+b := by fin_cases i <;> simp [k, show a ≤ a+1+b by omega]
    have yes : s+k i ∈ range (n+1) := mem_range.mpr (by omega)
    have h : s+k i ∈ good := by
      by_contra nmem
      exact clear (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hs,mem_sdiff.mpr ⟨yes,nmem⟩⟩⟩)
    exact mem_map.mp h
  obtain ⟨l,hl,el⟩ := hit 0
  obtain ⟨t,_,et⟩ := hit 1
  obtain ⟨u,_,eu⟩ := hit 2
  obtain ⟨r,hr,er⟩ := hit 3
  simp [k] at el et eu er
  have step : u.val = t.val+1 := by
    have lt : t < u := strict.lt_iff_lt.mp (by omega)
    let j : Fin (p+1) := ⟨t.val+1, by exact lt_of_le_of_lt (Nat.succ_le_of_lt lt) u.isLt⟩
    have jle : j ≤ u := Nat.succ_le_of_lt lt
    have left := strict (show t < j from Nat.lt_succ_self _)
    have right := strict.monotone jle
    exact congrArg Fin.val (strict.injective (by omega : cut u = cut j))
  have hl' : 2 ≤ l.val := (mem_Icc.mp hl).1
  have hr' : r.val ≤ p-2 := (mem_Icc.mp hr).2
  exact ⟨l,t,u,r,hl',strict.le_iff_le.mp (by omega),step,
    strict.le_iff_le.mp (by omega),by omega,by omega,by omega,by omega⟩

end Erdos743.Tube

/- An exactly sized tube occupies its two ordered colour cliques and the turn. -/

namespace JMCoverEnd

open Finset SimpleGraph

variable {U V : Type*} [DecidableEq U] [LinearOrder V]
variable {T : SimpleGraph U} {G : SimpleGraph V}

private theorem distance_cap [Finite U] (tree : T.IsTree) {S : Finset U} {r t : U}
    {g : U → V} (turn : ∀ x ∈ S, g t ≤ g x)
    (ord : ∀ x ∈ S, ∀ y ∈ S, T.dist r y < T.dist r x → g x < g y)
    (out : ∀ x ∈ S, ∀ y ∉ S, y ≠ t → T.Adj x y → T.dist r y < T.dist r x)
    {x : U} (hx : x ∈ S) : (rightSet T g x).ncard ≤ 1 := by
  apply (Set.ncard_le_one (s := rightSet T g x)).mpr
  have closer (y : U) (hy : y ∈ rightSet T g x) : T.dist r y < T.dist r x := by
    by_cases yes : y ∈ S
    · rcases RootExposure.edge_levels tree r hy.1 with rise | fall
      · exact (lt_asymm hy.2 (ord y yes x hx (by omega))).elim
      · omega
    · exact out x hx y yes (fun e => (not_lt_of_ge (turn x hx)) (e ▸ hy.2)) hy.1
  intro y hy z hz
  have ne : x ≠ r := by
    intro e
    have d := closer y hy
    rw [e, dist_self] at d
    omega
  obtain ⟨_,_,unique⟩ := RootExposure.unique_parent tree ne
  exact (unique y ⟨hy.1, closer y hy⟩).trans (unique z ⟨hz.1, closer z hz⟩).symm

/-- Place the two sides by distance from the outer pins, with the turn below both sides. -/
theorem placeTube [Finite U] (tree : T.IsTree) (L R : Finset U) (A B : Finset V) (t u v : U) (w : V)
    (hLR : Disjoint L R) (htL : t ∉ L) (htR : t ∉ R)
    (noCross : ∀ x ∈ L, ∀ y ∈ R, ¬ T.Adj x y)
    (left : ∀ x ∈ L, ∀ y ∉ L, y ≠ t → T.Adj x y → T.dist u y < T.dist u x)
    (right : ∀ x ∈ R, ∀ y ∉ R, y ≠ t → T.Adj x y → T.dist v y < T.dist v x)
    (turn : (T.neighborSet t).ncard ≤ 2)
    (hA : A.card = L.card) (hB : B.card = R.card) (hAB : Disjoint A B)
    (clA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (clB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (low : ∀ v ∈ A ∪ B, w < v) (attach : ∀ v ∈ A ∪ B, G.Adj w v) :
    ∃ f : U → V, EndPartial T G (insert t (L ∪ R)) f ∧ f t = w ∧
      (insert t (L ∪ R)).image f = insert w (A ∪ B) ∧
      ∀ g : U → V, (∀ x ∈ insert t (L ∪ R), g x = f x) →
        ∀ x ∈ insert t (L ∪ R), (rightSet T g x).ncard ≤ if x = t then 2 else 1 := by
  classical
  obtain ⟨p,hp,hpl⟩ := ordered_fill L A (T.dist u) hA.symm
  obtain ⟨q,hq,hql⟩ := ordered_fill R B (T.dist v) hB.symm
  let f (x : U) : V := if hx : x ∈ L then p ⟨x, hx⟩ else if hx : x ∈ R then q ⟨x, hx⟩ else w
  have fL (x) (hx : x ∈ L) : f x = p ⟨x, hx⟩ := dif_pos hx
  have fR (x) (hx : x ∈ R) : f x = q ⟨x, hx⟩ :=
    (dif_neg (fun hxL => Finset.disjoint_left.mp hLR hxL hx)).trans (dif_pos hx)
  have ft : f t = w := (dif_neg htL).trans (dif_neg htR)
  have imageSide {S : Finset U} {C : Finset V} {e : S ↪ V}
      (range : Set.range e = (C : Set V)) (agree : ∀ x : S, f x.val = e x) : S.image f = C := by
    ext v
    rw [Finset.mem_image]
    change (∃ x ∈ S, f x = v) ↔ v ∈ (C : Set V)
    rw [← range]
    exact ⟨fun ⟨x, hx, he⟩ => ⟨⟨x, hx⟩, (agree ⟨x, hx⟩).symm.trans he⟩,
      fun ⟨x, h⟩ => ⟨x.val, x.property, (agree x).trans h⟩⟩
  have imageL := imageSide hp (fun x => fL _ x.property)
  have imageR := imageSide hq (fun x => fR _ x.property)
  have imageD : (insert t (L ∪ R)).image f = insert w (A ∪ B) := by
    rw [Finset.image_insert, Finset.image_union, imageL, imageR, ft]
  have memL x (hx : x ∈ L) : f x ∈ A := imageL ▸ Finset.mem_image_of_mem f hx
  have memR x (hx : x ∈ R) : f x ∈ B := imageR ▸ Finset.mem_image_of_mem f hx
  have casesD {x} (hx : x ∈ insert t (L ∪ R)) : x = t ∨ x ∈ L ∨ x ∈ R := by
    simpa only [mem_insert, mem_union] using hx
  have fromTurn {x} (hx : x ∈ insert t (L ∪ R)) (htx : T.Adj t x) : G.Adj (f t) (f x) := by
    rw [ft]
    apply attach
    rcases casesD hx with rfl | h | h
    · exact (htx.ne rfl).elim
    · exact mem_union_left _ (memL x h)
    · exact mem_union_right _ (memR x h)
  have inj : Set.InjOn f (↑(insert t (L ∪ R) : Finset U) : Set U) := by
    apply Finset.injOn_of_card_image_eq
    have hw : w ∉ A ∪ B := fun hm => (lt_irrefl w) (low w hm)
    have ht : t ∉ L ∪ R := fun hm => (mem_union.mp hm).elim htL htR
    rw [imageD, card_insert_of_notMem hw, card_insert_of_notMem ht,
      card_union_of_disjoint hAB, card_union_of_disjoint hLR, hA, hB]
  refine ⟨f, ⟨inj, ?_⟩, ft, imageD, ?_⟩
  · intro x y hx hy adj
    rcases casesD hx with hxt | hxL | hxR
    · subst x
      exact fromTurn hy adj
    · rcases casesD hy with hyt | hyL | hyR
      · subst y
        exact (fromTurn hx adj.symm).symm
      · exact clA _ (memL x hxL) _ (memL y hyL) (fun eq => adj.ne (inj hx hy eq))
      · exact (noCross _ hxL _ hyR adj).elim
    · rcases casesD hy with hyt | hyL | hyR
      · subst y
        exact (fromTurn hx adj.symm).symm
      · exact (noCross _ hyL _ hxR adj.symm).elim
      · exact clB _ (memR x hxR) _ (memR y hyR) (fun eq => adj.ne (inj hx hy eq))
  · intro g agree x hx
    have gt : g t = w := (agree t (mem_insert_self _ _)).trans ft
    have gL (u : L) : g u.val = p u :=
      (agree u.val (mem_insert_of_mem (mem_union_left _ u.property))).trans (fL _ u.property)
    have gR (u : R) : g u.val = q u :=
      (agree u.val (mem_insert_of_mem (mem_union_right _ u.property))).trans (fR _ u.property)
    rcases casesD hx with hxt | hx | hx
    · subst x
      rw [if_pos rfl]
      exact (Set.ncard_le_ncard (show rightSet T g t ⊆ T.neighborSet t from fun _ h => h.1)).trans turn
    · rw [if_neg (show x ≠ t from fun eq => htL (eq ▸ hx))]
      exact distance_cap tree (fun a ha => by
        rw [gt, gL ⟨a,ha⟩, ← fL a ha]
        exact (low _ (mem_union_left _ (memL a ha))).le)
        (fun a ha b hb h => by rw [gL ⟨a,ha⟩, gL ⟨b,hb⟩]; exact hpl _ _ h) left hx
    · rw [if_neg (show x ≠ t from fun eq => htR (eq ▸ hx))]
      exact distance_cap tree (fun a ha => by
        rw [gt, gR ⟨a,ha⟩, ← fR a ha]
        exact (low _ (mem_union_right _ (memR a ha))).le)
        (fun a ha b hb h => by rw [gR ⟨a,ha⟩, gR ⟨b,hb⟩]; exact hql _ _ h) right hx

end JMCoverEnd

/- Exact embedding of two ordered colour classes in a closed spine interval. -/

namespace JMCoverEnd
open Finset SimpleGraph
open scoped Classical

/-- Occupy both host colour classes and their least vertex, without approaching either pin. -/
theorem seedTube {U V : Type*} [Fintype U] [DecidableEq U] [LinearOrder V]
    {T : SimpleGraph U} (tree : T.IsTree) {x y : U} (p : T.Walk x y) (path : p.IsPath)
    (dense : 99*Fintype.card U ≤ 100*(p.length+1)) {G : SimpleGraph V}
    (A B : Finset V) (w : V) (large : 80000*(A.card+1+B.card) ≤ Fintype.card U)
    (sep : Disjoint A B) (clA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (clB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (low : ∀ v ∈ A ∪ B, w < v) (attach : ∀ v ∈ A ∪ B, G.Adj w v) :
    ∃ (S : Finset U) (f : U → V) (t : U), EndPartial T G S f ∧ S.image f = insert w (A ∪ B) ∧
      t ∈ S ∧ f t = w ∧ (T.induce (S : Set U)).Preconnected ∧
      (∀ z ∈ S, z ≠ x ∧ z ≠ y ∧ ¬T.Adj x z ∧ ¬T.Adj y z) ∧
      ∀ g : U → V, (∀ z ∈ S, g z = f z) → ∀ z ∈ S,
        (rightSet T g z).ncard ≤ if z = t then 2 else 1 := by
  classical
  let P := Spine.project tree p path
  obtain ⟨l,t,u,r,hl, hlt, hu, hur, hr, cL, cT, cR⟩ := Erdos743.Tube.tube_indices P.cut
    P.cut_strict P.cut_bound dense A.card B.card large
  have lt' : l.val ≤ t.val := hlt
  have ur' : u.val ≤ r.val := hur
  have tu : t < u := show t.val < u.val by omega
  have tbound : t.val < p.length := by omega
  let L := (P.interval l t).toFinset
  let R := (P.interval u r).toFinset
  let v := p.getVert t
  let S := insert v (L ∪ R)
  have turn := P.singleton_interval tu (by omega : P.cut u - P.cut t = 1)
  have whole : (S : Set U) = P.interval l r := by
    rw [← P.interval_split lt' (tu.le.trans hur), ← P.interval_split tu.le hur, turn]
    ext z
    simp [S, L, R, v]
  have ranks {z : U} (hz : z ∈ S) := P.mem_interval.mp ((Set.ext_iff.mp whole z).mp hz)
  have outside {z : U} (hz : z ∈ S) := P.away_from_pins (x := z)
    (hl.trans (ranks hz).1) (by have := (ranks hz).2; omega)
  have hL {z : U} : z ∈ L ↔ z ∈ P.interval l t := Set.mem_toFinset
  have hR {z : U} : z ∈ R ↔ z ∈ P.interval u r := Set.mem_toFinset
  have rank := P.rank_getVert tbound.le
  have apart {z b : U} (hz : z ∈ L) (hb : b ∈ R) :
      (P.rank z).val + 1 < (P.rank b).val := by
    have lz := (P.mem_interval.mp (hL.mp hz)).2
    have rb := (P.mem_interval.mp (hR.mp hb)).1
    omega
  have left (z) (hz : z ∈ L) (b) (hb : b ∉ L) (hne : b ≠ v) (adj : T.Adj z b) :
      T.dist x b < T.dist x z := by
    obtain ⟨pos, rfl, rfl⟩ := (P.interval_exit (hL.mp hz) (mt hL.mpr hb) adj).resolve_right
      (fun h => hne h.2.2)
    rw [Spine.dist_start tree p path (i := l.val-1) (by omega),
      Spine.dist_start tree p path (i := l.val) (by omega)]
    omega
  have right (z) (hz : z ∈ R) (b) (hb : b ∉ R) (hne : b ≠ v) (adj : T.Adj z b) :
      T.dist y b < T.dist y z := by
    obtain ⟨last, rfl, rfl⟩ := (P.interval_exit (hR.mp hz) (mt hR.mpr hb) adj).resolve_left
      (fun h => hne (h.2.2.trans (congrArg p.getVert (by omega))))
    rw [Spine.dist_end tree p path, Spine.dist_end tree p path]
    omega
  obtain ⟨f,early,ft,image,cap⟩ := placeTube tree L R A B v x y w
    (Finset.disjoint_left.mpr fun _ ha hb => (Nat.not_lt_of_ge (Nat.le_succ _)) (apart ha hb))
    (fun h => (P.mem_interval.mp (hL.mp h)).2.ne rank)
    (fun h => by have m := (P.mem_interval.mp (hR.mp h)).1; dsimp [v] at m; omega)
    (fun z hz b hb e => (apart hz hb).ne
      (P.cross e (show P.rank z < P.rank b from by have := apart hz hb; omega)).1)
    left right (P.singleton_degree tbound.le (by rwa [← hu]))
    (by change A.card = (P.interval l t).toFinset.card
        rw [←Set.ncard_eq_toFinset_card', P.card_interval hlt]; omega)
    (by change B.card = (P.interval u r).toFinset.card
        rw [←Set.ncard_eq_toFinset_card', P.card_interval hur]; omega)
    sep clA clB low attach
  refine ⟨S, f, v, early, image, mem_insert_self .., ft, ?_, fun _ h => outside h, cap⟩
  rw [whole]
  exact (P.interval_tree tree (show l.val < r.val by omega) (by omega)).connected.preconnected

end JMCoverEnd

namespace JMCoverEnd
open SimpleGraph Finset Erdos743.CoverEndSourcePrep
open scoped Classical

/-- Place the two colour runs on the induced spine, and join the resulting
patch to the original pins for a single ambient completion. -/
theorem artificialAmbient {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
    {T : SimpleGraph U} {G H : SimpleGraph V} {W X : Finset V} {d q : ℕ}
    (host : EndHost G H W X d q) {C D P : Finset U} {f : U → V}
    (used : D ⊆ C) (fixed : EndPartial T G D f) (pinX : ∀ a ∈ D, f a ∈ X)
    (piece : (T.induce (P : Set U)).IsTree) {u v : (P : Set U)} (p : (T.induce (P : Set U)).Walk u v)
    (path : p.IsPath) (pair : pieceConnectors T (C : Set U) P = {u,v})
    (dense : 99*Fintype.card (P : Set U) ≤ 100*(p.length+1))
    (large : 80000*W.card ≤ Fintype.card (P : Set U))
    (A B : Finset V) (split : A ∪ B = W) (sep : Disjoint A B)
    (clA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) (clB : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (w : V) (hw : w ∈ W) (low : ∀ z ∈ W.erase w, w < z) (iso : ∀ z ∈ W, ¬ H.Adj w z) :
    ∃ (S : Finset U) (g : U → V), EndCoverage T G (D ∪ S) g W X (fun a => if a = w then 2 else 1) 0 ∧
      (∀ a ∈ D, g a = f a) ∧ (T.induce (S : Set U)).Preconnected := by
  classical
  let A' := A.erase w
  let B' := B.erase w
  have cover : A' ∪ B' = W.erase w := by rw [←split]; ext z; simp [A', B']; tauto
  have disj : Disjoint A' B' := sep.mono (erase_subset ..) (erase_subset ..)
  have count := card_union_of_disjoint disj
  rw [cover] at count
  obtain ⟨S₀,e₀,t,early,image,ht,et,conn,away,cap⟩ := seedTube piece p path dense A' B' w
    (by have := card_erase_add_one hw; omega) disj
    (fun x hx y hy => clA x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    (fun x hx y hy => clB x (mem_of_mem_erase hx) y (mem_of_mem_erase hy))
    (fun z hz => low z (cover ▸ hz)) (fun z hz =>
      (host.complete w z (mem_erase.mp (cover ▸ hz)).1.symm).resolve_right (iso z (mem_of_mem_erase (cover ▸ hz))))
  rw [cover, insert_erase hw] at image
  let sub : (P : Set U) ↪ U := Function.Embedding.subtype _
  let S := S₀.map sub
  let i := equivMap sub S₀
  let F : S ↪ V := i.symm.toEmbedding.trans
    ⟨fun a => e₀ a.val, fun a b eq => Subtype.ext (early.inj a.property b.property eq)⟩
  have eq (a : S₀) : F (i a) = e₀ a.val := by simp [F]
  have range : Set.range F = (W : Set V) := by
    rw [← image, coe_image]
    ext z
    exact ⟨fun ⟨a,h⟩ => ⟨i.symm a,(i.symm a).property,by simpa only [i.apply_symm_apply, h] using (eq (i.symm a)).symm⟩,
      fun ⟨a,ha,h⟩ => ⟨i ⟨a,ha⟩,(eq ⟨a,ha⟩).trans h⟩⟩
  have inW (a : S) : F a ∈ W := show F a ∈ (W : Set V) from range ▸ Set.mem_range_self a
  let E : ((T.induce (P : Set U)).induce (S₀ : Set (P : Set U))) ≃g (T.induce (S : Set U)) :=
    ⟨i, by intro a b; rfl⟩
  have map : (T.induce (S : Set U)).map F ≤ G := by
    rintro _ _ ⟨_,a,b,h,rfl,rfl⟩
    obtain ⟨a,rfl⟩ := i.surjective a
    obtain ⟨b,rfl⟩ := i.surjective b
    rw [eq,eq]
    exact early.adj a.property b.property h
  have marked (a : (P : Set U)) (ha : a.val ∈ markedBoundary T (C : Set U) (P : Set U)) : a = u ∨ a = v := by
    have h := (mem_pieceConnectors T (C : Set U) P a).mpr ha
    rwa [pair, mem_insert, mem_singleton] at h
  have clear (a : S₀) : a.val.val ∉ markedBoundary T (C : Set U) (P : Set U) :=
    fun h => (marked a h).elim (away a a.property).1 (away a a.property).2.1
  have closed (a : S₀) {y : U} (h : T.Adj a.val.val y) : y ∈ P :=
    adj_mem_of_nonconnector T a.val.property (clear a) h
  have sepWX : Disjoint W X := disjoint_left.mpr fun a ha hx => (host.later a ha a hx).false
  obtain ⟨g,joined,keep,new⟩ := fixed.append F map (by
    intro a hd
    obtain ⟨a,rfl⟩ := i.surjective a
    exact (clear a (mark_mem_boundary T _ _ a.val.property (used hd))).elim)
    (fun a y hy he => disjoint_left.mp sepWX (he ▸ inW a) (pinX y (mem_sdiff.mp hy).1)) (by
    intro a ha y hy adj
    obtain ⟨b,he⟩ := i.surjective (⟨a,(mem_sdiff.mp ha).1⟩ : S)
    have e : b.val.val = a := congrArg Subtype.val he
    rw [← e] at adj
    have yp := closed b adj
    have h := marked ⟨y,yp⟩ (mark_mem_boundary T _ _ yp (used (mem_sdiff.mp hy).1))
    exact h.elim (fun eu => (away b b.property).2.2.1 (eu ▸ adj.symm))
      (fun ev => (away b b.property).2.2.2 (ev ▸ adj.symm)))
  refine ⟨S,g,⟨joined,?_,?_,?_⟩,keep,E.preconnected_iff.mp conn⟩
  · intro z hz
    exact (mem_union.mp hz).elim (fun h => Or.inr (keep z h ▸ pinX z h))
      (fun h => Or.inl ((new ⟨z,h⟩).symm ▸ inW ⟨z,h⟩))
  · rw [filter_eq_empty_iff.mpr ?_,card_empty]
    intro w hw hn
    obtain ⟨a,ha⟩ := show w ∈ Set.range F from range.symm ▸ hw
    exact hn ⟨a.val,mem_union_right _ a.property,(new a).trans ha⟩
  · intro j save z hz hw
    have hs := (mem_union.mp hz).resolve_left (fun h => disjoint_left.mp sepWX hw (keep z h ▸ pinX z h))
    obtain ⟨a,e⟩ := i.surjective (⟨z,hs⟩ : S)
    have value : a.val.val = z := congrArg Subtype.val e
    subst z
    have saved (b : (P : Set U)) (hb : b ∈ S₀) : j b.val = e₀ b :=
      (save _ (mem_union_right _ (i ⟨b,hb⟩).property)).trans ((new (i ⟨b,hb⟩)).trans (eq ⟨b,hb⟩))
    have isTurn : j a.val.val = w ↔ a.val = t := by
      rw [saved a a.property]
      exact ⟨fun h => early.inj a.property ht (h.trans et.symm), fun h => h ▸ et⟩
    exact (rightSet_le_of_closed (fun b : (P : Set U) => j b.val) (fun _ => rfl) a.val (fun _ => closed a)).trans
      (by simpa only [isTurn] using cap (fun b : (P : Set U) => j b.val) saved a.val a.property)

end JMCoverEnd

/- Local JM Lemma 6.3. The two source subends are constructed by the
marked decomposition; every deficit is charged to an actual leaf, and the
final greedy step uses only later host vertices. -/
namespace JMCoverEnd

open SimpleGraph Finset
open Erdos743.CoverEndSourcePrep
open scoped Classical
/-- Place the common core once, then fill the two disjoint pendant regions in their respective cliques. -/
theorem fillWings {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
    {T : SimpleGraph U} {G H : SimpleGraph V} {C D : Finset U} {f : U → V} {X : Finset V}
    {P : Fin 2 → Finset U} {W : Fin 2 → Finset V} {δ : Fin 2 → ℕ} {d q : ℕ}
    (wing : ∀ i, ProperWing T G (C : Set U) (P i) (W i) X q (δ i))
    (overlap : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∈ P j → x ∈ markedBoundary T (C : Set U) (P i : Set U))
    (colors : Pairwise fun i j => Disjoint (W i) (W j)) (late : ∀ i, Disjoint (W i) X)
    (ht : T.IsTree) (complete : ∀ x y, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (degree : ∀ x, (univ.filter (H.Adj x)).card ≤ d) (room : Fintype.card U + 2*d + 202*q ≤ X.card)
    (hD : D.card ≤ 2) (dc : D ⊆ C) (fixed : EndPartial T G D f) (pin : ∀ x ∈ D, f x ∈ X) :
    ∃ F : U ↪ V, (∀ x ∈ D, F x = f x) ∧ T.map F ≤ G ∧
      Set.range F ⊆ (↑(W 0 ∪ W 1 : Finset V) : Set V) ∪ ↑X ∧
      ((W 0 ∪ W 1).filter (· ∉ Set.range F)).card ≤ δ 0 + δ 1 ∧
      ∀ x, F x ∈ W 0 ∪ W 1 → (rightSet T F x).ncard ≤ 1 := by
  classical
  let O := fun i => (wing i).cut
  let K := univ.filter fun x => ∀ i, x ∉ O i
  have core {x} : x ∈ K ↔ ∀ i, x ∉ O i := by simp [K]
  have outside {i x} (hx : x ∈ O i) : x ∉ C := fun hc => (wing i).unmarked x hx
    (mark_mem_boundary T _ _ ((wing i).inside hx) hc)
  have side {i x} (hp : x ∈ P i) (ho : x ∉ O i) : x ∈ K := by
    apply core.mpr; intro j hj
    by_cases same : j = i
    · exact ho (same ▸ hj)
    · exact (wing j).unmarked x hj (overlap j i same x ((wing j).inside hj) hp)
  let bad := univ.biUnion fun i => X \ (wing i).good
  have cb : bad.card ≤ 202*q := calc
    _ ≤ ∑ i, (X \ (wing i).good).card := card_biUnion_le
    _ ≤ ∑ _i : Fin 2, 101*q := sum_le_sum fun i _ => (wing i).bad
    _ = 202*q := by simp; omega
  have dk : D ⊆ K := fun _ hx => core.mpr fun _ ho => outside ho (dc hx)
  obtain ⟨g, valid, save, new⟩ := fixed.extend ht complete degree dk (by decide : 1 ≤ 2)
    ((end_component_le_card T D).trans hD) (X \ bad)
    (by have := card_le_univ K; have := le_card_sdiff bad X; omega)
  have pool (x) (hx : x ∈ K) : g x ∈ X := by
    by_cases h : x ∈ D
    · exact save x h ▸ pin x h
    · exact (mem_sdiff.mp (new x (mem_sdiff.mpr ⟨hx,h⟩))).1
  have extend (i) := (wing i).fill g
    (by
      have sub : P i \ O i ⊆ K := fun _ h => side (mem_sdiff.mp h).1 (mem_sdiff.mp h).2
      exact ⟨valid.inj.mono sub,fun {_ _} hx hy => valid.adj (sub hx) (sub hy)⟩)
    (fun x hx => pool x (side (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)) (by
      intro x hx hc; obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
      have hg := mem_sdiff.mp (new x (mem_sdiff.mpr ⟨side hx' hn,fun hd => hc (dc hd)⟩))
      by_contra no; exact hg.2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨hg.1,no⟩⟩))
  choose e agree image edge cap using extend
  have outside_owner {x i j} (hi : x ∈ O i) (hj : x ∈ O j) : i = j := by
    by_contra ne
    exact (wing i).unmarked x hi (overlap i j ne x ((wing i).inside hi) ((wing j).inside hj))
  let inc (i) : O i ↪ (P i : Set U) := ⟨fun x => ⟨x,(wing i).inside x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun z : (P i : Set U) => z.val) h)⟩
  obtain ⟨F,old,fill,range,color⟩ := assembleBlocks O W (fun _ => core) outside_owner colors late
    ⟨fun x : K => g x,fun x y h => Subtype.ext (valid.inj x.property y.property h)⟩
    (fun x => pool x x.property) (fun i => (inc i).trans (e i)) (fun i x => image i (inc i x) x.property)
  have loc (i) (x : (P i : Set U)) : F x.val = e i x := by
    by_cases h : x.val ∈ O i
    · exact fill i ⟨x.val,h⟩
    · exact (old ⟨x.val,side x.property h⟩).trans (agree i x h).symm
  have closed {i x} (hx : x ∈ O i) {y} (adj : T.Adj x y) : y ∈ P i :=
    adj_mem_of_nonconnector T ((wing i).inside hx) ((wing i).unmarked _ hx) adj
  have onSide {i x y} (hx : x ∈ O i) (adj : T.Adj x y) : G.Adj (F x) (F y) := by
    rw [loc i ⟨x,(wing i).inside hx⟩, loc i ⟨y,closed hx adj⟩]
    exact edge i (map_adj_apply.mpr adj)
  have miss (i) : ((W i).filter (· ∉ Set.range F)).card ≤ δ i := by
    have sub : (O i).map F ⊆ (W i).filter (· ∈ Set.range F) := by
      rintro _ hz; obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨(color i x).mpr hx,Set.mem_range_self x⟩
    have cnt := card_le_card sub; rw [card_map] at cnt
    have := card_filter_add_card_filter_not (s := W i) (· ∈ Set.range F)
    have : (W i).card ≤ (O i).card + δ i := (wing i).mass
    omega
  refine ⟨F,fun x hx => (old ⟨x,dk hx⟩).trans (save x hx),(map_le_iff_le_comap ..).mpr ?_,?_,?_,?_⟩
  · intro x y adj
    by_cases hx : ∃ i, x ∈ O i
    · obtain ⟨i,h⟩ := hx; exact onSide h adj
    by_cases hy : ∃ i, y ∈ O i
    · obtain ⟨i,h⟩ := hy; exact (onSide h adj.symm).symm
    have kx := (core (x := x)).mpr fun i h => hx ⟨i,h⟩
    have ky := (core (x := y)).mpr fun i h => hy ⟨i,h⟩
    change G.Adj (F x) (F y)
    rw [old ⟨x,kx⟩,old ⟨y,ky⟩]; exact valid.adj kx ky adj
  · rintro _ ⟨x,rfl⟩
    obtain hx | ⟨i,hi⟩ := range x
    · exact Or.inr hx
    refine Or.inl (mem_union.mpr ?_)
    simpa only [Fin.exists_fin_two] using (show ∃ i, F x ∈ W i from ⟨i,hi⟩)
  · rw [filter_union]; exact (card_union_le _ _).trans (Nat.add_le_add (miss 0) (miss 1))
  · intro x hx
    have hcap (i) (hc : x ∈ O i) := (rightSet_le_of_closed (e i) (loc i)
      ⟨x,(wing i).inside hc⟩ (fun _ => closed hc)).trans (cap i _ hc)
    exact (mem_union.mp hx).elim (fun h => hcap 0 ((color 0 x).mp h)) (fun h => hcap 1 ((color 1 x).mp h))

/-- Fill both proper ends from one common core, or use a single dense spine. -/
theorem coverEnd {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [LinearOrder V]
    (T : SimpleGraph U) (ht : T.IsTree) (C : Finset U) (hC : C.card ≤ 2)
    (ℓ : ℕ) (hℓ : Nat.card {u : U // u ∉ C ∧ ∃! v, T.Adj u v} ≤ ℓ)
    (G H : SimpleGraph V) (W X : Finset V) (w : V) (d q : ℕ)
    (host : EndHost G H W X d q)
    (c : (H.induce (W : Set V)).Coloring (Fin 2))
    (hw : W.Nonempty → w ∈ W) (hmin : ∀ a ∈ W.erase w, w < a)
    (hi : ∀ a ∈ W, ¬ H.Adj w a)
    (hsize : 720000 * W.card ≤ Fintype.card U)
    (hbudget : Fintype.card U + 3 * d + 202 * q ≤ X.card)
    (used : Finset U) (hUsed : used ⊆ C) (f : U → V)
    (hf : EndPartial T G used f) (hfX : ∀ a ∈ used, f a ∈ X) :
    ∃ F : U ↪ V, (∀ a ∈ used, F a = f a) ∧ T.map F ≤ G ∧
      Set.range F ⊆ (↑W : Set V) ∪ ↑X ∧
      (W.filter fun z => z ∉ Set.range F).card ≤ ℓ / 100 ∧
      ∀ a, F a ∈ W → (rightSet T F a).ncard ≤ if F a = w then 2 else 1 := by
  classical
  let r (z : V) := if z = w then 2 else 1
  have hused := (card_le_card hUsed).trans hC
  by_cases empty : W = ∅
  · subst W
    obtain ⟨F,keep,mapped,range,miss,cap⟩ := (EndCoverage.initial hf X r hfX).finish ht host.complete host.degree
      host.later (by decide : 1 ≤ 2) ((end_component_le_card T used).trans hused) (by omega)
    exact ⟨F,keep,mapped,range,miss.trans (Nat.zero_le _),cap⟩
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
  let m := 80000 * W.card
  have marked : markedBoundary T (C : Set U) Set.univ = C := by simp [markedBoundary,Erdos743.TreePrescribedPieces.boundary]
  obtain ⟨Q,pieces,mass⟩ := Erdos743.TreePrescribedPieces.prescribed_pieces T ht (C : Set U)
    (fun _ : Fin 2 => m) (fun _ => by dsimp [m]; omega) (S := Set.univ)
    ((induceUnivIso T).connected_iff.mpr ht.connected) (by rwa [marked,Set.ncard_coe_finset])
    (by rw [Fin.sum_univ_two,Set.ncard_univ,Nat.card_eq_fintype_card]; dsimp [m]; omega)
  let P (i : Fin 2) := (Q i).toFinset
  have size (i) : m ≤ (P i).card := by simpa only [P,←Set.ncard_eq_toFinset_card'] using (mass i).1
  have pt (i) : (T.induce (P i : Set U)).IsTree := ⟨by rw [show (↑(P i) : Set U) = Q i from Set.coe_toFinset _]; exact pieces.connected _, ht.isAcyclic.induce _⟩
  have overlap (i j : Fin 2) (ne : i ≠ j) (x : U) (hi : x ∈ P i) (hj : x ∈ P j) :
      x ∈ markedBoundary T (C : Set U) (P i : Set U) := by
    simpa only [P,Set.coe_toFinset] using overlap_mem_markedBoundary T (C : Set U) pieces
      ne
      (Set.mem_toFinset.mp hi) (Set.mem_toFinset.mp hj)
  obtain ⟨A,B,union,apart,clA,clB⟩ := partition_cover_cliques G H W c host.complete
  let group : Fin 2 → Finset V := ![A,B]
  have sub (i) : group i ⊆ W := by rw [←union]; fin_cases i
                                   · exact subset_union_left
                                   · exact subset_union_right
  have clique (i) : ∀ a ∈ group i, ∀ b ∈ group i, a ≠ b → G.Adj a b := by fin_cases i <;> assumption
  let δ (i : Fin 2) := (leafCount T (C : Set U) (P i : Set U)-1)/100
  by_contra noEmbedding
  have recipes (i : Fin 2) : Nonempty (ProperWing T G (C : Set U) (P i) (group i) X q (δ i)) := by
    have cnt : (pieceConnectors T (C : Set U) (P i)).card ≤ 2 := by
      rw [pieceConnectors_card]; simpa only [P,Set.coe_toFinset] using pieces.marked i
    have sz : m ≤ Fintype.card (P i : Set U) := (size i).trans_eq (Fintype.card_coe _).symm
    cases endKind_of_small_connectors _ (pt i) _ cnt ((show 8 ≤ m by dsimp [m]; omega).trans sz) with
    | proper K incl conn short =>
      have largeWing : 20000*(group i).card ≤ (P i).card := (Nat.mul_le_mul_left 20000 (card_le_card (sub i))).trans
        ((Nat.mul_le_mul_right W.card (by decide : 20000 ≤ 80000)).trans (size i))
      exact properWing T G (C : Set U) (P i) (group i) X q (pt i) K incl conn
        (short.trans_eq (congrArg (99 * ·) (Fintype.card_coe (P i)))) largeWing (clique i)
        (fun z hz => host.missing z (sub i hz)) (fun z hz => host.later z (sub i hz))
    | artificial u v p path pair _ dense =>
      obtain ⟨S,g,cover,agree,conn⟩ := artificialAmbient host hUsed hf hfX (pt i) p path pair dense
        sz A B union apart clA clB w (hw (nonempty_iff_ne_empty.mpr empty)) hmin hi
      have cut := component_attach T (used : Set U) (S : Set U) conn
      have comp : Nat.card (T.induce ((used ∪ S : Finset U) : Set U)).ConnectedComponent ≤ 3 := by
        rw [Finset.coe_union]; have := end_component_le_card T used; omega
      obtain ⟨F,keep,mapped,range,miss,cap⟩ := cover.finish ht host.complete host.degree host.later (by decide : 1 ≤ 3) comp (by omega)
      exact (noEmbedding ⟨F,fun x hx => (keep x (mem_union_left _ hx)).trans (agree x hx),mapped,range,miss.trans (Nat.zero_le _),cap⟩).elim
  have sep : Pairwise fun i j => Disjoint (group i) (group j) := by
    intro i j ne; fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | exact apart | exact apart.symm
  have late (i) : Disjoint (group i) X := disjoint_left.mpr fun z hz hx => (host.later z (sub i hz) z hx).false
  obtain ⟨F,keep,mapped,range,miss,cap⟩ := fillWings (fun i => (recipes i).some) overlap sep late ht host.complete
    host.degree (by omega) hused hUsed hf hfX
  change Set.range F ⊆ (↑(A ∪ B : Finset V) : Set V) ∪ ↑X at range
  change ((A ∪ B).filter (· ∉ Set.range F)).card ≤ _ at miss
  change ∀ x, F x ∈ A ∪ B → _ at cap
  rw [union] at range miss cap
  have total := sum_leafCount_le T (U := (C : Set U)) pieces
  rw [Fin.sum_univ_two] at total
  have leaf : leafCount T (C : Set U) Set.univ = Nat.card {u : U // u ∉ C ∧ ∃! v, T.Adj u v} := by
    have eq : nonconnectorLeaves T (C : Set U) Set.univ = {x | x ∉ C ∧ ∃! v, T.Adj x v} := by
      ext x; simp [nonconnectorLeaves,marked]
    rw [leafCount,eq,←Nat.card_coe_set_eq]
    rfl
  rw [leaf] at total
  apply noEmbedding
  refine ⟨F,keep,mapped,range,miss.trans ?_,fun x h => (cap x h).trans (by split <;> decide)⟩
  dsimp [δ,P]; simp only [Set.coe_toFinset]; omega

end JMCoverEnd

/- # Assigning a leaf quota inside the still vacant positions -/

namespace Erdos743.AdaptiveGap

open Finset SimpleGraph

variable {V : Type*}

theorem pick (G : SimpleGraph V) [DecidableRel G.Adj] (C R : Finset V) (m : ℕ)
    (nonempty : C.Nonempty) (room : 2*m ≤ R.card)
    (hit : ∀ w ∈ R, C.card ≤ 2*(C.filter (G.Adj w)).card) :
    ∃ v ∈ C, ∃ Z ⊆ R, Z.card = m ∧ ∀ w ∈ Z, G.Adj v w := by
  obtain ⟨v, hv, enough⟩ : ∃ v ∈ C, m ≤ (R.filter (G.Adj v)).card := by
    by_contra! short
    let h := (C.card+1)/2
    have lo (w) (hw : w ∈ R) : h ≤ (C.bipartiteAbove G.Adj w).card := by
      have := hit w hw
      change h ≤ (C.filter (G.Adj w)).card
      dsimp [h]; omega
    have hi (v) (hv : v ∈ C) : (R.bipartiteBelow G.Adj v).card < m := by
      simpa only [bipartiteBelow, G.adj_comm _ v] using short v hv
    have strict := card_nsmul_lt_card_nsmul_of_le_of_lt G.Adj nonempty lo hi
    have half : C.card ≤ 2*h := by dsimp [h]; omega
    simp only [nsmul_eq_mul] at strict
    nlinarith [Nat.mul_le_mul room half]
  obtain ⟨Z, sub, size⟩ := exists_subset_card_eq enough
  exact ⟨v, hv, Z, sub.trans (filter_subset ..), size, fun _ hw => (mem_filter.mp (sub hw)).2⟩

end Erdos743.AdaptiveGap

/- Place a greedy core together with disjoint private sets of attachments. -/
namespace Erdos743.Attachment

open Finset SimpleGraph SmallEnd
open scoped Classical

private def Match {L V : Type*} (P : L → V → Prop) (s : Finset L) (R : Finset V) : Prop :=
  ∃ g : s ↪ V, (∀ l, g l ∈ R) ∧ ∀ l, P l.val (g l)

private theorem Match.of_card {L V : Type*} {P : L → V → Prop} {s : Finset L} {R : Finset V}
    (h : s.card = R.card) (all : ∀ l ∈ s, ∀ v ∈ R, P l v) : Match P s R := by
  let e : s ≃ R := Finset.equivOfCardEq h
  exact ⟨⟨fun l => (e l).val, fun _ _ h => e.injective (Subtype.ext h)⟩,
    fun l => (e l).property, fun l => all l.val l.property (e l).val (e l).property⟩

private theorem Match.union {L V : Type*} [DecidableEq L] [DecidableEq V]
    {P : L → V → Prop} {s t : Finset L} {Z R : Finset V} (dst : Disjoint s t) (hZ : Z ⊆ R)
    (left : Match P s Z) (right : Match P t (R \ Z)) : Match P (s ∪ t) R := by
  obtain ⟨a, ha, hpa⟩ := left
  obtain ⟨b, hb, hpb⟩ := right
  obtain ⟨f, fa, fb⟩ := Largest743.OrderedStage.patchUnion a b (fun x y =>
    iff_of_false (fun h => (mem_sdiff.mp (hb y)).2 (h ▸ ha x))
      (fun h => disjoint_left.mp dst (h ▸ x.property) y.property))
  let i : (s ∪ t : Finset L) ↪ (↑s ∪ ↑t : Set L) :=
    ⟨fun x => ⟨x.val, mem_union.mp x.property⟩, fun _ _ h =>
      Subtype.ext (congrArg (fun z : (↑s ∪ ↑t : Set L) => z.val) h)⟩
  refine ⟨i.trans f, ?_, ?_⟩
  · intro l
    rcases mem_union.mp l.property with hl | hl
    · exact (fa ⟨_,hl⟩).symm ▸ hZ (ha ⟨_,hl⟩)
    · exact (fb ⟨_,hl⟩).symm ▸ (mem_sdiff.mp (hb ⟨_,hl⟩)).1
  · intro l
    rcases mem_union.mp l.property with hl | hl
    · exact (fa ⟨_,hl⟩).symm ▸ hpa ⟨_,hl⟩
    · exact (fb ⟨_,hl⟩).symm ▸ hpb ⟨_,hl⟩

variable {C L V : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq V]
variable (T : SimpleGraph C) (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A legal row for the next core vertex. Every reserved position sees at least half the row. -/
def Rows (κ : ℕ) (X W : Finset V) : Prop :=
  ∀ (used : Finset C) (f : C → V) (x : C), x ∉ used →
    (sourceNeighbors T x ∩ used).card ≤ κ →
    ∃ Q : Finset V, Q.Nonempty ∧
      (∀ v ∈ Q, v ∈ X ∧ v ∉ used.image f ∧ ∀ y ∈ sourceNeighbors T x ∩ used, G.Adj (f y) v) ∧
      ∀ w ∈ W, Q.card ≤ 2 * (Q.filter (G.Adj w)).card

noncomputable def fibre (p : L → C) (x : C) : Finset L := univ.filter fun l => p l = x

-- Fixed parents keep their fibres in reserve throughout the sweep.
private noncomputable def pending (p : L → C) (fixed used : Finset C) : Finset L :=
  univ.filter fun l => p l ∉ used ∨ p l ∈ fixed

private theorem sweep {κ : ℕ} {X W : Finset V} (row : Rows T G κ X W)
    (parent : L → C) (fixed : Finset C) (root : C) (rootFixed : root ∈ fixed)
    (maximal : ∀ x, (fibre parent x).card ≤ (fibre parent root).card)
    {target used : Finset C} (order : Sweep T κ target used) (full : target = univ)
    (f : C → V) (R : Finset V) (valid : JMCoverEnd.EndPartial T G used f)
    (inX : ∀ x ∈ used, f x ∈ X) (hf : fixed ⊆ used)
    (pins : ∀ x ∈ fixed, ∀ w ∈ W, G.Adj (f x) w)
    (sub : R ⊆ W) (size : R.card = (pending parent fixed used).card) :
    ∃ F : C ↪ V, (∀ x ∈ used, F x = f x) ∧ (∀ x, F x ∈ X) ∧
      (∀ ⦃x y⦄, T.Adj x y → G.Adj (F x) (F y)) ∧
      Match (fun l w => G.Adj (F (parent l)) w) (pending parent fixed used) R := by
  induction order generalizing f R with
  | done =>
    have hm (x : C) : x ∈ target := full ▸ mem_univ x
    let F : C ↪ V := ⟨f, fun a b h => valid.inj (hm a) (hm b) h⟩
    refine ⟨F, fun _ _ => rfl, fun x => inX x (hm x),
      fun {x y} h => valid.adj (hm x) (hm y) h, Match.of_card size.symm ?_⟩
    intro l hl v hv
    exact pins _ (by simpa [pending, full] using hl) v (sub hv)
  | @step used x hx hcount tail ih =>
      have hxf : x ∉ fixed := fun h => hx (hf h)
      obtain ⟨Q, qne, qspec, qhalf⟩ := row used f x hx hcount
      let next := pending parent fixed (insert x used)
      have split : pending parent fixed used = fibre parent x ∪ next := by
        ext l
        by_cases hl : parent l = x <;> simp [pending, fibre, next, hl, hx, hxf]
      have disj : Disjoint (fibre parent x) next := by
        apply Finset.disjoint_left.mpr
        intro l hl hp
        have hlx : parent l = x := (mem_filter.mp hl).2
        simp [next, pending, hlx, hxf] at hp
      rw [split, card_union_of_disjoint disj] at size
      have reserve : (fibre parent root).card ≤ next.card := by
        apply card_le_card
        intro l hl
        exact mem_filter.mpr ⟨mem_univ _, Or.inr ((mem_filter.mp hl).2 ▸ rootFixed)⟩
      obtain ⟨v, hv, Z, hZR, hZ, hZv⟩ := AdaptiveGap.pick G Q R (fibre parent x).card qne
        (by have := maximal x; omega) (fun w hw => qhalf w (sub hw))
      obtain ⟨hvX, fresh, edge⟩ := qspec v hv
      have stay (y) (hy : y ∈ used) : Function.update f x v y = f y :=
        Function.update_of_ne (ne_of_mem_of_not_mem hy hx) _ _
      have step : JMCoverEnd.EndPartial T G (insert x used) (Function.update f x v) :=
        valid.push hx fresh (fun y hy e => edge y (mem_inter.mpr ⟨mem_sourceNeighbors.mpr e,hy⟩))
      have inX' (y) (hy : y ∈ insert x used) : Function.update f x v y ∈ X := by
        rcases mem_insert.mp hy with rfl | hy
        · simpa using hvX
        · exact (stay y hy).symm ▸ inX y hy
      have pins' (y) (hy : y ∈ fixed) (w) (hw : w ∈ W) :
          G.Adj (Function.update f x v y) w := by rw [stay y (hf hy)]; exact pins y hy w hw
      have size' : (R \ Z).card = next.card := by have := card_sdiff_add_card_eq_card hZR; omega
      obtain ⟨F, eq, mem, adj, rest⟩ := ih (Function.update f x v) (R \ Z) step inX'
        (hf.trans (subset_insert _ _)) pins' (sdiff_subset.trans sub) size'
      have hxv : F x = v := by simpa only [Function.update_self] using eq x (mem_insert_self _ _)
      have now : Match (fun l w => G.Adj (F (parent l)) w) (fibre parent x) Z := by
        refine Match.of_card hZ.symm fun l hl w hw => ?_
        rw [show parent l = x from (mem_filter.mp hl).2, hxv]
        exact hZv w hw
      refine ⟨F, fun y hy => (eq y (mem_insert_of_mem hy)).trans (stay y hy), mem, adj, ?_⟩
      rw [split]
      exact Match.union disj hZR now rest

/-- Simultaneously place an ordered core and its attachments. No hypothesis concerns
which tree or host produced the legal rows. -/
theorem place {κ : ℕ} {X W : Finset V} (row : Rows T G κ X W)
    (parent : L → C) (fixed : Finset C) (root : C) (rootFixed : root ∈ fixed)
    (maximal : ∀ x, (fibre parent x).card ≤ (fibre parent root).card)
    (order : Sweep T κ univ fixed)
    (pin : C → V) (inj : Set.InjOn pin (fixed : Set C))
    (edge : ∀ ⦃x y⦄, x ∈ fixed → y ∈ fixed → T.Adj x y → G.Adj (pin x) (pin y))
    (mem : ∀ x ∈ fixed, pin x ∈ X) (pins : ∀ x ∈ fixed, ∀ w ∈ W, G.Adj (pin x) w)
    (size : W.card = Fintype.card L) :
    ∃ F : C ↪ V, (∀ x ∈ fixed, F x = pin x) ∧ (∀ x, F x ∈ X) ∧
      (∀ ⦃x y⦄, T.Adj x y → G.Adj (F x) (F y)) ∧
      ∃ g : L ↪ V, (∀ l, g l ∈ W) ∧ ∀ l, G.Adj (F (parent l)) (g l) := by
  have all (l : L) : l ∈ pending parent fixed fixed := by
    simp only [pending, mem_filter, mem_univ, true_and, em']
  have start : W.card = (pending parent fixed fixed).card := by
    rw [eq_univ_of_forall all, card_univ, size]
  obtain ⟨F, eq, fm, fa, g, gm, ga⟩ := sweep T G row parent fixed root rootFixed maximal
    order rfl pin W ⟨inj,edge⟩ mem Subset.rfl pins Subset.rfl start
  let i : L ↪ pending parent fixed fixed := ⟨fun l => ⟨l, all l⟩, fun _ _ h => congrArg Subtype.val h⟩
  exact ⟨F, eq, fm, fa, i.trans g, fun l => gm (i l), fun l => ga (i l)⟩

theorem anchored {C L V I : Type*} [Fintype C] [Fintype L] [Fintype V] [Fintype I]
    [DecidableEq C] [DecidableEq V] (T : SimpleGraph C) (tree : T.IsTree) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X W A : Finset V) (κ : ℕ) (rows : Rows T G κ X W) (parent : L → C) (mass : W.card = Fintype.card L)
    (j : I ↪ C) (a : I ↪ V) (prescribed : ∀ i, a i ∈ A) (pins : Fintype.card I + 1 ≤ κ) (room : κ ≤ A.card)
    (sub : A ⊆ X) (clique : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → G.Adj u v) (sees : ∀ u ∈ A, ∀ w ∈ W, G.Adj u w) :
    ∃ f : C ↪ V, (∀ i, f (j i) = a i) ∧ (∀ x, f x ∈ X) ∧ (∀ ⦃x y⦄, T.Adj x y → G.Adj (f x) (f y)) ∧
      ∃ b : L ↪ V, (∀ l, b l ∈ W) ∧ ∀ l, G.Adj (f (parent l)) (b l) := by
  classical
  let _ := tree.connected.nonempty
  obtain ⟨r,_,max⟩ := exists_max_image (univ : Finset C) (fun x => (fibre parent x).card) univ_nonempty
  let K := insert r (univ.map j)
  have size : K.card ≤ κ := (card_insert_le ..).trans (by simpa using pins)
  let toK := j.codRestrict (↑K : Set C) (fun i => mem_insert_of_mem (mem_map_of_mem j (mem_univ i)))
  let dest := a.codRestrict (↑A : Set V) prescribed
  obtain ⟨e⟩ : Nonempty (K ↪ A) := Function.Embedding.nonempty_of_card_le (by simpa using size.trans room)
  obtain ⟨σ,keep⟩ := Equiv.Perm.exists_extending_pair (toK.trans e) dest (toK.trans e).injective dest.injective
  let f (x : C) := (σ (e (if hx : x ∈ K then ⟨x,hx⟩ else ⟨r,mem_insert_self ..⟩))).val
  have val (x : K) : f x.val = (σ (e x)).val := by simp only [f,dif_pos x.property]
  have inA (x : C) : f x ∈ A := Subtype.property _
  have inj : Set.InjOn f (K : Set C) := by
    intro x hx y hy eq
    rw [val ⟨x,hx⟩,val ⟨y,hy⟩] at eq
    exact congrArg Subtype.val (e.injective (σ.injective (Subtype.ext eq)))
  have order := SmallEnd.sweep_to tree (by omega : 1 ≤ κ) (subset_univ K) ((JMCoverEnd.end_component_le_card T K).trans size)
  obtain ⟨F,eq,mem,edge,leaves⟩ := place T G rows parent K r (mem_insert_self ..) (fun x => max x (mem_univ _))
    order f inj (fun {x y} hx hy adj => clique _ (inA _) _ (inA _) (fun h => adj.ne (inj hx hy h)))
    (fun x _ => sub (inA x)) (fun x _ => sees _ (inA x)) mass
  exact ⟨F,fun i => (eq _ (toK i).property).trans ((val (toK i)).trans (congrArg Subtype.val (keep i))),mem,edge,leaves⟩

end Erdos743.Attachment

/-!
Small-end tools for the Janzer--Montgomery embedding lemmas.
-/

namespace Erdos743.SmallEnd

open Finset SimpleGraph
open scoped Classical

theorem attachmentRows {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (T : SimpleGraph C) (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (X W : Finset V) (κ d : ℕ)
    (complete : ∀ u v, u ≠ v → G.Adj u v ∨ H.Adj u v)
    (deg : ∀ v, H.degree v ≤ d) (sep : Disjoint X W)
    (base : Fintype.card C + κ*d ≤ X.card)
    (extra : W.Nonempty → Fintype.card C + κ*d + 2*d ≤ X.card) : Attachment.Rows T G κ X W := by
  classical
  have hdeg (v : V) : (forbiddenNeighbors H v).card ≤ d := (card_forbiddenNeighbors H v).le.trans (deg v)
  intro used f x hx count
  obtain ⟨Q,room,spec⟩ := JMCoverEnd.legalPool G H d κ complete hdeg used _ f inter_subset_right X count
  have u := card_lt_univ_of_notMem hx
  refine ⟨Q,card_pos.mp (by omega),spec,fun w hw => ?_⟩
  have missing : (Q.filter fun v => ¬G.Adj w v).card ≤ d := (card_le_card (t := forbiddenNeighbors H w) (by
    intro v hv; obtain ⟨hvQ,miss⟩ := mem_filter.mp hv
    exact mem_forbiddenNeighbors.mpr ((complete w v (fun eq => disjoint_left.mp sep (spec v hvQ).1 (eq ▸ hw))).resolve_left miss))).trans (hdeg w)
  have := extra ⟨w,hw⟩
  have := card_filter_add_card_filter_not (s := Q) (G.Adj w)
  omega

end Erdos743.SmallEnd

/- Join a core and an independent set after assigning their disjoint host labels. -/
namespace Erdos743.IndependentFill

open Finset SimpleGraph

abbrev Core {U : Type*} (L : Finset U) := {x : U // x ∉ L}

theorem join {U V : Type*} (T : SimpleGraph U) (G : SimpleGraph V) (L : Finset U)
    (f : Core L ↪ V) (g : L ↪ V)
    (free : ∀ l, g l ∉ Set.range f)
    (core : ∀ ⦃a b : Core L⦄, T.Adj a.val b.val → G.Adj (f a) (f b))
    (cross : ∀ (a : L) (b : Core L), T.Adj a.val b.val → G.Adj (g a) (f b))
    (indep : ∀ a b : L, ¬ T.Adj a.val b.val) :
    ∃ F : U ↪ V, (∀ a : Core L, F a.val = f a) ∧ (∀ a : L, F a.val = g a) ∧
      ∀ ⦃a b⦄, T.Adj a b → G.Adj (F a) (F b) := by
  classical
  let F (a : U) := if h : a ∈ L then g ⟨a,h⟩ else f ⟨a,h⟩
  have hF (a : Core L) : F a.val = f a := dif_neg a.property
  have hL (a : L) : F a.val = g a := dif_pos a.property
  refine ⟨⟨F, ?_⟩, hF, hL, ?_⟩
  · intro a b e
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · exact congrArg Subtype.val (g.injective ((hL ⟨a,ha⟩).symm.trans (e.trans (hL ⟨b,hb⟩))))
    · exact (free ⟨a,ha⟩ ⟨⟨b,hb⟩, (hF ⟨b,hb⟩).symm.trans (e.symm.trans (hL ⟨a,ha⟩))⟩).elim
    · exact (free ⟨b,hb⟩ ⟨⟨a,ha⟩, (hF ⟨a,ha⟩).symm.trans (e.trans (hL ⟨b,hb⟩))⟩).elim
    · exact congrArg Subtype.val (f.injective ((hF ⟨a,ha⟩).symm.trans (e.trans (hF ⟨b,hb⟩))))
  · intro a b e
    change G.Adj (F a) (F b)
    by_cases ha : a ∈ L <;> by_cases hb : b ∈ L
    · exact (indep ⟨a,ha⟩ ⟨b,hb⟩ e).elim
    · rw [hL ⟨a,ha⟩, hF ⟨b,hb⟩]
      exact cross _ _ e
    · rw [hF ⟨a,ha⟩, hL ⟨b,hb⟩]
      exact (cross _ _ e.symm).symm
    · rw [hF ⟨a,ha⟩, hF ⟨b,hb⟩]
      exact core e

theorem covers {A V : Type*} [Fintype A] (g : A ↪ V) (W : Finset V)
    (card : W.card = Fintype.card A) (mem : ∀ a, g a ∈ W) :
    ∀ w ∈ W, w ∈ Set.range g := by
  let h (a : A) : W := ⟨g a, mem a⟩
  have hc : Fintype.card A = Fintype.card W := by simpa using card.symm
  have hbij := (Fintype.bijective_iff_injective_and_card h).mpr
    ⟨fun a b e => g.injective (congrArg Subtype.val e), hc⟩
  intro w hw
  obtain ⟨a, ha⟩ := hbij.2 ⟨w, hw⟩
  exact ⟨a, congrArg Subtype.val ha⟩

end Erdos743.IndependentFill

/- Protected completion using the complement graph and the shared independent fill. -/
namespace Erdos743.ProtectedCompletion

open Finset SimpleGraph Erdos743.BarePaths Erdos743.SmallEnd
open scoped Classical

variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]

omit [Fintype V] in
private theorem match_of_miss_bounds {A : Type*} [Fintype A]
    (B : Finset V) (N : A → Finset V) (q d : ℕ)
    (hcard : Fintype.card A ≤ B.card) (hroom : q + d ≤ B.card)
    (hrow : ∀ a, B.card ≤ (N a).card + q)
    (hcol : ∀ b ∈ B, (univ.filter fun a => b ∉ N a).card ≤ d) :
    ∃ g : A ↪ V, ∀ a, g a ∈ N a := by
  classical
  obtain ⟨g, hg, hN⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp (by
    intro S
    obtain rfl | ⟨a, ha⟩ := S.eq_empty_or_nonempty
    · simp
    by_cases hs : S.card ≤ d
    · have le := card_le_card (subset_biUnion_of_mem N ha)
      have row := hrow a
      omega
    refine (card_le_univ S).trans (hcard.trans (card_le_card ?_))
    intro b hb
    by_contra miss
    have sub : S ⊆ univ.filter (fun a => b ∉ N a) := fun a ha =>
      mem_filter.mpr ⟨mem_univ _, fun e => miss (mem_biUnion.mpr ⟨a,ha,e⟩)⟩
    exact hs ((card_le_card sub).trans (hcol b hb)))
  exact ⟨⟨g,hg⟩,hN⟩

/-- Embed the core outside the marked labels, then match the separated centers. -/
private theorem complete_of_separated_filled (T : SimpleGraph C) [DecidableRel T.Adj] (hT : T.IsTree)
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hdeg : ∀ v, Gᶜ.degree v ≤ d)
    (Y D : Finset C) (X marked : Finset V)
    (hYdeg : ∀ y ∈ Y, T.degree y = 2)
    (hYdis : (Y : Set C).PairwiseDisjoint (closedN T))
    (hYD : ∀ y ∈ Y, Disjoint (closedN T y) D)
    (hDcomp : Nat.card (T.induce (D : Set C)).ConnectedComponent ≤ 4)
    (hX : X.card = Fintype.card C)
    (hbudget : Fintype.card C - Y.card + 4 * d ≤ (X \ marked).card)
    (hroom : 3 * d ≤ Y.card)
    (f : C → V) (hf : Set.InjOn f (D : Set C))
    (hfX : ∀ c ∈ D, f c ∈ X \ marked)
    (hfadj : ∀ ⦃a b⦄, a ∈ D → b ∈ D → T.Adj a b → G.Adj (f a) (f b)) :
    ∃ F : C ↪ V, (∀ c, F c ∈ X) ∧ (∀ c ∈ D, F c = f c) ∧
      (∀ ⦃a b⦄, T.Adj a b → G.Adj (F a) (F b)) ∧
      (∀ a, F a ∈ marked → T.degree a = 2 ∧ a ∉ D) ∧
      (∀ ⦃a b⦄, F a ∈ marked → F b ∈ marked → ¬ T.Adj a b) := by
  classical
  let K := univ \ Y
  have hK : K.card = Fintype.card C - Y.card := by
    rw [card_sdiff_of_subset (subset_univ Y), card_univ]
  have hyD (y : Y) : y.val ∉ D := fun h => (disjoint_left.mp (hYD y y.property)) (by simp) h
  have hDK : D ⊆ K := fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hy => hyD ⟨x, hy⟩ hx⟩
  have com (a b : V) (hne : a ≠ b) : G.Adj a b ∨ Gᶜ.Adj a b :=
    if h : G.Adj a b then Or.inl h else Or.inr ((compl_adj _ _ _).mpr ⟨hne, h⟩)
  obtain ⟨g, ⟨hg, hgadj⟩, hagree, hgnew⟩ :=
    (show JMCoverEnd.EndPartial T G D f from ⟨hf,hfadj⟩).extend hT com
      (fun a => (card_forbiddenNeighbors Gᶜ a).trans_le (hdeg a)) hDK
      (by decide : 1 ≤ 4) hDcomp (X \ marked) (by rwa [hK])
  have hgX (a : C) (ha : a ∈ K) : g a ∈ X \ marked := by
    by_cases hd : a ∈ D
    · exact hagree a hd ▸ hfX a hd
    · exact hgnew a (mem_sdiff.mpr ⟨ha, hd⟩)
  let B := X \ K.image g
  have hB : B.card = Y.card := by
    rw [card_sdiff_of_subset (image_subset_iff.mpr fun a ha => (mem_sdiff.mp (hgX a ha)).1),
      card_image_of_injOn hg, hX, hK]
    exact Nat.sub_sub_self (card_le_univ Y)
  have indep (a b : Y) (e : T.Adj a.val b.val) : False :=
    disjoint_left.mp (hYdis a.property b.property e.ne) (show b.val ∈ closedN T a by simp [e]) (by simp)
  have nk (y : Y) {x : C} (e : T.Adj y.val x) : x ∈ K :=
    mem_sdiff.mpr ⟨mem_univ _, fun h => indep y ⟨x, h⟩ e⟩
  let N (y : Y) := B \ (T.neighborFinset y).biUnion (fun x => Gᶜ.neighborFinset (g x))
  have row (y : Y) : B.card ≤ (N y).card + 2*d :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_biUnion_le.trans (calc
      _ ≤ ∑ _x ∈ T.neighborFinset y, d := sum_le_sum fun x _ => by simpa using hdeg (g x)
      _ = 2*d := by simp [hYdeg y y.property, Nat.mul_comm])) _)
  have col (b : V) (hb : b ∈ B) : (univ.filter fun y => b ∉ N y).card ≤ d := by
    let lost := K.filter fun x => Gᶜ.Adj (g x) b
    have cap : lost.card ≤ d := (card_le_card_of_injOn g
      (fun x hx => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hx).2.symm)
      (hg.mono (filter_subset _ _))).trans (by simpa using hdeg b)
    have eq (y : Y) : b ∈ N y ↔ Disjoint (T.neighborFinset y) lost := by
      simp only [N,mem_sdiff,hb,true_and,mem_biUnion,Finset.disjoint_left,lost,mem_filter,mem_neighborFinset]
      exact ⟨fun h x hx hl => h ⟨x,hx,hl.2⟩, fun h ⟨x,hx,hl⟩ => h hx ⟨nk y hx,hl⟩⟩
    have pack := card_filter_disjoint_add_ge (univ : Finset Y) lost (fun y => T.neighborFinset y)
      (fun a _ b _ ne => (hYdis a.property b.property (fun h => ne (Subtype.ext h))).mono
        (subset_insert _ _) (subset_insert _ _))
    simp_rw [← eq] at pack
    have split := card_filter_add_card_filter_not (s := (univ : Finset Y)) (fun y => b ∈ N y)
    omega
  obtain ⟨m, hm⟩ := match_of_miss_bounds B N (2*d) d (by simp [hB]) (by rw [hB]; omega) row col
  have kc (x : IndependentFill.Core Y) : x.val ∈ K := by simp [K, x.property]
  let gK : IndependentFill.Core Y ↪ V :=
    ⟨fun x => g x.val, fun x y e => Subtype.ext (hg (kc x) (kc y) e)⟩
  obtain ⟨F, hFK, hFY, edge⟩ := IndependentFill.join T G Y gK m
    (fun y ⟨x, he⟩ => (mem_sdiff.mp (mem_sdiff.mp (hm y)).1).2 (mem_image.mpr ⟨x, kc x, he⟩))
    (fun {x y} e => hgadj (kc x) (kc y) e) (fun y x e => by
      have hne : g x.val ≠ m y := fun h => (mem_sdiff.mp (mem_sdiff.mp (hm y)).1).2
        (mem_image.mpr ⟨_, kc x, h⟩)
      exact ((com _ _ hne).resolve_right fun bad => (mem_sdiff.mp (hm y)).2
        (mem_biUnion.mpr ⟨_, by simpa using e, by simpa using bad⟩)).symm) indep
  have hcore (a : C) (ha : a ∉ Y) : F a = g a := hFK ⟨a, ha⟩
  have mark (a : C) (ha : F a ∈ marked) : a ∈ Y := by
    by_contra h
    rw [hcore a h] at ha
    exact (mem_sdiff.mp (hgX a (kc ⟨a, h⟩))).2 ha
  refine ⟨F, ?_, fun a ha => (hcore a (mem_sdiff.mp (hDK ha)).2).trans (hagree a ha),
    edge, fun a h => ⟨hYdeg a (mark a h), hyD ⟨a, mark a h⟩⟩,
    fun {a b} ha hb => indep ⟨a, mark a ha⟩ ⟨b, mark b hb⟩⟩
  intro a
  by_cases h : a ∈ Y
  · rw [hFY ⟨a, h⟩]
    exact (mem_sdiff.mp (mem_sdiff.mp (hm ⟨a, h⟩)).1).1
  · rw [hcore a h]
    exact (mem_sdiff.mp (hgX a (kc ⟨a, h⟩))).1

/-- Complete a prescribed forest in the tree, placing marked labels only at
unprescribed, pairwise nonadjacent degree-two vertices. -/
theorem exists_completion_filled (T : SimpleGraph C) (hT : T.IsTree) (G : SimpleGraph V)
    [DecidableRel T.Adj] [DecidableRel G.Adj]
    (D : Finset C) (X marked : Finset V) (d : ℕ)
    (hn : 2000 ≤ Fintype.card V) (hTsize : 99 * Fintype.card V ≤ 100 * Fintype.card C)
    (hLeaves : 770 * (leafVertices T).card ≤ Fintype.card V)
    (hdn : 50 * d ≤ Fintype.card V) (hdeg : ∀ v, Gᶜ.degree v ≤ d)
    (hDcomp : Nat.card (T.induce (D : Set C)).ConnectedComponent ≤ 4)
    (hDsize : 20 * D.card ≤ Fintype.card V)
    (hX : X.card = Fintype.card C) (hprotected : marked ⊆ X)
    (hmarked : 100 * marked.card ≤ 2 * Fintype.card V)
    (f : C → V) (hf : Set.InjOn f (D : Set C))
    (hfX : ∀ c ∈ D, f c ∈ X \ marked)
    (hfadj : ∀ ⦃a b⦄, a ∈ D → b ∈ D → T.Adj a b → G.Adj (f a) (f b)) :
    ∃ F : C ↪ V, (∀ c, F c ∈ X) ∧ (∀ c ∈ D, F c = f c) ∧
      (∀ ⦃a b⦄, T.Adj a b → G.Adj (F a) (F b)) ∧
      (∀ a, F a ∈ marked → T.degree a = 2 ∧ a ∉ D) ∧
      (∀ ⦃a b⦄, F a ∈ marked → F b ∈ marked → ¬ T.Adj a b) := by
  classical
  obtain ⟨P, hPdeg, hPdis, hPcard⟩ := exists_bare_path_packing T hT (by omega)
  let Y := P.filter fun x => Disjoint (closedN T x) D
  have hYsub : Y ⊆ P := filter_subset _ _
  have hYcnt : Fintype.card V ≤ 10 * Y.card := by
    have hDel : P.card ≤ Y.card + D.card := card_filter_disjoint_add_ge P D (closedN T) hPdis
    omega
  have hbudget : Fintype.card C - Y.card + 4 * d ≤ (X \ marked).card := by
    have hadd := card_sdiff_add_card_eq_card hprotected
    have hYle := card_le_univ Y
    omega
  exact complete_of_separated_filled T hT G d hdeg Y D X marked
    (fun y hy => hPdeg y (hYsub hy)) (fun _ hx _ hy hne => hPdis (hYsub hx) (hYsub hy) hne)
    (fun _ hy => (mem_filter.mp hy).2) hDcomp hX hbudget (by omega) f hf hfX hfadj

end Erdos743.ProtectedCompletion

/- Sequential induced-piece embeddings for Janzer–Montgomery, §6.5. -/

namespace Erdos743.CompleteEndSchedule

open SimpleGraph Set
open TreePrescribedPieces CoverEndSourcePrep
open scoped Classical

variable {U V : Type*}

namespace Partial

variable {T : SimpleGraph U} {G : SimpleGraph V} {S P Q : Set U}

/-- Restrict a partial embedding to a smaller set of original source labels. -/
def restrict (e : Partial T G S) (h : P ⊆ S) : Partial T G P where
  map := ⟨fun x => e.map ⟨x.val, h x.property⟩,
    fun _ _ he => Subtype.ext (congrArg (fun z : S => z.val) (e.map.injective he))⟩
  adj := fun {x y} hadj => e.adj (x := ⟨x.val, h x.property⟩)
    (y := ⟨y.val, h y.property⟩) hadj

private theorem Extends.comp {R : Set U} {e : Partial T G Q} {f : Partial T G S}
    {p : Partial T G R} {h : S ⊆ Q} {hp : R ⊆ S}
    (he : e.Extends f h) (hf : f.Extends p hp) : e.Extends p (hp.trans h) :=
  fun x => (he ⟨x.val, hp x.property⟩).trans (hf x)

/-- A sealed end certifies its right degree in every completion of the current map. -/
def Sealed [LT V] (e : Partial T G S) (W : Set V) (cap : V → ℕ) : Prop :=
  ∀ (F : U → V), (∀ x : S, F x.val = e.map x) → ∀ a ∈ S, F a ∈ W →
    (∀ ⦃y⦄, T.Adj a y → y ∈ S) ∧ (JMCoverEnd.rightSet T F a).ncard ≤ cap (F a)

/-- The local target removes only images whose source labels do not belong to
the next piece. In particular it retains preplaced connector images. -/
def pool (f : Partial T G S) (P : Set U) (X ban : Set V) : Set V :=
  X \ (f.occupied P ∪ ban)

theorem occupied_subset_range (f : Partial T G S) (P : Set U) :
    f.occupied P ⊆ range f.map := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private theorem overlap_not_occupied (f : Partial T G S) (P : Set U) (x : S) (hp : x.val ∈ P) :
    f.map x ∉ f.occupied P := by
  rintro ⟨y, hy, he⟩
  exact hy ((f.map.injective he).symm ▸ hp)

theorem overlap_mem_pool (f : Partial T G S) (P : Set U) (X ban : Set V)
    (x : S) (hp : x.val ∈ P) (hx : f.map x ∈ X) (hb : f.map x ∉ ban) :
    f.map x ∈ f.pool P X ban :=
  ⟨hx, fun h => h.elim (f.overlap_not_occupied P x hp) hb⟩

theorem disjoint_pool (f : Partial T G S) (P : Set U) (X ban : Set V) :
    Disjoint (f.pool P X ban) (f.occupied P) :=
  Set.disjoint_left.mpr fun _ hx hy => hx.2 (Or.inl hy)

private theorem fresh_of_pool {f : Partial T G S} {g : Partial T G P}
    {W X ban : Set V} (hg : range g.map ⊆ W ∪ f.pool P X ban)
    (hW : Disjoint W (range f.map)) : Disjoint (range g.map) (f.occupied P) :=
  Set.disjoint_left.mpr fun _ hz hu => (hg hz).elim
    (fun hw => Set.disjoint_left.mp hW hw (f.occupied_subset_range P hu))
    (fun hp => Set.disjoint_left.mp (f.disjoint_pool P X ban) hp hu)

theorem ncard_range (f : Partial T G S) : (range f.map).ncard = S.ncard := by
  rw [Set.ncard_range_of_injective f.map.injective, Nat.card_coe_set_eq]

/-- Uniform lower bound valid at every stage, irrespective of how many of
the already covered images lie in earlier left-hand blocks. -/
theorem pool_ncard_add_ge [Finite V] (f : Partial T G S) (P : Set U) (X ban : Set V) :
    X.ncard ≤ (f.pool P X ban).ncard + S.ncard + ban.ncard := by
  have h := Set.ncard_le_ncard_sdiff_add_ncard X (f.occupied P ∪ ban)
  have ho := Set.ncard_le_ncard (f.occupied_subset_range P)
  rw [f.ncard_range] at ho
  have hba := Set.ncard_union_le (f.occupied P) ban
  change X.ncard ≤ (f.pool P X ban).ncard + (f.occupied P ∪ ban).ncard at h
  omega

theorem five_sixths_pool [Finite V] (f : Partial T G S) (P : Set U) (X ban : Set V)
    (n : ℕ) (hX : 100 * X.ncard ≥ 98 * n)
    (hS : 100 * S.ncard ≤ 3 * n) (hban : 100 * ban.ncard ≤ 2 * n) :
    5 * n ≤ 6 * (f.pool P X ban).ncard := by
  have h := f.pool_ncard_add_ge P X ban
  omega

end Partial

open Partial

variable {T : SimpleGraph U} {G : SimpleGraph V} {S : Set U}

/-- Extend the partial map by a piece, keeping only the actual union of the
images and the early certificate. The new early class may be just the holes. -/
private theorem glue_early [LT V] (f : Partial T G S) {P : Set U} (g : Partial T G P)
    {B C X ban : Set V} {cap : V → ℕ}
    (boundary : TreePrescribedPieces.boundary T P ⊆ S)
    (agree : ∀ (x : S) (hx : x.val ∈ P), g.map ⟨x.val,hx⟩ = f.map x)
    (old : range f.map ⊆ B ∪ (X \ ban)) (new : range g.map ⊆ C ∪ f.pool P X ban)
    (fresh : Disjoint C (range f.map)) (sep : Disjoint (B ∪ C) X)
    (hf : f.Sealed B cap) (hg : g.Sealed C cap) :
    ∃ e : Partial T G (S ∪ P), e.Extends f subset_union_left ∧
      range e.map = range f.map ∪ range g.map ∧ range e.map ⊆ (B ∪ C) ∪ (X \ ban) ∧
      e.Sealed (B ∪ C) cap := by
  obtain ⟨e, left, right, hr⟩ := f.glue g boundary agree (Partial.fresh_of_pool new fresh)
  refine ⟨e, left, hr, ?_, ?_⟩
  · rw [hr]
    exact union_subset (old.trans (union_subset_union subset_union_left subset_rfl))
      (new.trans (union_subset_union subset_union_right (sdiff_subset_sdiff_right subset_union_right)))
  · intro F hF a ha hw
    have hf' (x : S) : F x.val = f.map x := (hF ⟨_,Or.inl x.property⟩).trans (left x)
    have hg' (x : P) : F x.val = g.map x := (hF ⟨_,Or.inr x.property⟩).trans (right x)
    have noX : F a ∉ X := Set.disjoint_left.mp sep hw
    rcases ha with ha | ha
    · obtain ⟨hc,hb⟩ := hf F hf' a ha ((old ⟨⟨a,ha⟩,(hf' ⟨a,ha⟩).symm⟩).resolve_right (noX ·.1))
      exact ⟨fun {_} h => Or.inl (hc h),hb⟩
    · obtain ⟨hc,hb⟩ := hg F hg' a ha ((new ⟨⟨a,ha⟩,(hg' ⟨a,ha⟩).symm⟩).resolve_right (noX ·.1))
      exact ⟨fun {_} h => Or.inr (hc h),hb⟩

private theorem sealed_leaves [Finite U] [LT V] {A P : Set U} (g : Partial T G P)
    {W : Set V} {cap : V → ℕ}
    (leaves : ∀ x : P, g.map x ∈ W → x.val ∈ nonconnectorLeaves T A P)
    (one : ∀ v ∈ W, 1 ≤ cap v) : g.Sealed W cap := by
  intro F hF a ha hw
  obtain ⟨_, nonconnector, y, _, unique⟩ := leaves ⟨a,ha⟩ (hF ⟨a,ha⟩ ▸ hw)
  refine ⟨fun {_} h => adj_mem_of_nonconnector T ha nonconnector h, ?_⟩
  have sub : JMCoverEnd.rightSet T F a ⊆ {y} := fun _ h => unique _ h.1
  exact (by simpa using Set.ncard_le_ncard sub : _ ≤ 1).trans (one _ hw)

/-- The section’s output, with D2 strengthened from degree into `X` to degree
in the whole tree at every preimage of a marked vertex. -/
structure Completed [LT V] (T : SimpleGraph U) (G : SimpleGraph V)
    (W X marked reserve : Set V) (cap : V → ℕ) [Fintype U] where
  map : U ↪ V
  adj : ∀ ⦃a b⦄, T.Adj a b → G.Adj (map a) (map b)
  range_eq : range map = W ∪ X
  right : ∀ a, map a ∈ W → (JMCoverEnd.rightSet T map a).ncard ≤ cap (map a)
  marked_degree : ∀ a, map a ∈ marked → (T.neighborSet a).ncard = 2
  reserve_no_W : ∀ ⦃a b⦄, map a ∈ reserve → map b ∈ W → ¬ T.Adj a b
  reserve_independent : ∀ ⦃a b⦄, map a ∈ reserve → map b ∈ reserve → ¬ T.Adj a b

theorem prescribe {I : Type*} (f : Partial T G S) (j : I ↪ U)
    (D : Finset I) (hD : ∀ x, x ∈ D ↔ j x ∈ S) (fallback : V) :
    ∃ m : I → V, (∀ x (hx : j x ∈ S), m x = f.map ⟨j x, hx⟩) ∧
      JMCoverEnd.EndPartial (T.comap j) G D m := by
  classical
  let m (x : I) := if h : j x ∈ S then f.map ⟨j x, h⟩ else fallback
  have hm (x : I) (hx : j x ∈ S) : m x = f.map ⟨j x, hx⟩ := dif_pos hx
  refine ⟨m, hm, ⟨?_, ?_⟩⟩
  · intro x hx y hy he
    rw [hm x ((hD x).1 hx), hm y ((hD y).1 hy)] at he
    exact j.injective (congrArg Subtype.val (f.map.injective he))
  · intro x y hx hy hadj
    rw [hm x ((hD x).1 hx), hm y ((hD y).1 hy)]
    exact f.adj (x := ⟨j x, (hD x).1 hx⟩) (y := ⟨j y, (hD y).1 hy⟩) hadj

/-- Lemma 6.2 on the original labels: the progressive ordering contributes
at most `κ` earlier neighbours, and only the new images need lie in `available`. -/
theorem greedy_extend [Fintype U] [Fintype V]
    (hT : T.IsTree) (f : Partial T G S) {R : Set U} (hSR : S ⊆ R)
    (available : Set V) (d κ : ℕ) (hκ : 1 ≤ κ)
    (hcount : Nat.card (T.induce S).ConnectedComponent ≤ κ)
    {H : SimpleGraph V} (complete : ∀ u v, u ≠ v → G.Adj u v ∨ H.Adj u v)
    (hdeg : ∀ v : V, (SmallEnd.forbiddenNeighbors H v).card ≤ d)
    (hbudget : R.ncard + κ * d ≤ available.ncard) (v₀ : V) :
    ∃ g : Partial T G R, g.Extends f hSR ∧
      ∀ x : R, x.val ∉ S → g.map x ∈ available := by
  classical
  lift S to Finset U using S.toFinite
  lift R to Finset U using R.toFinite
  lift available to Finset V using available.toFinite
  simp only [Set.ncard_coe_finset] at hbudget
  obtain ⟨m,hm,part⟩ := prescribe f (Function.Embedding.refl U) S (fun _ => Iff.rfl) v₀
  obtain ⟨g,⟨hi,ha⟩,eq,mem⟩ := part.extend hT complete hdeg (show S ⊆ R from hSR) hκ hcount available hbudget
  exact ⟨⟨⟨fun x => g x.val, fun x y e => Subtype.ext (hi x.property y.property e)⟩,
    fun {x y} e => ha x.property y.property e⟩,fun x => (eq x x.property).trans (hm x x.property),
    fun x hx => mem _ (Finset.mem_sdiff.mpr ⟨x.property,hx⟩)⟩

/-- D1's cap is two precisely at a least point of one of the prescribed
blocks, no matter which end actually covers the point. -/
noncomputable def endCap [LinearOrder V] {k : ℕ} (W : Fin k → Set V) (v : V) : ℕ :=
  open Classical in
  if ∃ i, v ∈ W i ∧ ∀ w ∈ W i, v ≤ w then 2 else 1

theorem one_le_endCap [LinearOrder V] {k : ℕ} (W : Fin k → Set V) (v : V) :
    1 ≤ endCap W v := by
  classical
  unfold endCap
  split <;> omega

/-- The input from Lemma 6.3, on one actual induced end. Its connector
embedding is supplied by the scheduler, not selected anew by the local lemma. -/
def LocalEnds [LinearOrder V] {k n : ℕ} {A : Set U}
    (W : Fin k → Set V) (L : SourceLayout T A n (fun i => (W i).ncard))
    (G : SimpleGraph V) (X : Set V) : Prop :=
  ∀ (i : Fin k) (Y : Set V), Y ⊆ X → 5 * n ≤ 6 * Y.ncard →
    ∀ c : Partial T G (L.gapConnector i), range c.map ⊆ Y →
      ∃ g : Partial T G (L.gapPiece i),
        g.Extends c (markedBoundary_subset T A _) ∧ range g.map ⊆ W i ∪ Y ∧
        g.Sealed (W i) (endCap W) ∧
        100 * (W i \ range g.map).ncard ≤ leafCount T A (L.gapPiece i)

private def family {ι α : Type*} (s : Finset ι) (F : ι → Set α) : Set α := ⋃ i ∈ s, F i

private lemma family_insert {ι α : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (F : ι → Set α) :
    family (insert i s) F = family s F ∪ F i := by
  rw [family, family, Finset.set_biUnion_insert, union_comm]

private theorem early_size [Finite U] {k n : ℕ} {A : Set U} {m : Fin k → ℕ}
    (L : SourceLayout T A n m) (hn : 2000 ≤ n) (hA : A.ncard ≤ 2) :
    100 * (A ∪ markedBoundary T A L.F₂ ∪ L.F₁).ncard ≤ 3 * n := by
  let C := markedBoundary T A L.F₂
  have hu := Set.ncard_union_le A C
  have hl := Set.ncard_union_le (A ∪ C) L.F₁
  have hc : C.ncard ≤ 2 := L.pieces.marked 1
  have hs : 100 * L.F₁.ncard ≤ n := L.size₁.2
  change 100 * (A ∪ C ∪ L.F₁).ncard ≤ 3 * n
  omega

theorem schedule_layout [Finite U] [Finite V] [LinearOrder V] {k n : ℕ}
    {A : Set U} (W : Fin k → Set V) (L : SourceLayout T A n (fun i => (W i).ncard))
    (X ban : Set V) (p : Partial T G L.gapSeed) (hp : range p.map ⊆ X \ ban)
    (hn : 2000 ≤ n) (hA : A.ncard ≤ 2) (hX : 98 * n ≤ 100 * X.ncard)
    (hban : 100 * ban.ncard ≤ 2 * n)
    (hWX : ∀ i, Disjoint (W i) X) (hW : Pairwise fun i j => Disjoint (W i) (W j))
    (place : LocalEnds W L G X) :
    let R := A ∪ markedBoundary T A L.F₂ ∪ L.F₁
    let W₀ := ⋃ i, W i
    ∃ f : Partial T G R, (∃ h : L.gapSeed ⊆ R, f.Extends p h) ∧
      range f.map ⊆ W₀ ∪ (X \ ban) ∧ f.Sealed W₀ (endCap W) ∧
      100 * (W₀ \ range f.map).ncard ≤ leafCount T A L.F₁ := by
  classical
  let P := L.gapPiece
  let leaves (i : Fin k) := leafCount T A (P i)
  let R := A ∪ markedBoundary T A L.F₂ ∪ L.F₁
  have allPieces : L.gapSeed ∪ (⋃ i, P i) = R := L.gapSeed_union
  have sizeR : 100 * R.ncard ≤ 3*n := early_size L hn hA
  let Good (S : Set U) (B : Set V) (budget : ℕ) :=
    ∃ f : Partial T G S, (∃ h, f.Extends p h) ∧
      range f.map ⊆ B ∪ (X \ ban) ∧ f.Sealed B (endCap W) ∧
      100 * (B \ range f.map).ncard ≤ budget
  have run (s : Finset (Fin k)) :
      Good (L.gapSeed ∪ family s P) (family s W) (∑ i ∈ s, leaves i) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [family, Finset.notMem_empty, Set.iUnion_of_empty,
        Set.iUnion_empty, Set.union_empty, Finset.sum_empty]
      unfold Good
      simp only [Set.empty_union, Set.empty_sdiff, Set.ncard_empty, Nat.mul_zero]
      exact ⟨p, ⟨subset_rfl, fun _ => rfl⟩, hp, fun _ _ _ _ h => h.elim, le_rfl⟩
    | @insert i s hi ih =>
      rw [family_insert, family_insert, ← Set.union_assoc, Finset.sum_insert hi]
      let S := L.gapSeed ∪ family s P
      let H := family s W
      obtain ⟨f, ⟨hs, he⟩, hr, sealed, hgap⟩ := ih
      have toSeed : L.gapConnector i ⊆ L.gapSeed := fun _ h => ((L.gapSeed_inter i).symm ▸ h : _ ∈ L.gapSeed ∩ P i).1
      have sub : S ⊆ R := by
        rw [← allPieces]; refine Set.union_subset_union_right _ ?_
        exact Set.iUnion₂_subset fun j _ => Set.subset_iUnion P j
      have hY := f.five_sixths_pool (P i) X ban n hX ((Nat.mul_le_mul_left _ (Set.ncard_le_ncard sub)).trans sizeR) hban
      let c := f.restrict (toSeed.trans hs)
      have images : range c.map ⊆ f.pool (P i) X ban := by
        rintro _ ⟨x, rfl⟩
        have hx : c.map x = p.map ⟨x.val, toSeed x.property⟩ := he ⟨_, toSeed x.property⟩
        have hz := hp ⟨⟨x.val,toSeed x.property⟩,rfl⟩
        exact f.overlap_mem_pool _ X ban _ (markedBoundary_subset T A _ x.property) (hx.symm ▸ hz.1) (hx.symm ▸ hz.2)
      obtain ⟨g, hg, placed, gs, missed⟩ := place i _ (fun _ h => h.1) hY c images
      have separate : Disjoint (W i) H := by
        simp only [H, family, Set.disjoint_iUnion_right]
        exact fun j hj => hW (fun e => hi (e.symm ▸ hj))
      have apart : Disjoint H X := by
        simp only [H, family, Set.disjoint_iUnion_left]; exact fun j _ => hWX j
      have fresh : Disjoint (W i) (range f.map) := Set.disjoint_left.mpr fun _ hw h =>
        (hr h).elim (fun t => Set.disjoint_left.mp separate hw t) (fun t => Set.disjoint_left.mp (hWX i) hw t.1)
      have agree (x : S) (hx : x.val ∈ P i) : g.map ⟨x.val,hx⟩ = f.map x := by
        apply hg ⟨x.val, ?_⟩
        rcases x.property with old | old
        · exact L.gapSeed_inter i ▸ (show x.val ∈ L.gapSeed ∩ P i from ⟨old,hx⟩)
        · simp only [family, Set.mem_iUnion] at old
          obtain ⟨j,hj,hp'⟩ := old
          have ne : i ≠ j := fun h => hi (h.symm ▸ hj)
          exact overlap_mem_markedBoundary T A L.gap_pieces ne hx hp'
      obtain ⟨e, left, rng, rangeE, hSealed⟩ := glue_early f g
        (fun _ h => Or.inl (toSeed (Or.inl h))) agree hr placed fresh
        (Set.disjoint_union_left.mpr ⟨apart,hWX i⟩) sealed gs
      refine ⟨e, ⟨_, left.comp he⟩, rangeE, hSealed, ?_⟩
      rw [rng]
      have sub : (H ∪ W i) \ (range f.map ∪ range g.map) ⊆
          (H \ range f.map) ∪ (W i \ range g.map) :=
        fun _ h => h.1.imp (fun h' => ⟨h',fun h'' => h.2 (Or.inl h'')⟩)
          (fun h' => ⟨h',fun h'' => h.2 (Or.inr h'')⟩)
      have h := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
      change 100 * (H \ range f.map).ncard ≤ _ at hgap
      change 100 * (W i \ range g.map).ncard ≤ leaves i at missed
      change 100 * ((H ∪ W i) \ (range f.map ∪ range g.map)).ncard ≤ _
      omega
  have full := run Finset.univ
  simp only [family, Finset.mem_univ, Set.iUnion_true, allPieces] at full
  obtain ⟨f, he, hr, sealed, hg⟩ := full
  exact ⟨f, he, hr, sealed, hg.trans L.gap_leaf_budget⟩

/-- The local Lemma 6.6 output on the actual induced second small piece. Its
eligible reserve consists of the connector images plus three unused points. -/
def LocalGap {k n : ℕ} {A : Set U}
    (W : Fin k → Set V) (L : SourceLayout T A n (fun i => (W i).ncard))
    (G : SimpleGraph V) (X assist reserve : Set V) : Prop :=
  ∀ (C : Partial T G (markedBoundary T A L.F₂)) (Wgap Y : Set V),
    Wgap ⊆ (⋃ i, W i) → Wgap.ncard ≤ leafCount T A L.F₂ →
    Y ⊆ X → 5 * n ≤ 6 * Y.ncard →
    range C.map ⊆ Y ∩ assist → reserve ⊆ Y ∩ assist →
    ∃ g : Partial T G L.F₂, g.Extends C (markedBoundary_subset T A _) ∧
      range g.map ⊆ Wgap ∪ Y ∧ Wgap ⊆ range g.map ∧
      ∀ x, g.map x ∈ Wgap → x.val ∈ nonconnectorLeaves T A L.F₂

theorem fill_layout [Finite U] [Finite V] [LinearOrder V] {k n : ℕ}
    {A : Set U} (W : Fin k → Set V) (L : SourceLayout T A n (fun i => (W i).ncard))
    (X ban assist reserve : Set V)
    (p : Partial T G L.gapSeed)
    (f : Partial T G (A ∪ markedBoundary T A L.F₂ ∪ L.F₁))
    (hp : ∃ h : L.gapSeed ⊆ A ∪ markedBoundary T A L.F₂ ∪ L.F₁, f.Extends p h)
    (hP : ∀ x : L.gapSeed, x.val ∈ markedBoundary T A L.F₂ → p.map x ∈ assist)
    (hpRange : range p.map ⊆ X \ (ban ∪ reserve))
    (hrange : range f.map ⊆ (⋃ i, W i) ∪ (X \ (ban ∪ reserve)))
    (sealed : f.Sealed (⋃ i, W i) (endCap W))
    (hGap : 100 * ((⋃ i, W i) \ range f.map).ncard ≤ leafCount T A L.F₁)
    (hn : 2000 ≤ n) (hA : A.ncard ≤ 2)
    (hX : 98 * n ≤ 100 * X.ncard) (hBan : 100 * ban.ncard ≤ 2 * n)
    (hWX : Disjoint (⋃ i, W i) X) (hReserve : reserve ⊆ (X \ ban) ∩ assist)
    (place : LocalGap W L G X assist reserve) :
    ∃ e : Partial T G (A ∪ L.F₁ ∪ L.F₂),
      (∃ h : L.gapSeed ⊆ A ∪ L.F₁ ∪ L.F₂, e.Extends p h) ∧
      range e.map ⊆ (⋃ i, W i) ∪ (X \ ban) ∧ (⋃ i, W i) ⊆ range e.map ∧
      e.Sealed (⋃ i, W i) (endCap W) := by
  classical
  let S := A ∪ markedBoundary T A L.F₂ ∪ L.F₁
  let W₀ := ⋃ i, W i
  let C := markedBoundary T A L.F₂
  obtain ⟨hPS, hf⟩ := hp
  have hCS : C ⊆ S := fun _ hx => Or.inl (Or.inr hx)
  have hCP : C ⊆ L.gapSeed := fun _ hx => Or.inl (Or.inr hx)
  have hOverlap : S ∩ L.F₂ ⊆ C := by
    rintro x ⟨(hx | hx) | hx, hx₂⟩
    · exact mark_mem_boundary T A _ hx₂ hx
    · exact hx
    · exact overlap_mem_markedBoundary T A L.pieces (by decide : (1 : Fin 2) ≠ 0) hx₂ hx
  have hSize : 100 * S.ncard ≤ 3 * n := early_size L hn hA
  let Y := f.pool L.F₂ X ban
  have hY : 5 * n ≤ 6 * Y.ncard := f.five_sixths_pool _ X ban n hX hSize hBan
  have hGap₂ : (W₀ \ range f.map).ncard ≤ leafCount T A L.F₂ := by
    have h := L.leaf_order
    change leafCount T A L.F₁ ≤ leafCount T A L.F₂ at h
    change 100 * (W₀ \ range f.map).ncard ≤ leafCount T A L.F₁ at hGap
    omega
  let c := f.restrict hCS
  have hc : range c.map ⊆ Y ∩ assist := by
    rintro _ ⟨x, rfl⟩
    let a : L.gapSeed := ⟨x.val, hCP x.property⟩
    have he : c.map x = p.map a := hf a
    have hx := hpRange ⟨a, rfl⟩
    exact ⟨f.overlap_mem_pool _ X ban _ (markedBoundary_subset T A _ x.property)
      (he.symm ▸ hx.1) (he.symm ▸ fun hb => hx.2 (Or.inl hb)), he.symm ▸ hP a x.property⟩
  have hresY : reserve ⊆ Y ∩ assist := by
    intro v hv
    have hs := hReserve hv
    refine ⟨⟨hs.1.1, ?_⟩, hs.2⟩
    rintro (ho | hb)
    · have h := hrange (f.occupied_subset_range L.F₂ ho)
      exact h.elim (fun hw => Set.disjoint_left.mp hWX hw hs.1.1)
        (fun hx => hx.2 (Or.inr hv))
    · exact hs.1.2 hb
  obtain ⟨g, hg, hrG, hWg, hLeaf⟩ :=
    place c (W₀ \ range f.map) Y (fun _ hv => hv.1) hGap₂ (fun _ hv => hv.1) hY hc hresY
  have hAgree (x : S) (hx : x.val ∈ L.F₂) : g.map ⟨x.val, hx⟩ = f.map x :=
    hg ⟨x.val, hOverlap ⟨x.property, hx⟩⟩
  have hOldR : range f.map ⊆ W₀ ∪ (X \ ban) := by
    intro v hv
    exact (hrange hv).imp id (fun h => ⟨h.1, fun hb => h.2 (Or.inl hb)⟩)
  have subGap : W₀ \ range f.map ⊆ W₀ := Set.sdiff_subset
  have sep : Disjoint (W₀ ∪ (W₀ \ range f.map)) X := by
    rwa [Set.union_eq_left.mpr subGap]
  have hfresh : Disjoint (W₀ \ range f.map) (range f.map) := Set.disjoint_sdiff_left
  obtain ⟨e, he, rng, rangeE, hSealed⟩ := glue_early f g
    (fun _ hx => hCS (Or.inl hx)) hAgree hOldR hrG hfresh sep sealed
    (sealed_leaves g hLeaf (fun v _ => one_le_endCap W v))
  rw [Set.union_eq_left.mpr subGap] at rangeE hSealed
  have cover : W₀ ⊆ range e.map := by
    rw [rng]
    intro v hv
    by_cases hvf : v ∈ range f.map
    · exact Or.inl hvf
    · exact Or.inr (hWg ⟨hv,hvf⟩)
  have hDom : S ∪ L.F₂ = A ∪ L.F₁ ∪ L.F₂ := by
    calc
      (A ∪ C ∪ L.F₁) ∪ L.F₂ = (A ∪ L.F₁) ∪ (C ∪ L.F₂) := by ac_rfl
      _ = _ := by rw [Set.union_eq_right.mpr (markedBoundary_subset T A L.F₂)]
  have hEP : ∃ h : L.gapSeed ⊆ S ∪ L.F₂, e.Extends p h :=
    ⟨_, he.comp hf⟩
  exact hDom ▸ (show ∃ e : Partial T G (S ∪ L.F₂), _ from
    ⟨e, hEP, rangeE, cover, hSealed⟩)

abbrev lateSeed {k n : ℕ} {A : Set U} {m : Fin k → ℕ}
    (L : SourceLayout T A n m) : Set U := A ∪ L.F₁ ∪ L.F₂

theorem lateSeed_components [Finite U] {k n : ℕ} {A : Set U} {m : Fin k → ℕ}
    (L : SourceLayout T A n m) (hA : A.ncard ≤ 2) :
    Nat.card (T.induce (lateSeed L)).ConnectedComponent ≤ 4 := by
  change Nat.card (T.induce (A ∪ L.F₁ ∪ L.F₂)).ConnectedComponent ≤ 4
  have a := JMCoverEnd.component_attach T A L.F₁ (L.pieces.connected 0).preconnected
  have b := JMCoverEnd.component_attach T (A ∪ L.F₁) L.F₂ (L.pieces.connected 1).preconnected
  have c := JMCoverEnd.component_seed T A
  omega

/-- The full sequential assembly for §6.5. The two local extensions are
the induced-piece interfaces of Lemmas 6.3 and 6.6. -/
theorem run_layout [Fintype U] [Fintype V] [DecidableEq V] [LinearOrder V] [DecidableRel G.Adj] [DecidableRel T.Adj]
    {k : ℕ} {A : Set U} (W : Fin k → Set V)
    (L : SourceLayout T A (Fintype.card V) (fun i => (W i).ncard))
    (hT : T.IsTree) (X : Set V) (marked : Finset V) (slots assist spare : Set V)
    (p : Partial T G L.gapSeed)
    (hpRange : range p.map ⊆ X \ ((marked : Set V) ∪ spare))
    (hpAssist : ∀ x : L.gapSeed, x.val ∈ markedBoundary T A L.F₂ → p.map x ∈ assist)
    (hn : 2000 ≤ Fintype.card V) (hA : A.ncard ≤ 2)
    (hX : 98 * Fintype.card V ≤ 100 * X.ncard)
    (hWX : ∀ i, Disjoint (W i) X) (hW : Pairwise fun i j => Disjoint (W i) (W j))
    (hbal : ((⋃ i, W i) ∪ X).ncard = Nat.card U)
    (hMarked : (marked : Set V) ⊆ X) (hSlots : slots ⊆ marked)
    (hSpare : spare ⊆ (X \ (marked : Set V)) ∩ assist)
    (hBan : 100 * ((marked : Set V) ∪ spare).ncard ≤ 2 * Fintype.card V)
    (ends : LocalEnds W L G X) (gap : LocalGap W L G X assist spare)
    (d : ℕ) (hdn : 50 * d ≤ Fintype.card V)
    (hd : ∀ v : V, Gᶜ.degree v ≤ d)
    (hsize : 99 * Fintype.card V ≤ 100 * Fintype.card U)
    (hleaves : 770 * (BarePaths.leafVertices T).card ≤ Fintype.card V) :
    ∃ F : Completed T G (⋃ i, W i) X marked slots (endCap W),
      ∀ x : L.gapSeed, F.map x.val = p.map x := by
  classical
  have hBan' : 100 * marked.card ≤ 2 * Fintype.card V := by
    rw [← Set.ncard_coe_finset]
    exact (Nat.mul_le_mul_left 100 (Set.ncard_le_ncard Set.subset_union_left)).trans hBan
  have hDisj : Disjoint (⋃ i, W i) X := by
    rw [Set.disjoint_iUnion_left]
    exact hWX
  obtain ⟨f, hf, hfr, hfc, hfg⟩ :=
    schedule_layout W L X ((marked : Set V) ∪ spare) p hpRange hn hA hX hBan hWX hW ends
  obtain ⟨e, he, her, hew, hec⟩ :=
    fill_layout W L X marked assist spare p f hf hpAssist hpRange hfr hfc hfg hn hA
      hX (by simpa using hBan') hDisj hSpare gap
  let S := lateSeed L
  let Z := (⋃ i, W i) ∪ X
  let D := S.toFinset
  have hD (x : U) : x ∈ D ↔ x ∈ S := Set.mem_toFinset
  have hZ (v : V) : v ∈ Z.toFinset ↔ v ∈ Z := Set.mem_toFinset
  have hDsize : 20 * D.card ≤ Fintype.card V := by
    have hu := Set.ncard_union_le (A ∪ L.F₁) L.F₂
    have ha := Set.ncard_union_le A L.F₁
    have h₁ : 100 * L.F₁.ncard ≤ Fintype.card V := L.size₁.2
    have h₂ : 100 * L.F₂.ncard ≤ Fintype.card V := L.size₂.2
    rw [← Set.ncard_eq_toFinset_card' S]
    change 20 * (A ∪ L.F₁ ∪ L.F₂).ncard ≤ _
    omega
  have hcomp : Nat.card (T.induce (D : Set U)).ConnectedComponent ≤ 4 := by
    rw [show (D : Set U) = S from Set.ext hD]
    exact lateSeed_components L hA
  have zcard : Z.toFinset.card = Fintype.card U :=
    (Set.ncard_eq_toFinset_card' Z).symm.trans (hbal.trans Nat.card_eq_fintype_card)
  let v₀ := Classical.choice (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V))
  obtain ⟨m, hm, part⟩ := prescribe e (Function.Embedding.refl U) D hD v₀
  have old (x : U) (hx : x ∈ D) : m x ∈ Z.toFinset \ marked := by
    rw [hm x ((hD x).1 hx)]
    obtain hw | hy := her (show e.map ⟨x, (hD x).1 hx⟩ ∈ range e.map from ⟨_,rfl⟩)
    · exact Finset.mem_sdiff.mpr ⟨(hZ _).2 (Or.inl hw), fun h => Set.disjoint_left.mp hDisj hw (hMarked h)⟩
    · exact Finset.mem_sdiff.mpr ⟨(hZ _).2 (Or.inr hy.1),hy.2⟩
  obtain ⟨F, mem, agree, adj, mark, indep⟩ := ProtectedCompletion.exists_completion_filled
    T hT G D Z.toFinset marked d hn hsize hleaves hdn hd hcomp hDsize zcard
    (fun v hv => (hZ v).2 (Or.inr (hMarked hv))) hBan' m part.inj old part.adj
  have keep (x : S) : F x.val = e.map x := (agree x ((hD x).2 x.property)).trans (hm x x.property)
  have early (a : U) (ha : F a ∈ ⋃ i, W i) : ∃ x : S, x.val = a := by
    obtain ⟨x,hx⟩ := hew ha
    exact ⟨x,F.injective ((keep x).trans hx)⟩
  obtain ⟨sub, ext⟩ := he
  refine ⟨⟨F, adj, Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr fun a => (hZ _).1 (mem a))
    (by rw [Set.ncard_range_of_injective F.injective, hbal]), ?_, ?_, ?_, ?_⟩,
    fun x => (keep ⟨x.val, sub x.property⟩).trans (ext x)⟩
  · intro a ha
    obtain ⟨x,rfl⟩ := early a ha
    exact (hec F keep x.val x.property ha).2
  · exact fun a ha => (Erdos743.degree_eq_ncard T a).symm.trans (mark a ha).1
  · intro a b ha hb edge
    obtain ⟨x,rfl⟩ := early b hb
    exact (mark a (hSlots ha)).2 ((hD a).2 ((hec F keep x.val x.property hb).1 edge.symm))
  · exact fun {_ _} ha hb => indep (hSlots ha) (hSlots hb)
end Erdos743.CompleteEndSchedule

/- Apply JM Lemma 6.3 to a genuine induced source piece, retaining the
scheduler's connector values, closed neighbourhoods, and actual gap count. -/
namespace Erdos743.CoverStep

open SimpleGraph Finset
open CoverEndSourcePrep CompleteEndSchedule
open scoped Classical

variable {U V : Type*} [Fintype U] [Fintype V] [LinearOrder V]
variable {T : SimpleGraph U} {G H : SimpleGraph V}

/-- Use exactly the genuine marked connector vertices, not padded pins.
Thus zero, one, and two connectors keep the same ambient leaf count. -/
theorem placeMarked {A P : Set U} {W Y : Set V} {cap : V → ℕ} {d q : ℕ}
    (hT : (T.induce P).IsTree)
    (hmarks : (markedBoundary T A P).ncard ≤ 2)
    (complete : ∀ x y, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hdeg : ∀ x, (H.neighborSet x).ncard ≤ d)
    (hWdeg : ∀ x ∈ W, (H.neighborSet x).ncard ≤ q)
    (hWY : ∀ x ∈ W, ∀ y ∈ Y, x < y)
    (color : (H.induce W).Coloring (Fin 2))
    (iso : ∀ x ∈ W, (∀ y ∈ W, x ≤ y) → ∀ y ∈ W, ¬ H.Adj x y)
    (hcap₁ : ∀ x ∈ W, 1 ≤ cap x)
    (hcap₂ : ∀ x ∈ W, (∀ y ∈ W, x ≤ y) → 2 ≤ cap x)
    (hsize : 720000 * W.ncard ≤ P.ncard)
    (hroom : P.ncard + 3 * d + 202 * q + 1 ≤ Y.ncard)
    (c : Partial T G (markedBoundary T A P)) (hc : Set.range c.map ⊆ Y) :
    ∃ g : Partial T G P, g.Extends c (markedBoundary_subset T A P) ∧
      Set.range g.map ⊆ W ∪ Y ∧ g.Sealed W cap ∧
      100 * (W \ Set.range g.map).ncard ≤ leafCount T A P := by
  classical
  lift P to Finset U using P.toFinite
  lift W to Finset V using W.toFinite
  lift Y to Finset V using Y.toFinite
  simp only [Set.ncard_coe_finset] at hroom hsize
  obtain ⟨v,_⟩ := card_pos.mp (by omega : 0 < Y.card)
  let w := if h : W.Nonempty then W.min' h else v
  have first (h : W.Nonempty) : w ∈ W ∧ ∀ z ∈ W, w ≤ z := by
    simp only [w,dif_pos h]
    exact ⟨W.min'_mem h,W.min'_le⟩
  let C := JMCoverEnd.pieceConnectors T A P
  let j := Function.Embedding.subtype (· ∈ (P : Set U))
  have mem (x : (P : Set U)) : x ∈ C ↔ j x ∈ markedBoundary T A (P : Set U) := JMCoverEnd.mem_pieceConnectors T A P x
  obtain ⟨f, eq, hf⟩ := prescribe c j C mem v
  have deg (a : V) : (univ.filter (H.Adj a)).card ≤ d := by
    exact (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard (t := H.neighborSet a)
      (fun _ hx => (mem_filter.mp hx).2)).trans (hdeg a)
  have miss (a : V) (ha : a ∈ W) : (Y.filter fun b => ¬G.Adj a b).card ≤ q := by
    rw [← Set.ncard_coe_finset]
    exact (Set.ncard_le_ncard (t := H.neighborSet a) fun b hb =>
      (complete a b (ne_of_lt (hWY a ha b (mem_filter.mp hb).1))).resolve_left (mem_filter.mp hb).2).trans (hWdeg a ha)
  have host : JMCoverEnd.EndHost G H W Y d q := ⟨complete,deg,hWY,miss⟩
  have card : Fintype.card (↑P : Set U) = P.card := Nat.card_eq_fintype_card.symm.trans (Nat.card_eq_finsetCard P)
  obtain ⟨F,agree,map,range,gap,right⟩ := JMCoverEnd.coverEnd (T.induce (P : Set U)) hT C
    ((JMCoverEnd.pieceConnectors_card T A P).trans_le hmarks) _ (JMCoverEnd.piece_leaf_budget T A P)
    G H W Y w d q host color (fun h => (first h).1)
    (fun a h => let hz := mem_erase.mp h; lt_of_le_of_ne ((first ⟨_,hz.2⟩).2 _ hz.2) hz.1.symm)
    (fun a h => iso w (first ⟨_,h⟩).1 (first ⟨_,h⟩).2 a h)
    (by rwa [card]) (by rw [card]; omega)
    C Subset.rfl f hf (fun x hx => (eq x ((mem x).mp hx)).symm ▸ hc (Set.mem_range_self _))
  let g : Partial T G (↑P : Set U) := ⟨F,fun {_ _} h => map (map_adj_apply.mpr h)⟩
  have ext : g.Extends c (markedBoundary_subset T A _) := fun x =>
    let a : (P : Set U) := ⟨x.val,markedBoundary_subset T A _ x.property⟩
    (agree a ((mem a).mpr x.property)).trans (eq a x.property)
  refine ⟨g, ext, range, ?_, ?_⟩
  · intro out hOut a ha hw
    let x : (P : Set U) := ⟨a,ha⟩
    have hw' : g.map x ∈ W := hOut x ▸ hw
    have closed (y) (edge : T.Adj a y) : y ∈ P := by
      refine adj_mem_of_nonconnector T ha (U := A) (fun hx => ?_) edge
      exact (lt_irrefl _) (hWY _ hw' _ ((ext ⟨a,hx⟩).symm ▸ hc (Set.mem_range_self _)))
    refine ⟨fun {_} e => closed _ e,
      (JMCoverEnd.rightSet_le_of_closed g.map hOut x closed).trans ((right x hw').trans ?_)⟩
    rw [show out a = g.map x from hOut x]
    split
    next e => exact e ▸ hcap₂ w (first ⟨_,hw'⟩).1 (first ⟨_,hw'⟩).2
    next => exact hcap₁ _ hw'
  · have id : (↑(W.filter (· ∉ Set.range F)) : Set V) = (↑W : Set V) \ Set.range F := by ext; simp
    change 100 * ((↑W : Set V) \ Set.range F).ncard ≤ _
    rw [← id,Set.ncard_coe_finset]
    omega

/-- The paper's small-piece and density bounds imply the fully explicit
candidate allowance used by the local covering construction. -/
theorem stage_room {n p y d q : ℕ} (hn : 2000 ≤ n)
    (hP : 100 * p ≤ n) (hY : 5 * n ≤ 6 * y) (hd : 50 * d ≤ n) (hq : 400 * q ≤ n) :
    p + 3 * d + 202 * q + 1 ≤ y := by omega

/-- All actual gap pieces satisfy the local placement contract of the scheduler.
The scheduler supplies its own unoccupied candidate pool and overlap map. -/
theorem localEnds {k n : ℕ} {A : Set U} {X : Set V}
    (W : Fin k → Set V) (L : SourceLayout T A n (fun i => (W i).ncard))
    (hT : T.IsTree) (hn : 2000 ≤ n) {d q : ℕ} (hd : 50 * d ≤ n) (hq : 400 * q ≤ n)
    (complete : ∀ x y, x ≠ y → G.Adj x y ∨ H.Adj x y)
    (hdeg : ∀ x, (H.neighborSet x).ncard ≤ d)
    (hWdeg : ∀ i, ∀ x ∈ W i, (H.neighborSet x).ncard ≤ q)
    (hWX : ∀ i, ∀ x ∈ W i, ∀ y ∈ X, x < y)
    (color : ∀ i, (H.induce (W i)).Coloring (Fin 2))
    (iso : ∀ i, ∀ x ∈ W i, (∀ y ∈ W i, x ≤ y) → ∀ y ∈ W i, ¬ H.Adj x y) :
    LocalEnds W L G X := by
  classical
  intro i Y hYX hY c hc
  have hPT : (T.induce (L.gapPiece i)).IsTree :=
    ⟨L.gap_pieces.connected i, hT.isAcyclic.induce _⟩
  have hsome : 1000000 * ((W i).ncard + 1) ≤ (L.gapPiece i).ncard := L.gap_size i
  have hsize : 720000 * (W i).ncard ≤ (L.gapPiece i).ncard := by omega
  have hP : 100 * (L.gapPiece i).ncard ≤ n := by
    have h := Set.ncard_le_ncard (L.gap_pieces.subset i)
    have h₁ : 100 * L.F₁.ncard ≤ n := L.size₁.2
    change (L.gapPiece i).ncard ≤ L.F₁.ncard at h
    omega
  have hroom := stage_room hn hP hY hd hq
  have hcap₂ (x : V) (hx : x ∈ W i) (hmin : ∀ y ∈ W i, x ≤ y) : 2 ≤ endCap W x := by
    unfold endCap
    rw [if_pos ⟨i, hx, hmin⟩]
  exact placeMarked (cap := endCap W)
    hPT (L.gap_pieces.marked i) complete hdeg (hWdeg i)
    (fun x hx y hy => hWX i x hx y (hYX hy)) (color i) (iso i)
    (fun x _ => one_le_endCap W x) hcap₂ hsize hroom c hc

end Erdos743.CoverStep

/- Place the initial connectors and the gap seed before the cover schedule. -/

namespace Erdos743.CoverStart

open SimpleGraph CoverEndSourcePrep CompleteEndSchedule
open scoped Classical

variable {C V I : Type*} [Fintype C] [Fintype V] [Fintype I]
variable {T : SimpleGraph C} {U : Set C} {n : ℕ} {m : I → ℕ}

omit [Fintype C] in
/-- The prescribed source vertices already belong to the gap-seed domain. -/
theorem orig_subset (L : SourceLayout T U n m) : U ⊆ L.gapSeed :=
  fun _ hx => Or.inl (Or.inl hx)

omit [Fintype V] in
/-- Extend the original injection inside the connector clique. Reserve three
vertices after this extension, so no original or newly placed pin uses them. -/
private theorem place_pins {G : SimpleGraph V} {P : Set C} (hUP : U ⊆ P)
    (hP : P.ncard ≤ 4) (A : Finset V) (hA : A.card = 16)
    (hclique : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y)
    (e : Partial T G U) (he : Set.range e.map ⊆ (A : Set V)) :
    ∃ (p : Partial T G P) (R : Finset V), p.Extends e hUP ∧ R ⊆ A ∧ R.card = 3 ∧
      Set.range p.map ⊆ (A : Set V) ∧ Disjoint (Set.range p.map) (R : Set V) := by
  classical
  let i := Set.embeddingOfSubset U P hUP
  let a : U ↪ A := e.map.codRestrict _ (fun x => he (Set.mem_range_self x))
  have card : Fintype.card P = P.ncard := Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
  obtain ⟨j⟩ : Nonempty (P ↪ A) := Function.Embedding.nonempty_of_card_le (by rw [card,Fintype.card_coe]; omega)
  obtain ⟨σ, eq⟩ := Equiv.Perm.exists_extending_pair (i.trans j) a (i.trans j).injective a.injective
  let g := ((j.trans σ.toEmbedding).trans (Function.Embedding.subtype _))
  have mem (x : P) : g x ∈ A := (σ (j x)).property
  let p : Partial T G P := ⟨g, fun {x y} h => hclique _ (mem x) _ (mem y)
    (g.injective.ne fun eq => h.ne (congrArg Subtype.val eq))⟩
  let F := Finset.univ.map g
  have sub : F ⊆ A := fun _ h => (Finset.mem_map.mp h).elim fun x ⟨_,eq⟩ => eq ▸ mem x
  have room : 3 ≤ (A \ F).card := by rw [Finset.card_sdiff_of_subset sub]; simp [F,card,hA]; omega
  obtain ⟨R, hR, size⟩ := Finset.exists_subset_card_eq room
  refine ⟨p,R,fun x => congrArg Subtype.val (eq x),hR.trans Finset.sdiff_subset,size,
    fun _ ⟨x,h⟩ => h ▸ mem x,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,rfl⟩ hx
  exact (Finset.mem_sdiff.mp (hR hx)).2 (Finset.mem_map_of_mem g (Finset.mem_univ x))

/-- Start the cover schedule by placing the at most four marked source
vertices in the connector clique, then applying the greedy forest extension
with their at most four connected components as the neighbour bound. -/
theorem exists_start (L : SourceLayout T U n m) (hT : T.IsTree) (hU : U.ncard ≤ 2)
    (G H : SimpleGraph V) (d : ℕ)
    (hcomplete : ∀ u v : V, u ≠ v → G.Adj u v ∨ H.Adj u v)
    [DecidableEq V]
    (hdeg : ∀ v, (SmallEnd.forbiddenNeighbors H v).card ≤ d)
    (Aminus Xminus Xforb : Finset V) (hAcard : Aminus.card = 16)
    (hAX : Aminus ⊆ Xminus) (hAforb : Disjoint Aminus Xforb)
    (hclique : ∀ x ∈ Aminus, ∀ y ∈ Aminus, x ≠ y → G.Adj x y)
    (hbudget : L.F₁.ncard + 7 + 4*d ≤ (Xminus \ Xforb).card)
    (e : Partial T G U) (he : Set.range e.map ⊆ (Aminus : Set V)) :
    ∃ (p : Partial T G L.gapSeed) (R : Finset V),
      p.Extends e (orig_subset L) ∧ R ⊆ Aminus ∧ R.card = 3 ∧
      Set.range p.map ⊆ ((Xminus \ (Xforb ∪ R) : Finset V) : Set V) ∧
      ∀ x : L.gapSeed, x.val ∈ markedBoundary T U L.F₂ → p.map x ∈ Aminus := by
  classical
  let P := U ∪ markedBoundary T U L.F₂
  have hUP : U ⊆ P := Set.subset_union_left
  have hPgap : P ⊆ L.gapSeed := Set.subset_union_left
  have hP : P.ncard ≤ 4 := by
    have h₁ := Set.ncard_union_le U (markedBoundary T U L.F₂)
    have h₂ := L.pieces.marked 1
    change P.ncard ≤ _ at h₁
    change (markedBoundary T U L.F₂).ncard ≤ _ at h₂
    omega
  obtain ⟨pins, R, hext, hRA, hRcard, hpinsA, hpinsR⟩ :=
    place_pins hUP hP Aminus hAcard hclique e he
  let X := Xminus \ (Xforb ∪ R)
  have hpinsX (x : P) : pins.map x ∈ X := by
    have ha := hpinsA (Set.mem_range_self x)
    exact Finset.mem_sdiff.mpr ⟨hAX ha, fun hx => (Finset.mem_union.mp hx).elim
      (fun h => Finset.disjoint_left.mp hAforb ha h)
      (Set.disjoint_left.mp hpinsR (Set.mem_range_self x))⟩
  have hX : L.gapSeed.ncard + 4*d ≤ X.card := by
    have hsize := L.gapSeed_ncard_le hU
    have hXeq : X = (Xminus \ Xforb) \ R := by ext x; simp [X, and_assoc]
    rw [hXeq]
    have hc := Finset.card_sdiff_add_card_inter (Xminus \ Xforb) R
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := Xminus \ Xforb) (s₂ := R))
    omega
  obtain ⟨a,_⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have count := (JMCoverEnd.component_seed T P).trans hP
  obtain ⟨p,eq,fresh⟩ := greedy_extend hT pins hPgap (↑X : Set V) d 4 (by decide) count hcomplete hdeg
    (by simpa only [Set.ncard_coe_finset] using hX) a
  have hagree (x : L.gapSeed) (h : x.val ∈ P) : p.map x = pins.map ⟨x.val,h⟩ := eq ⟨_,h⟩
  have hpr (x : L.gapSeed) : p.map x ∈ X := by
    by_cases h : x.val ∈ P
    · exact (hagree x h).symm ▸ hpinsX ⟨_,h⟩
    · exact fresh x h
  refine ⟨p, R, ?_, hRA, hRcard, ?_, ?_⟩
  · intro x
    exact (hagree _ (hUP x.property)).trans (hext x)
  · rintro _ ⟨x, rfl⟩
    exact hpr x
  · intro x hx
    rw [hagree x (Or.inr hx)]
    exact hpinsA (Set.mem_range_self _)

end Erdos743.CoverStart

/- Janzer–Montgomery, Lemma 4.2, at the fixed scales used in the packing. -/

namespace Erdos743.ActualCover42

open SimpleGraph Set CompleteEndSchedule CoverEndSourcePrep
open scoped Classical BigOperators

variable {U : Type*} [Fintype U] {T : SimpleGraph U}
variable {n s k : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]

/-- The ordered host data of Lemma 4.2. `X` is the part still available for
this copy, while `Xall` is the common late part used for the degree guarantee. -/
structure Host (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (s k : ℕ) where
  W : Fin k → Finset (Fin n)
  X : Finset (Fin n)
  Xall : Finset (Fin n)
  assist : Finset (Fin n)
  slots : Finset (Fin n)
  nlarge : 2 * OrderedScale.L ≤ n
  scale : OrderedScale.D * s ≤ n
  classes : k ≤ s
  class_mass : (∑ i, (W i).card) ≤ s
  disjoint_classes : Pairwise fun i j => Disjoint (W i) (W j)
  X_subset : X ⊆ Xall
  assist_subset : assist ⊆ X
  assist_card : assist.card = 16
  slots_subset : slots ⊆ Xall
  slots_card : slots.card ≤ 20 * s
  order : ∀ i, ∀ v ∈ W i, ∀ x ∈ Xall, v < x
  degree : ∀ v, H.degree v ≤ n/50
  edges : H.edgeFinset.card ≤ s*n
  assist_cross : ∀ i, ∀ w ∈ W i, ∀ a ∈ assist, ¬ H.Adj w a
  assist_independent : ∀ a ∈ assist, ∀ b ∈ assist, ¬ H.Adj a b
  coloring : ∀ i, (H.induce (W i : Set (Fin n))).Coloring (Fin 2)
  least_isolated : ∀ i, ∀ v ∈ W i, (∀ w ∈ W i, v ≤ w) → ∀ w ∈ W i, ¬ H.Adj v w
  early_degree : ∀ i, ∀ v ∈ W i, H.degree v ≤ 2*s

namespace Host

abbrev blocks (h : Host H s k) (i : Fin k) : Set (Fin n) := h.W i
abbrev early (h : Host H s k) : Set (Fin n) := ⋃ i, h.blocks i
abbrev future (h : Host H s k) : Finset (Fin n) := h.slots \ h.assist
abbrev marked (h : Host H s k) : Finset (Fin n) := CoverForbidden.marked H h.X h.assist h.slots
abbrev protectedSlots (h : Host H s k) : Set (Fin n) := h.future ∩ (h.X : Set (Fin n))

lemma early_disjoint (h : Host H s k) : Disjoint h.early (h.Xall : Set (Fin n)) := by
  apply Set.disjoint_left.mpr
  intro v hv hx
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv
  exact (lt_irrefl v) (h.order i v hvi v hx)

lemma early_ncard (h : Host H s k) : h.early.ncard ≤ s := by
  let A := Finset.univ.biUnion h.W
  have he : (A : Set (Fin n)) = h.early := by
    ext v
    simp [A, Host.early, Host.blocks]
  rw [← he, Set.ncard_coe_finset]
  exact Finset.card_biUnion_le.trans h.class_mass

lemma marked_subset (h : Host H s k) : (h.marked : Set (Fin n)) ⊆ h.X :=
  fun _ hv => ((CoverForbidden.mem_marked ..).mp hv).1

lemma slot_marked (h : Host H s k) : h.protectedSlots ⊆ h.marked := by
  intro v hv
  obtain ⟨hs, ha⟩ := Finset.mem_sdiff.mp hv.1
  exact (CoverForbidden.mem_marked ..).mpr ⟨hv.2, ha, Or.inr hs⟩

end Host

/-- A completed embedding that agrees with the prescribed seed. -/
structure Output (h : Host H s k) (T : SimpleGraph U) {A : Set U}
    (e : Partial T Hᶜ A) extends Completed T Hᶜ h.early h.X h.marked h.protectedSlots (endCap h.blocks) where
  extends_seed : ∀ x : A, map x.val = e.map x

/-- The one remaining local interface (Lemma 6.6): the spare vertices are
exactly the three distinct, unused assisting vertices allocated by the seed. -/
def GapPlacement (h : Host H s k) (T : SimpleGraph U) (A : Set U) : Prop :=
  ∀ (L : SourceLayout T A (Fintype.card (Fin n)) (fun i => (h.blocks i).ncard))
    (spare : Finset (Fin n)),
    spare ⊆ h.assist → spare.card = 3 → LocalGap h.blocks L Hᶜ h.X h.assist spare

/-- Cover the specified ordered host range using the actual source decomposition,
seed, Lemma 6.3 and protected completion. Only the local Lemma 6.6 step is supplied. -/
theorem embed_of_local (h : Host H s k) (T : SimpleGraph U) (hT : T.IsTree)
    {A : Set U} (hA : A.ncard ≤ 2) (e : Partial T Hᶜ A)
    (he : range e.map ⊆ (h.assist : Set (Fin n)))
    (hsize : 99 * n ≤ 100 * Nat.card U)
    (hbal : (h.early ∪ (h.X : Set (Fin n))).ncard = Nat.card U)
    (hleaf : ∀ [DecidableRel T.Adj], (BarePaths.leafVertices T).card ≤ n / OrderedScale.L + 2)
    (gap : GapPlacement h T A) : Nonempty (Output h T e) := by
  classical
  let G := Hᶜ
  let d := n / 50
  let q := 2*s
  have hn : 2000 ≤ n := by have h' := h.nlarge; norm_num [OrderedScale.L] at h'; omega
  have hfin : Fintype.card (Fin n) = n := Fintype.card_fin n
  have hnd : 50 * d ≤ n := by dsimp [d]; omega
  have hnq : 400 * q ≤ n := by have hs := h.scale; dsimp [OrderedScale.D] at hs; dsimp [q]; omega
  have hd (v : Fin n) : H.degree v ≤ d := h.degree v
  have hForbidden (v : Fin n) : (SmallEnd.forbiddenNeighbors H v).card ≤ d := by
    exact (SmallEnd.card_forbiddenNeighbors H v).trans_le (hd v)
  have hcomplete (v w : Fin n) (hne : v ≠ w) : G.Adj v w ∨ H.Adj v w := by
    by_cases ha : H.Adj v w
    · exact Or.inr ha
    · exact Or.inl ⟨hne, ha⟩
  have hWX (i : Fin k) : Disjoint (h.blocks i) (h.X : Set (Fin n)) := by
    apply Set.disjoint_left.mpr
    intro v hv hx
    exact Set.disjoint_left.mp h.early_disjoint (Set.mem_iUnion.mpr ⟨i, hv⟩) (h.X_subset hx)
  have hWW : Pairwise fun i j => Disjoint (h.blocks i) (h.blocks j) :=
    fun i j hij => Finset.disjoint_coe.mpr (h.disjoint_classes hij)
  have hX : 98 * n ≤ 100 * h.X.card := by
    have hu := Set.ncard_union_le h.early (h.X : Set (Fin n))
    have hw := h.early_ncard
    have hs := h.scale
    rw [hbal, Set.ncard_coe_finset] at hu
    dsimp [OrderedScale.D] at hs
    omega
  have hclique (v : Fin n) (hv : v ∈ h.assist) (w : Fin n) (hw : w ∈ h.assist) (hne : v ≠ w) :
      G.Adj v w := ⟨hne, h.assist_independent v hv w hw⟩
  have hMsmall : 100 * h.marked.card ≤ n := by
    have hb : h.marked.card ≤ 400*s + h.slots.card := CoverForbidden.card_le H _ _ _ (by simpa only [hfin] using h.edges)
    have := h.slots_card
    have hs := h.scale
    dsimp [OrderedScale.D] at hs
    omega
  have hAssistMark : Disjoint h.assist h.marked := (CoverForbidden.outside_assist ..).symm
  obtain ⟨L⟩ := source_layout_of_total T hT A (Fintype.card (Fin n)) s
    (by simpa only [hfin] using hn) (by simpa only [hfin] using hsize) hA
    (fun i => (h.blocks i).ncard)
    (by simpa only [Host.blocks, Set.ncard_coe_finset] using h.class_mass)
    (by simpa using h.classes) (by simpa only [hfin] using OrderedScale.cover_source h.scale)
  have hSeedRoom : L.F₁.ncard + 7 + 4 * d ≤ (h.X \ h.marked).card := by
    have hF : 100 * L.F₁.ncard ≤ n := L.size₁.2.trans_eq hfin
    have hb := Finset.card_sdiff_add_card_eq_card (show h.marked ⊆ h.X from h.marked_subset)
    omega
  obtain ⟨p, spare, hp, hSpareA, hSpareCard, hpRange', hpAssist⟩ :=
    CoverStart.exists_start L hT hA G H d hcomplete hForbidden h.assist h.X h.marked
      h.assist_card h.assist_subset hAssistMark hclique hSeedRoom e he
  have hpRange : range p.map ⊆ (h.X : Set (Fin n)) \ ((h.marked : Set (Fin n)) ∪ (spare : Set (Fin n))) := by
    simpa only [Finset.coe_sdiff, Finset.coe_union] using hpRange'
  have hSpare : (spare : Set (Fin n)) ⊆ ((h.X : Set (Fin n)) \ (h.marked : Set (Fin n))) ∩ h.assist := by
    intro v hv
    exact ⟨⟨h.assist_subset (hSpareA hv), fun hm => Finset.disjoint_left.mp hAssistMark (hSpareA hv) hm⟩,
      hSpareA hv⟩
  have hBan : 100 * ((h.marked : Set (Fin n)) ∪ (spare : Set (Fin n))).ncard ≤ 2 * n := by
    have hb := Set.ncard_union_le (h.marked : Set (Fin n)) (spare : Set (Fin n))
    rw [Set.ncard_coe_finset, Set.ncard_coe_finset, hSpareCard] at hb
    omega
  have ends : LocalEnds h.blocks L G h.X :=
    CoverStep.localEnds h.blocks L hT (by simpa only [hfin] using hn)
      (by simpa only [hfin] using hnd) (by simpa only [hfin] using hnq) hcomplete
      (fun v => Erdos743.degree_eq_ncard H v ▸ hd v)
      (fun i v hv => Erdos743.degree_eq_ncard H v ▸ h.early_degree i v hv)
      (fun i v hv x hx => h.order i v hv x (h.X_subset hx)) h.coloring h.least_isolated
  have leaf : 770 * (BarePaths.leafVertices T).card ≤ n := by
    have hl : (BarePaths.leafVertices T).card ≤ n / OrderedScale.L + 2 := hleaf
    have hn' := h.nlarge
    dsimp [OrderedScale.L] at hl hn'
    omega
  obtain ⟨F, hF⟩ := run_layout (T := T) (G := G) h.blocks L hT h.X h.marked h.protectedSlots h.assist spare
    p hpRange hpAssist (by simpa only [hfin] using hn) hA
    (by simpa only [hfin, Set.ncard_coe_finset] using hX) hWX hWW hbal h.marked_subset
    h.slot_marked hSpare (by simpa only [hfin] using hBan) ends (gap L spare hSpareA hSpareCard)
    d (by simpa only [hfin] using hnd) (by simpa only [Erdos743.degree_eq_ncard,G,compl_compl] using hd)
    (by simpa only [hfin,Nat.card_eq_fintype_card] using hsize) (by simpa only [hfin] using leaf)
  exact ⟨⟨F, fun x => (hF ⟨x.val, CoverStart.orig_subset L x.property⟩).trans (hp x)⟩⟩

end Erdos743.ActualCover42

section H1Bundle_PairRemainder

/- Exact host sets for the two remainder embeddings of Section 4.7. -/

namespace Erdos743.PairRemainder

open Finset SimpleGraph
open scoped Classical

variable {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
variable {T : SimpleGraph U}

abbrev ends (D : OrderedInitial.TwoEnds T) : Finset U := D.first ∪ D.second

def firstPin (D : OrderedInitial.TwoEnds T) : ends D :=
  ⟨D.firstRoot, mem_union_left _ D.firstRoot.property⟩

def secondPin (D : OrderedInitial.TwoEnds T) : ends D :=
  ⟨D.secondRoot, mem_union_right _ D.secondRoot.property⟩

def pins (D : OrderedInitial.TwoEnds T) : Finset (ends D) := {firstPin D, secondPin D}

def occupied (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) : Finset V := univ.map f

def connectors (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) : Finset V :=
  (pins D).map f

omit [DecidableEq V] in
theorem mem_occupied (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) {v : V} :
    v ∈ occupied D f ↔ v ∈ Set.range f := by simp [occupied, Set.mem_range]

omit [DecidableEq V] in
theorem connectors_subset (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) :
    connectors D f ⊆ occupied D f := map_subset_map.mpr (subset_univ _)

omit [DecidableEq V] in
theorem connectors_card_le (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) :
    (connectors D f).card ≤ 2 := by
  rw [connectors, card_map, pins]
  exact (card_insert_le _ _).trans_eq (by simp)

theorem ends_inter_remainder (D : OrderedInitial.TwoEnds T) :
    ends D ∩ D.remainder = (pins D).image Subtype.val := by
  ext x
  simp only [ends, mem_inter, mem_union, pins, mem_image, mem_insert, mem_singleton]
  have hi₁ : x ∈ D.first ∧ x ∈ D.remainder ↔ x = D.firstRoot.val := by
    rw [← mem_inter, D.firstInter, mem_singleton]
  have hi₂ : x ∈ D.second ∧ x ∈ D.remainder ↔ x = D.secondRoot.val := by
    rw [← mem_inter, D.secondInter, mem_singleton]
  constructor
  · rintro ⟨h₁ | h₂, hr⟩
    · exact ⟨firstPin D, Or.inl rfl, (hi₁.mp ⟨h₁, hr⟩).symm⟩
    · exact ⟨secondPin D, Or.inr rfl, (hi₂.mp ⟨h₂, hr⟩).symm⟩
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact ⟨Or.inl (hi₁.mpr rfl).1, (hi₁.mpr rfl).2⟩
    · exact ⟨Or.inr (hi₂.mpr rfl).1, (hi₂.mpr rfl).2⟩

omit [DecidableEq V] in
theorem source_card_balance (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) :
    D.remainder.card + (occupied D f).card = Fintype.card U + (connectors D f).card := by
  have h := card_union_add_card_inter (ends D) D.remainder
  have hu : ends D ∪ D.remainder = univ := by
    rw [ends, union_assoc, D.cover]
  rw [hu, card_univ, ends_inter_remainder D,
    card_image_of_injective _ Subtype.val_injective] at h
  simpa [occupied, connectors, Nat.add_comm] using h.symm

section Trim

variable (W X E D B K : Finset V) (k : ℕ)

/-- Only the padding part varies. The star-side deletions are fixed, and the
end map and the remainder overlap exactly at the prescribed connectors. -/
structure Hosts where
  Xminus : Finset V
  Aminus : Finset V
  bulk_subset : Xminus ⊆ X
  exact_size : ((W \ (E ∪ D)) ∪ Xminus).card = k
  no_other_overlap : ((W \ (E ∪ D)) ∪ Xminus) ∩ E = K
  reserve_card : Aminus.card = 16
  reserve_subset : Aminus ⊆ B
  reserve_available : Aminus ⊆ Xminus
  pins_kept : K ⊆ Aminus

/-- Choose the reserve and then the late pool by interpolation between required and allowed vertices. -/
theorem trim (s l : ℕ) (hsize : (W ∪ X).card = s + l)
    (hsource : k + E.card = s + K.card) (hWX : Disjoint W X)
    (hE : E ⊆ W ∪ X) (hD : D ⊆ W) (hDE : Disjoint D E) (hDcard : D.card ≤ l)
    (hK : K ⊆ E) (hKB : K ⊆ B) (hKcard : K.card ≤ 16)
    (hB : B ⊆ X) (hBcard : 16 ≤ (B \ E).card) (hroom : E.card + 16 + l ≤ X.card) :
    Nonempty (Hosts W X E D B K k) := by
  classical
  obtain ⟨A, hKA, hAB, hAc⟩ := exists_subsuperset_card_eq (subset_union_right (s₁ := B \ E) (s₂ := K))
    hKcard (hBcard.trans (card_le_card subset_union_left))
  let W' := W \ (E ∪ D)
  let X₀ := (X \ E) ∪ K
  have hX₀ : X₀ ⊆ X := union_subset sdiff_subset (hKB.trans hB)
  have hDX : Disjoint D X := hWX.mono_left hD
  have hunion : W' ∪ X₀ = ((W ∪ X) \ (E ∪ D)) ∪ K := by
    ext v
    have hd : v ∈ D → v ∉ X := fun h => disjoint_left.mp hDX h
    simp only [W', X₀, mem_union, mem_sdiff]; tauto
  have hKdis : Disjoint ((W ∪ X) \ (E ∪ D)) K := by
    refine disjoint_left.mpr fun v hv hk => ?_
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (hK hk))
  have hED : E ∪ D ⊆ W ∪ X := union_subset hE (hD.trans subset_union_left)
  have hNat := card_sdiff_add_card_eq_card hED
  have hBase : (W' ∪ X₀).card = k + (l - D.card) := by
    rw [hunion, card_union_of_disjoint hKdis]
    rw [card_union_of_disjoint hDE.symm, hsize] at hNat
    omega
  have hdis : Disjoint W' X₀ := hWX.mono sdiff_subset hX₀
  rw [card_union_of_disjoint hdis] at hBase
  have aX : A ⊆ X₀ := hAB.trans (union_subset_union (sdiff_subset_sdiff_left E hB) Subset.rfl)
  have enough := card_le_card_sdiff_add_card (s := X) (t := E)
  have free : (X \ E).card ≤ X₀.card := card_le_card subset_union_left
  obtain ⟨Y,aY,yX,cy⟩ := exists_subsuperset_card_eq aX (n := k-W'.card) (by omega) (by omega)
  refine ⟨⟨Y,A,yX.trans hX₀,?_,?_,hAc,hAB.trans (union_subset sdiff_subset hKB),aY,hKA⟩⟩
  · rw [card_union_of_disjoint (hdis.mono_right yX),cy]; omega
  · ext v
    have lo : v ∈ K → v ∈ Y := fun h => aY (hKA h)
    have hi : v ∈ Y → v ∈ X \ E ∪ K := fun h => yX h
    have incl : v ∈ K → v ∈ E := fun h => hK h
    simp only [W', mem_inter, mem_union, mem_sdiff] at hi ⊢; tauto

end Trim

section Classes

variable {n q : ℕ}

private def rank (C : Finset (Fin n)) (v : Fin n) := (C.filter (· < v)).card

private theorem rank_index (C : Finset (Fin n)) (v : C) :
    rank C v = ((C.orderIsoOfFin rfl).symm v).val := by
  obtain ⟨i, rfl⟩ := (C.orderIsoOfFin rfl).surjective v
  rw [OrderIso.symm_apply_apply]
  exact OrderedH1.prefix_index C i

private theorem rank_unique {C : Finset (Fin n)} {v w : Fin n} (hv : v ∈ C) (hw : w ∈ C)
    (h : rank C v = rank C w) : v = w := by
  rw [rank_index C ⟨v,hv⟩, rank_index C ⟨w,hw⟩] at h
  exact congrArg Subtype.val ((C.orderIsoOfFin rfl).symm.injective (Fin.ext h))

def marked (C : Finset (Fin n)) (k : ℕ) := C.filter fun v => rank C v = k

abbrev leftClass (q : ℕ) : Fin (q+3) := ⟨q, by omega⟩
abbrev rightClass (q : ℕ) : Fin (q+3) := ⟨q+1, by omega⟩
abbrev lastClass (q : ℕ) : Fin (q+3) := ⟨q+2, by omega⟩

abbrev cls (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  OrderedGoodStep.coloredHost W c

theorem mem_cls {W : Finset (Fin n)} {c : Fin n → Fin (q+3)} {j v} :
    v ∈ cls W c j ↔ v ∈ W ∧ c v = j := mem_filter

noncomputable def evenCovered (W Wnext : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  (W \ Wnext) ∪ (cls Wnext c (lastClass q) \ marked (cls Wnext c (lastClass q)) 0)

noncomputable def oddCovered (Wnext : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  (cls Wnext c (leftClass q) \ marked (cls Wnext c (leftClass q)) 0) ∪
    (cls Wnext c (rightClass q) \ marked (cls Wnext c (rightClass q)) 0)

private def wing (odd : Bool) (q j : ℕ) : Prop :=
  if odd then q ≤ j ∧ j < q+2 else j = q+2

private def cut (odd : Bool) (q j : ℕ) : ℕ := if odd = false ∧ j < q then 1 else 0

private noncomputable def deleted (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  W.filter fun v => ((c v).val < q ∨ wing odd q (c v).val) ∧
    rank (cls W c (c v)) v = cut odd q (c v).val

private noncomputable def lane (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) (j : Fin (q+3)) :=
  (cls W c j).filter fun v => ¬ wing odd q j.val ∧
    (j.val < q → rank (cls W c j) v ≠ cut odd q j.val)

noncomputable abbrev evenDeleted := deleted (n := n) (q := q) false
noncomputable abbrev oddDeleted := deleted (n := n) (q := q) true
noncomputable abbrev evenClass := lane (n := n) (q := q) false
noncomputable abbrev oddClass := lane (n := n) (q := q) true

private theorem lane_subset (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) (j) :
    lane odd W c j ⊆ cls W c j := filter_subset ..

abbrev evenClass_subset := lane_subset (n := n) (q := q) false
abbrev oddClass_subset := lane_subset (n := n) (q := q) true

theorem evenDeleted_subset (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :
    evenDeleted W c ⊆ W := filter_subset ..

theorem oddDeleted_subset (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :
    oddDeleted W c ⊆ W := filter_subset ..

private theorem deleted_card (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3))
    (J : Finset ℕ) (hJ : ∀ j, j < q ∨ wing odd q j → j ∈ J) : (deleted odd W c).card ≤ J.card := by
  refine card_le_card_of_injOn (fun v => (c v).val) (fun v hv => hJ _ (mem_filter.mp hv).2.1) ?_
  intro v hv w hw h
  obtain hc : c w = c v := Fin.ext h.symm
  obtain ⟨hvW, _, hvR⟩ := mem_filter.mp (show v ∈ deleted odd W c from hv)
  obtain ⟨hwW, _, hwR⟩ := mem_filter.mp (show w ∈ deleted odd W c from hw)
  rw [hc] at hwR
  exact rank_unique (mem_cls.mpr ⟨hvW,rfl⟩) (mem_cls.mpr ⟨hwW,hc⟩) (hvR.trans hwR.symm)

theorem evenDeleted_card (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :
    (evenDeleted W c).card ≤ q+1 :=
  (deleted_card false W c (range q ∪ {q+2}) (by simp [wing, or_comm])).trans
    ((card_union_le ..).trans_eq (by simp))

theorem oddDeleted_card (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :
    (oddDeleted W c).card ≤ q+2 := by
  simpa using deleted_card true W c (range (q+2)) (by simp [wing]; omega)

private theorem tail_cell {W : Finset (Fin n)} {c : Fin n → Fin (q+3)} {j v} :
    v ∈ cls W c j \ marked (cls W c j) 0 ↔
      v ∈ W ∧ (c v).val = j.val ∧ rank (cls W c (c v)) v ≠ 0 := by
  simp only [marked, mem_sdiff, mem_filter, mem_cls]
  grind [Fin.ext_iff]

private theorem covered_cell (odd : Bool) (W Wnext : Finset (Fin n)) (c : Fin n → Fin (q+3)) (v : Fin n) :
    v ∈ (if odd then oddCovered Wnext c else evenCovered W Wnext c) ↔
      (odd = false ∧ v ∈ W ∧ v ∉ Wnext) ∨
        (v ∈ Wnext ∧ wing odd q (c v).val ∧ v ∉ deleted odd Wnext c) := by
  cases odd <;> simp only [Bool.false_eq_true, if_false, if_true, false_and, false_or, true_and,
    evenCovered, oddCovered, mem_union, tail_cell, deleted, mem_filter, wing, cut,
    leftClass, rightClass, lastClass, Bool.true_eq_false]
  all_goals (try simp only [mem_sdiff]) <;> (try split_ifs) <;> grind only

private theorem deleted_disjoint (odd : Bool) (W Wnext : Finset (Fin n)) (c : Fin n → Fin (q+3)) :
    Disjoint (deleted odd Wnext c) (if odd then oddCovered Wnext c else evenCovered W Wnext c) := by
  refine disjoint_left.mpr fun v hd hc => ?_
  rcases (covered_cell odd W Wnext c v).mp hc with h | h
  · exact h.2.2 ((mem_filter.mp hd).1)
  · exact h.2.2 hd

abbrev evenDeleted_disjoint := deleted_disjoint (n := n) (q := q) false
abbrev oddDeleted_disjoint (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  deleted_disjoint true W W c

private theorem lane_cell (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) (v : Fin n) :
    v ∈ univ.biUnion (lane odd W c) ↔ v ∈ W ∧ ¬ wing odd q (c v).val ∧ v ∉ deleted odd W c := by
  simp only [lane, deleted, mem_biUnion, mem_univ, true_and, mem_filter, mem_cls]
  grind only

private theorem classes_cover (odd : Bool) (W Wnext E : Finset (Fin n)) (c : Fin n → Fin (q+3))
    (hs : Wnext ⊆ W)
    (he : E ∩ (if odd then Wnext else W) = (if odd then oddCovered Wnext c else evenCovered W Wnext c)) :
    univ.biUnion (lane odd Wnext c) = (if odd then Wnext else W) \ (E ∪ deleted odd Wnext c) := by
  ext v
  have h := (covered_cell odd W Wnext c v).symm.trans ((Finset.ext_iff.mp he v).symm)
  have hw := @hs v
  rw [lane_cell]
  cases odd <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    mem_inter, mem_sdiff, mem_union] at h ⊢ <;> grind only

abbrev evenClasses_cover := classes_cover (n := n) (q := q) false
abbrev oddClasses_cover (W E : Finset (Fin n)) (c : Fin n → Fin (q+3)) :=
  classes_cover true W W E c Subset.rfl

/-- The existing rank cells already identify which hosts can occur in either piece. -/
theorem evenCovered_allowed {W Wnext : Finset (Fin n)} {c : Fin n → Fin (q+3)}
    (hnext : Wnext ⊆ W) : evenCovered W Wnext c ⊆ W \ evenDeleted Wnext c :=
  subset_sdiff.mpr ⟨union_subset sdiff_subset
    (sdiff_subset.trans fun _ hv => hnext (mem_cls.mp hv).1),
    (evenDeleted_disjoint W Wnext c).symm⟩

theorem oddCovered_allowed {Wnext : Finset (Fin n)} {c : Fin n → Fin (q+3)} :
    oddCovered Wnext c ⊆ Wnext \ oddDeleted Wnext c :=
  subset_sdiff.mpr ⟨union_subset (sdiff_subset.trans fun _ hv => (mem_cls.mp hv).1)
    (sdiff_subset.trans fun _ hv => (mem_cls.mp hv).1), (oddDeleted_disjoint Wnext c).symm⟩

theorem prepare {s : ℕ} (fit : 20*s ≤ n) (i : Fin s)
    (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    {W X covered deleted : Finset (Fin n)} (l : ℕ)
    (hWX : Disjoint W X) (hsize : (W ∪ X).card = Fintype.card U + l)
    (hImage : occupied D f ⊆ covered ∪ X) (hCover : covered ⊆ occupied D f)
    (allowed : covered ⊆ W \ deleted) (hdelW : deleted ⊆ W) (hdc : deleted.card ≤ l)
    (hA : OrderedLayout.slots n s i ⊆ X) (hK : connectors D f ⊆ OrderedLayout.slots n s i)
    (used : (OrderedLayout.slots n s i ∩ occupied D f).card ≤ 4)
    (hroom : (occupied D f).card + 16 + l ≤ X.card) :
    Nonempty (Hosts W X (occupied D f) deleted (OrderedLayout.slots n s i) (connectors D f) D.remainder.card) ∧
    occupied D f ∩ W = covered := by
  have hCovW := allowed.trans sdiff_subset
  have hE : occupied D f ∩ W = covered := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨he, hw⟩ := mem_inter.mp hv
      exact (mem_union.mp (hImage he)).resolve_right (disjoint_left.mp hWX hw)
    · intro v hv
      exact mem_inter.mpr ⟨hCover hv,hCovW hv⟩
  have hd : Disjoint deleted (occupied D f) :=
    disjoint_left.mpr fun v hv he => (mem_sdiff.mp (allowed (hE ▸ mem_inter.mpr ⟨he,hdelW hv⟩))).2 hv
  have count := card_sdiff_add_card_inter (OrderedLayout.slots n s i) (occupied D f)
  rw [OrderedLayout.slots_card fit] at count
  exact ⟨trim _ _ _ _ _ _ _ _ l hsize (source_card_balance D f) hWX
    (hImage.trans (union_subset_union hCovW Subset.rfl)) hdelW hd hdc
    (connectors_subset D f) hK ((connectors_card_le D f).trans (by decide)) hA (by omega) hroom, hE⟩

end Classes

section Edges

def firstInto (D : OrderedInitial.TwoEnds T) : D.first ↪ ends D :=
  ⟨fun x => ⟨x.val, mem_union_left _ x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ends D => x.val) h)⟩

def secondInto (D : OrderedInitial.TwoEnds T) : D.second ↪ ends D :=
  ⟨fun x => ⟨x.val, mem_union_right _ x.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun x : ends D => x.val) h)⟩

/-- The already embedded edges are the union of the two actual end copies.
In particular, a source edge between distinct pins is not inserted here. -/
def endGraph (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) : SimpleGraph V :=
  (T.induce (D.first : Set U)).map ((firstInto D).trans f) ⊔
    (T.induce (D.second : Set U)).map ((secondInto D).trans f)

omit [DecidableEq V] in
theorem endGraph_supported (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V)
    {x y : V} (h : (endGraph D f).Adj x y) : x ∈ occupied D f ∧ y ∈ occupied D f := by
  rcases (sup_adj _ _ _ _).mp h with h₁ | h₂
  · obtain ⟨u, v, _, rfl, rfl⟩ := (map_adj _ _ _ _).mp h₁
    exact ⟨(mem_occupied D f).mpr ⟨firstInto D u, rfl⟩,
      (mem_occupied D f).mpr ⟨firstInto D v, rfl⟩⟩
  · obtain ⟨u, v, _, rfl, rfl⟩ := (map_adj _ _ _ _).mp h₂
    exact ⟨(mem_occupied D f).mpr ⟨secondInto D u, rfl⟩,
      (mem_occupied D f).mpr ⟨secondInto D v, rfl⟩⟩

omit [DecidableEq V] in
theorem endGraph_pins_independent (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V)
    {x y : V} (hx : x ∈ connectors D f) (hy : y ∈ connectors D f) :
    ¬ (endGraph D f).Adj x y := by
  have hrem {u : ends D} (hu : f u ∈ connectors D f) : u.val ∈ D.remainder := by
    have hm : u ∈ pins D := (mem_map' f).mp hu
    have hi : u.val ∈ ends D ∩ D.remainder :=
      ends_inter_remainder D ▸ mem_image_of_mem Subtype.val hm
    exact (mem_inter.mp hi).2
  intro h
  rcases (sup_adj _ _ _ _).mp h with h₁ | h₂
  · obtain ⟨u, v, hedge, rfl, rfl⟩ := (map_adj _ _ _ _).mp h₁
    have hu : u.val ∈ D.first ∩ D.remainder := mem_inter.mpr ⟨u.property, hrem hx⟩
    have hv : v.val ∈ D.first ∩ D.remainder := mem_inter.mpr ⟨v.property, hrem hy⟩
    rw [D.firstInter] at hu hv
    exact hedge.ne (Subtype.ext ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))
  · obtain ⟨u, v, hedge, rfl, rfl⟩ := (map_adj _ _ _ _).mp h₂
    have hu : u.val ∈ D.second ∩ D.remainder := mem_inter.mpr ⟨u.property, hrem hx⟩
    have hv : v.val ∈ D.second ∩ D.remainder := mem_inter.mpr ⟨v.property, hrem hy⟩
    rw [D.secondInter] at hu hv
    exact hedge.ne (Subtype.ext ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm))

/-- The reserve is independent and has no occupied edges to the retained centers. -/
def ReserveSafe (H : SimpleGraph V) (W A : Finset V) : Prop :=
  ∀ a ∈ A, ∀ x, x ∈ W ∨ x ∈ A → ¬ H.Adj a x

omit [DecidableEq V] in
theorem ReserveSafe.mono {H : SimpleGraph V} {W A W' A' : Finset V}
    (h : ReserveSafe H W A) (hw : W' ⊆ W) (ha : A' ⊆ A) : ReserveSafe H W' A' :=
  fun _ ha' x hx => h _ (ha ha') x (hx.imp (fun hw' => hw hw') (fun ha' => ha ha'))

omit [DecidableEq V] in
theorem ReserveSafe.sup {G H : SimpleGraph V} {W A : Finset V}
    (hG : ReserveSafe G W A) (hH : ReserveSafe H W A) : ReserveSafe (G ⊔ H) W A :=
  fun a ha x hx h => ((sup_adj _ _ _ _).mp h).elim (hG a ha x hx) (hH a ha x hx)

theorem own_ends_safe (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V)
    {W X deleted B : Finset V}
    (p : Hosts W X (occupied D f) deleted B (connectors D f) D.remainder.card) :
    ReserveSafe (endGraph D f) (W \ (occupied D f ∪ deleted)) p.Aminus := by
  intro a ha x hx e
  have hEnds := endGraph_supported D f e
  have hPin {x : V} (hxA : x ∈ p.Aminus) (hxE : x ∈ occupied D f) : x ∈ connectors D f := by
    rw [← p.no_other_overlap]
    exact mem_inter.mpr ⟨mem_union_right _ (p.reserve_available hxA), hxE⟩
  rcases hx with hx | hx
  · exact (mem_sdiff.mp hx).2 (mem_union_left _ hEnds.2)
  · exact endGraph_pins_independent D f (hPin ha hEnds.1) (hPin hx hEnds.2) e

theorem remainder_c1 (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V)
    {W X deleted B R : Finset V} (p : Hosts W X (occupied D f) deleted B (connectors D f) D.remainder.card)
    {H other : SimpleGraph V} (assist : p.Aminus ⊆ R)
    (old : ReserveSafe H (W \ (occupied D f ∪ deleted)) R)
    (extra : ReserveSafe other (W \ (occupied D f ∪ deleted)) R) :
    ReserveSafe ((H ⊔ endGraph D f) ⊔ other) (W \ (occupied D f ∪ deleted)) p.Aminus :=
  ((old.mono Subset.rfl assist).sup (own_ends_safe D f p)).sup (extra.mono Subset.rfl assist)

omit [DecidableEq V] in
theorem endGraph_le_map (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V) :
    endGraph D f ≤ (T.induce (ends D : Set U)).map f := by
  intro u v h
  rcases (sup_adj _ _ _ _).mp h with h | h
  · obtain ⟨x, y, e, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
    exact (map_adj _ _ _ _).mpr ⟨firstInto D x, firstInto D y, e, rfl, rfl⟩
  · obtain ⟨x, y, e, rfl, rfl⟩ := (map_adj _ _ _ _).mp h
    exact (map_adj _ _ _ _).mpr ⟨secondInto D x, secondInto D y, e, rfl, rfl⟩

omit [DecidableEq V] in
theorem endGraph_colorable (D : OrderedInitial.TwoEnds T) (f : ends D ↪ V)
    (hT : T.IsTree) : (endGraph D f).Colorable 2 := by
  have hc : (T.induce (ends D : Set U)).Colorable 2 :=
    hT.colorable_two.of_hom ⟨Subtype.val, fun h => h⟩
  exact (hc.map f).of_hom (Hom.ofLE (endGraph_le_map D f))

section ClassEdges

variable {n q : ℕ}

private theorem earlier_rank {C : Finset (Fin n)} {v : Fin n} {k : ℕ}
    (hv : v ∈ C) (hk : k ≤ rank C v) : ∃ w ∈ C, w ≤ v ∧ rank C w = k := by
  let i := (C.orderIsoOfFin rfl).symm ⟨v, hv⟩
  have hi : k ≤ i.val := hk.trans_eq (rank_index C ⟨v, hv⟩)
  let a : Fin C.card := ⟨k, hi.trans_lt i.isLt⟩
  have ha : C.orderEmbOfFin rfl i = v := congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩)
  exact ⟨_, orderEmbOfFin_mem .., ha ▸ (C.orderEmbOfFin rfl).monotone (show a ≤ i from hi),
    OrderedH1.prefix_index C a⟩

private theorem first_other (odd : Bool) (W : Finset (Fin n)) (c : Fin n → Fin (q+3))
    (j : Fin (q+3)) {v : Fin n} (hv : v ∈ lane odd W c j)
    (hmin : ∀ w ∈ lane odd W c j, v ≤ w) : v ∈ deleted (!odd) W c := by
  obtain ⟨hC, hwing, hskip⟩ := mem_filter.mp hv
  have hj := j.isLt
  let a := cut (!odd) q j.val
  have room : a ≤ rank (cls W c j) v := by
    cases odd <;> simp [a, cut] at hskip ⊢
    split_ifs <;> omega
  obtain ⟨w, hwC, hw, hr⟩ := earlier_rank hC room
  have keep : j.val < q → rank (cls W c j) w ≠ cut odd q j.val := by
    rw [hr]
    cases odd <;> simp [a, cut]
  obtain rfl := le_antisymm (hmin w (mem_filter.mpr ⟨hwC, hwing, keep⟩)) hw
  obtain ⟨hW, hc⟩ := mem_cls.mp hwC
  refine mem_filter.mpr ⟨hW, ?_⟩
  rw [hc]
  exact ⟨by cases odd <;> simp [wing] at hwing ⊢ <;> omega, hr⟩

abbrev even_first_deleted_odd := first_other (n := n) (q := q) false
abbrev odd_first_deleted_even := first_other (n := n) (q := q) true

/-- The C2 requirement on a particular class: a proper two-coloring and
isolation of the first vertex, if the class is nonempty. -/
structure ClassReady (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop where
  colorable : (G.induce (C : Set (Fin n))).Colorable 2
  first_isolated : ∀ v ∈ C, (∀ w ∈ C, v ≤ w) → ∀ w ∈ C, ¬ G.Adj v w

private theorem class_colorable {G H : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    (hc : H.Colorable 2) (hsub : ∀ v ∈ C, ∀ w ∈ C, G.Adj v w → H.Adj v w) :
    (G.induce (C : Set (Fin n))).Colorable 2 := by
  obtain ⟨g⟩ := hc
  exact ⟨⟨fun v => g v.val, fun {v w} h => g.valid (hsub _ v.property _ w.property h)⟩⟩

/-- Old edges and the current ends are absent within each retained class.
The remaining graph is bipartite and avoids the first point of each class. -/
theorem classes_ready (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (H B : SimpleGraph (Fin n)) {Wnext part deleted special used : Finset (Fin n)}
    (c : Fin n → Fin (q+3)) {C : Fin (q+3) → Finset (Fin n)}
    (hcolor : ∀ v ∈ Wnext, ∀ w ∈ Wnext, H.Adj v w → c v ≠ c w)
    (hclass : ∀ j, C j ⊆ cls Wnext c j)
    (pool : univ.biUnion C = part \ (occupied D f ∪ deleted))
    (bipartite : B.Colorable 2) (support : ∀ ⦃v w⦄, B.Adj v w → v ∈ used)
    (avoid : Disjoint special used)
    (first : ∀ j v, v ∈ C j → (∀ w ∈ C j, v ≤ w) → v ∈ special) :
    ∀ j, ClassReady ((H ⊔ endGraph D f) ⊔ B) (C j) := by
  intro j
  have onlyOther {v w : Fin n} (hv : v ∈ C j) (hw : w ∈ C j)
      (h : ((H ⊔ endGraph D f) ⊔ B).Adj v w) : B.Adj v w := by
    rw [sup_adj, sup_adj] at h
    rcases h with (h | h) | h
    · exact (OrderedGoodStep.coloredHost_independent H Wnext c hcolor j v (hclass j hv) w (hclass j hw) h).elim
    · have hm := mem_sdiff.mp (pool ▸ mem_biUnion.mpr ⟨j, mem_univ _, hv⟩)
      exact (hm.2 (mem_union_left _ (endGraph_supported D f h).1)).elim
    · exact h
  refine ⟨class_colorable bipartite (fun _ hv _ hw => onlyOther hv hw), ?_⟩
  intro v hv hmin w hw h
  exact Finset.disjoint_left.mp avoid (first j v hv hmin) (support (onlyOther hv hw h))

end ClassEdges

end Edges

section Layout

open OrderedLayout

variable {n r q : ℕ}

end Layout

end Erdos743.PairRemainder

end H1Bundle_PairRemainder

/- Glue the two end injections and the remainder injection of JM §4.7. -/

namespace Erdos743.PairGlue

open SimpleGraph OrderedInitial Largest743.OrderedStage
open scoped Classical

variable {k n : ℕ} {T : SimpleGraph (Fin k)}

/-- The first end's connector viewed in the remainder. -/
def firstConnector (D : TwoEnds T) : D.remainder :=
  ⟨D.firstRoot.val, (Finset.mem_inter.mp (D.firstInter ▸ Finset.mem_singleton_self _)).2⟩

/-- The second end's connector viewed in the remainder. -/
def secondConnector (D : TwoEnds T) : D.remainder :=
  ⟨D.secondRoot.val, (Finset.mem_inter.mp (D.secondInter ▸ Finset.mem_singleton_self _)).2⟩

structure Maps (D : TwoEnds T) where
  embed : Fin k ↪ Fin n

variable {D : TwoEnds T} (p : Maps (n := n) D)

def Maps.first := (Function.Embedding.subtype (· ∈ D.first)).trans p.embed
def Maps.second := (Function.Embedding.subtype (· ∈ D.second)).trans p.embed
def Maps.remainder := (Function.Embedding.subtype (· ∈ D.remainder)).trans p.embed

theorem Maps.crossEnds (a : D.first) (b : D.second) (he : p.first a = p.second b) : a.val = b.val := p.embed.injective he
theorem Maps.crossFirst (a : D.first) (r : D.remainder) (he : p.first a = p.remainder r) : a.val = r.val := p.embed.injective he

open PairRemainder in
theorem join (f : ends D ↪ Fin n) (r : D.remainder ↪ Fin n)
    (h₁ : f (firstPin D) = r (firstConnector D)) (h₂ : f (secondPin D) = r (secondConnector D))
    (overlap : Set.range f ∩ Set.range r ⊆ {f (firstPin D), f (secondPin D)}) :
    ∃ p : Maps (n := n) D, p.remainder = r ∧ p.first = (firstInto D).trans f ∧ p.second = (secondInto D).trans f := by
  have cover (x : Fin k) : x ∈ ends D ∨ x ∈ D.remainder := by
    apply Finset.mem_union.mp
    rw [ends, Finset.union_assoc, D.cover]; exact Finset.mem_univ _
  apply Exists.elim (glueVertexAssignments (ends D) D.remainder cover f r ?_ ?_)
  · rintro g ⟨hg,hr⟩
    refine ⟨⟨g⟩, DFunLike.ext _ _ (fun x => hr x.val x.property), ?_, ?_⟩
    · exact DFunLike.ext _ _ fun x => hg x.val (firstInto D x).property
    · exact DFunLike.ext _ _ fun x => hg x.val (secondInto D x).property
  · intro a b eq
    have hi : a.val ∈ (pins D).image Subtype.val := by
      rw [← ends_inter_remainder]; exact Finset.mem_inter.mpr ⟨a.property, eq ▸ b.property⟩
    obtain ⟨pin,hp,he⟩ := Finset.mem_image.mp hi
    have eq' : pin = a := Subtype.ext he
    subst a
    rcases (show pin = firstPin D ∨ pin = secondPin D by simpa [pins] using hp) with rfl | rfl
    · exact h₁.trans (congrArg r (Subtype.ext eq))
    · exact h₂.trans (congrArg r (Subtype.ext eq))
  · intro a b eq
    rcases (Set.mem_insert_iff.mp (overlap ⟨⟨a,rfl⟩,⟨b,eq.symm⟩⟩)) with h | h
    · exact (congrArg Subtype.val (f.injective h)).trans (congrArg Subtype.val (r.injective (h₁.symm.trans (h.symm.trans eq))))
    · exact (congrArg Subtype.val (f.injective h)).trans (congrArg Subtype.val (r.injective (h₂.symm.trans (h.symm.trans eq))))

noncomputable def Maps.glued : TreeAssignment (n := n) k T :=
  ⟨Finset.univ.image p.embed, p.embed, T.map p.embed, rfl, rfl⟩

@[simp] theorem Maps.glued_first (a : D.first) : p.glued.embed a.val = p.first a := rfl
@[simp] theorem Maps.glued_second (b : D.second) : p.glued.embed b.val = p.second b := rfl
@[simp] theorem Maps.glued_remainder (r : D.remainder) : p.glued.embed r.val = p.remainder r := rfl

def Maps.firstGraph : SimpleGraph (Fin n) := (T.induce (D.first : Set _)).map p.first

def Maps.secondGraph : SimpleGraph (Fin n) := (T.induce (D.second : Set _)).map p.second

def Maps.remainderGraph : SimpleGraph (Fin n) := (T.induce (D.remainder : Set _)).map p.remainder

/-- Exact edge union, from the source edge cover and the actual glued map. -/
theorem Maps.mapped_eq : p.glued.mapped = p.firstGraph ⊔ p.secondGraph ⊔ p.remainderGraph := by
  rw [p.glued.mapped_eq]
  ext u v
  simp only [Maps.firstGraph, Maps.secondGraph, Maps.remainderGraph, sup_adj, map_adj]
  constructor
  · rintro ⟨a,b,e,rfl,rfl⟩
    rcases D.edgeCover e with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inl (Or.inl ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩)
    · exact Or.inl (Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩)
    · exact Or.inr ⟨⟨a,ha⟩,⟨b,hb⟩,e,rfl,rfl⟩
  · rintro ((⟨a,b,e,rfl,rfl⟩ | ⟨a,b,e,rfl,rfl⟩) | ⟨a,b,e,rfl,rfl⟩) <;>
      exact ⟨a.val,b.val,e,rfl,rfl⟩

theorem Maps.mapped_eq_ends (f : PairRemainder.ends D ↪ Fin n)
    (h₁ : p.first = (PairRemainder.firstInto D).trans f)
    (h₂ : p.second = (PairRemainder.secondInto D).trans f) :
    p.glued.mapped = PairRemainder.endGraph D f ⊔ p.remainderGraph := by
  simp only [p.mapped_eq, PairRemainder.endGraph, Maps.firstGraph, Maps.secondGraph, h₁, h₂]

/-- The exact image as a union of target pieces, including the connectors. -/
theorem Maps.image_eq : (p.glued.image : Set (Fin n)) =
    Set.range p.first ∪ Set.range p.second ∪ Set.range p.remainder := by
  have part (S : Finset (Fin k)) :
      Set.range ((Function.Embedding.subtype (· ∈ S)).trans p.embed) = p.embed '' (S : Set _) := by
    rw [Function.Embedding.coe_trans, Set.range_comp]
    change p.embed '' Set.range (Subtype.val : S → Fin k) = _
    apply congrArg (Set.image p.embed)
    ext x
    exact ⟨fun ⟨u,h⟩ => h ▸ u.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  simp only [Maps.first, Maps.second, Maps.remainder, part, ← Set.image_union,
    ← Finset.coe_union, Finset.union_assoc, D.cover, Finset.coe_univ, Set.image_univ]
  ext x
  simp [Maps.glued, Set.mem_range]

end Erdos743.PairGlue

/- Degree, edge-count and source budgets for the two remainder calls in Section 4.7. -/

namespace Erdos743.PairC3

open Finset SimpleGraph OrderedGoodStep HostDegreeBudget PairRemainder
open Largest743.OrderedStage (rightDegree rightDegree_sup_add rightDegree_mono rightDegree_eq_zero)
open scoped Classical BigOperators

variable {n s q d : ℕ}

/-- The old forbidden graph's bounds, including the fixed seed forest once. -/
structure Old (H : SimpleGraph (Fin n)) (X Wnext : Finset (Fin n)) (q s : ℕ) : Prop where
  cross : ∀ v, crossDegree H X v ≤ n/100+2*(q+1)
  edges : H.edgeFinset.card ≤ (q+1)*n+4*s
  right : ∀ v ∈ Wnext, rightDegree H v ≤ q+2

/-- C3 and the two global host hypotheses of the remainder lemma. -/
structure Ready (H : SimpleGraph (Fin n)) (s : ℕ) (Wminus : Finset (Fin n)) : Prop where
  degree : ∀ v, H.degree v ≤ n/50
  edges : H.edgeFinset.card ≤ s*n
  early : ∀ v ∈ Wminus, H.degree v ≤ 2*s

private theorem degree_from_f6 (H : SimpleGraph (Fin n)) (W X : Finset (Fin n))
    (hWX : W ∪ X = univ) (hW : W.card ≤ s) (fit : OrderedScale.D*s ≤ n)
    (hn : 2*OrderedScale.L ≤ n) (hd : d ≤ n/OrderedScale.L+2)
    (hcross : ∀ v, crossDegree H X v ≤ n/100+2*s+3*d) :
    ∀ v, H.degree v ≤ n/50 := by
  intro v
  have hb := degree_le_cross_add H W X hWX v
  have hC := hcross v
  have hdiv : (n/OrderedScale.L)*OrderedScale.L ≤ n := Nat.div_mul_le_self _ _
  dsimp [OrderedScale.D] at fit
  dsimp [OrderedScale.L] at hn hd hdiv
  omega

private theorem early_from_right (H : SimpleGraph (Fin n)) (W X Wminus : Finset (Fin n))
    (hWX : W ∪ X = univ) (hW : W.card ≤ s) (hw : Wminus ⊆ W)
    (hbefore : ∀ w ∈ W, ∀ x ∈ X, w < x)
    (hright : ∀ w ∈ Wminus, rightDegree H w ≤ s) :
    ∀ w ∈ Wminus, H.degree w ≤ 2*s := by
  intro w hw'
  have hc := degree_le_cross_add H W X hWX w
  have hR := (cross_le_right H X w (hbefore w (hw hw'))).trans (hright w hw')
  omega

private theorem edge_ncard_sup_le {V : Type*} [Finite V] (G H : SimpleGraph V) :
    (G ⊔ H).edgeSet.ncard ≤ G.edgeSet.ncard + H.edgeSet.ncard := by
  rw [edgeSet_sup]
  exact Set.ncard_union_le _ _

theorem edge_card_finite_sup_le {I V : Type*} [Fintype V]
    (P : Finset I) (F : I → SimpleGraph V) (m : ℕ)
    (hF : ∀ i ∈ P, (F i).edgeFinset.card ≤ m) :
    (P.sup F).edgeFinset.card ≤ P.card*m := by
  classical
  simp only [edge_card_eq_ncard] at hF ⊢
  induction P using Finset.induction_on with
  | empty => simp
  | insert i P hi ih =>
    rw [sup_insert, card_insert_of_notMem hi, Nat.add_mul]
    have h₁ := hF i (mem_insert_self _ _)
    have h₂ := ih (fun j hj => hF j (mem_insert_of_mem hj))
    exact (edge_ncard_sup_le (F i) (P.sup F)).trans (by omega)

/-- An acyclic seed forest is charged only for the vertices it actually uses. -/
theorem forest_edge_card_le_used {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (B : Finset V) (hB : G.support ⊆ (B : Set V)) :
    G.edgeFinset.card ≤ B.card := by
  classical
  let i : Fintype (↥(B : Set V)) := inferInstanceAs (Fintype (↥B))
  have h := @forest_edge_card_le (↥(B : Set V)) i (G.induce (B : Set V)) (hG.induce _)
  have hs := card_edgeFinset_induce_of_support_subset hB
  simp only [edge_card_eq_ncard] at h hs ⊢
  rw [← hs]
  exact h.trans (Fintype.card_coe B).le

section Source

variable {U : Type*} [Fintype U] [DecidableEq U]
variable {T : SimpleGraph U}

theorem end_edge_card (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n) :
    (endGraph D f).edgeFinset.card ≤ D.first.card + D.second.card := by
  have h₁ := mapped_tree_edge_card_le _ D.firstTree ((firstInto D).trans f) _
    (Fintype.card_coe D.first).le
  have h₂ := mapped_tree_edge_card_le _ D.secondTree ((secondInto D).trans f) _
    (Fintype.card_coe D.second).le
  simp only [edge_card_eq_ncard] at h₁ h₂ ⊢
  exact (edge_ncard_sup_le _ _).trans (Nat.add_le_add h₁ h₂)

omit [DecidableEq U] in
private theorem induce_degree_le (C : Finset U) (u : C) :
    (T.induce (C : Set U)).degree u ≤ T.degree u.val := by
  let e : C ↪ U := Function.Embedding.subtype _
  have h := degree_at_image (T.induce (C : Set U)) e u
  simp only [degree_eq_ncard] at h ⊢
  rw [← h]
  exact Set.ncard_le_ncard (neighborSet_mono (T.spanningCoe_induce_le (C : Set U)) u.val)

/-- Both ends together are still a subgraph of the original tree on their
union of source labels; at a shared connector we do not count it twice. -/
theorem end_degree_le (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (hdeg : ∀ u, T.degree u ≤ d) : ∀ v, (endGraph D f).degree v ≤ d := by
  have hsub := endGraph_le_map D f
  intro v
  have h := mapped_degree_le (T.induce (ends D : Set U)) f d
    (fun u => (induce_degree_le (T := T) (ends D) u).trans (hdeg u.val)) v
  simp only [degree_eq_ncard] at h ⊢
  exact (Set.ncard_le_ncard (neighborSet_mono hsub v)).trans h

/-- The source remainder has the size and leaf bound expected by Lemma 4.2. -/
theorem remainder_source [DecidableRel T.Adj] (D : OrderedInitial.TwoEnds T)
    (f : ends D ↪ Fin n) (hT : T.IsTree) (hL : (BarePaths.leafVertices T).card ≤ d)
    (hs : 0 < s) (fit : OrderedScale.D*s ≤ n) (hn : 2*OrderedScale.L ≤ n)
    (hlo : n ≤ Fintype.card U + 2*s) (hhi : Fintype.card U ≤ n)
    (h₁ : D.first.card ≤ 4*s+2) (h₂ : D.second.card ≤ 4*s) :
    99*n ≤ 100*Nat.card D.remainder ∧ Nat.card D.remainder ≤ n ∧
    ∀ [DecidableRel (T.induce (D.remainder : Set U)).Adj],
      (BarePaths.leafVertices (T.induce (D.remainder : Set U))).card ≤ d := by
  have hcount : (occupied D f).card ≤ D.first.card + D.second.card := by
    simpa [occupied] using (card_union_le D.first D.second)
  have hbal := source_card_balance D f
  have hsize := OrderedScale.end_order fit hlo h₁ h₂
    (show Fintype.card U ≤ D.remainder.card + D.first.card + D.second.card by omega) hs
  have hmax : D.remainder.card ≤ Fintype.card U := by simpa using card_le_card (subset_univ D.remainder)
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨hsize, hmax.trans hhi, ?_⟩
  intro inst
  exact (HostDegreeBudget.subtree_leaves hT (D.remainder : Set U) D.remainderTree).trans hL

/-- Both odd ends, each with parameter `2*s`, contribute at most `8*s`
edges when adjacent to the already-used graph. -/
theorem odd_end_sizes {D : OrderedInitial.TwoEnds T} (size : D.Fits (2*s) (2*s)) :
    D.first.card ≤ 4*s ∧ D.second.card ≤ 4*s := by
  have := size.first.2
  have := size.second.2
  omega

theorem source_degree {U : Type*} [Fintype U] (G : SimpleGraph U)
    (hT : G.IsTree) (hsize : 1 < Fintype.card U)
    (hL : (BarePaths.leafVertices G).card ≤ d) : ∀ u, G.degree u ≤ d := by
  let : Nontrivial U := Fintype.one_lt_card_iff_nontrivial.mp hsize
  exact fun u => (source_degree_le_leaves G hT u).trans hL

end Source

theorem ranked_kind_bounds {r : ℕ} (S : Finset (Fin r)) (hr : r = 2*s)
    (i : Fin (univ \ S).card) :
    n ≤ InitialRanked.kind n S i + 2*s ∧ InitialRanked.kind n S i ≤ n := by
  have h := (OrderedH1.pathRank S i).isLt
  dsimp [InitialRanked.kind]
  omega

theorem future_subset_left {r : ℕ} (S : Finset (Fin r)) (i : Fin (univ \ S).card) :
    OrderedLayout.future n S i ⊆ OrderedLayout.band n 0 S.card := by
  intro v hv
  exact OrderedLayout.mem_band.mpr ⟨Nat.zero_le _, (OrderedLayout.mem_band.mp hv).2⟩

private theorem right_three (A B C : SimpleGraph (Fin n)) (v : Fin n) :
    rightDegree ((A ⊔ B) ⊔ C) v ≤ rightDegree A v + rightDegree B v + rightDegree C v :=
  (rightDegree_sup_add _ _ _).trans (Nat.add_le_add_right (rightDegree_sup_add _ _ _) _)

private theorem cross_three (A B C : SimpleGraph (Fin n)) (X : Finset (Fin n)) (v : Fin n) :
    crossDegree ((A ⊔ B) ⊔ C) X v ≤ crossDegree A X v + B.degree v + C.degree v :=
  (crossDegree_sup_add _ _ _ _).trans
    (Nat.add_le_add ((crossDegree_sup_add _ _ _ _).trans
      (Nat.add_le_add_left (crossDegree_le_degree _ _ _) _)) (crossDegree_le_degree _ _ _))

section Pair

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
variable {T : SimpleGraph U} {T' : SimpleGraph V}

set_option maxHeartbeats 1000000 in
/-- G4/H4 already bound the right degree at the targets covered by a small
end. On the other retained vertices the occupied end graph has no edges. -/
theorem end_right_on_left (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (W X covered : Finset (Fin n)) (hWX : Disjoint W X)
    (hImage : occupied D f ⊆ covered ∪ X)
    (hright : ∀ v ∈ covered, rightDegree (endGraph D f) v ≤ 1) :
    ∀ v ∈ W, rightDegree (endGraph D f) v ≤ 1 := by
  intro v hv
  by_cases he : v ∈ occupied D f
  · have hvX : v ∉ X := (Finset.disjoint_left.mp hWX) hv
    exact hright v ((mem_union.mp (hImage he)).resolve_right hvX)
  · have h0 : rightDegree (endGraph D f) v = 0 :=
      rightDegree_eq_zero (G := endGraph D f) fun _ h => he (endGraph_supported D f h).1
    omega

theorem end_right_off (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    {v : Fin n} (hv : v ∉ occupied D f) : rightDegree (endGraph D f) v = 0 :=
  rightDegree_eq_zero fun _ h => hv (endGraph_supported D f h).1

/-- Charge only the second end when the first is already in the occupied graph. -/
theorem seeded_charge (H : SimpleGraph (Fin n)) (D : OrderedInitial.TwoEnds T)
    (f : ends D ↪ Fin n)
    (seed : (T.induce (D.first : Set U)).map ((firstInto D).trans f) ≤ H) :
    (H ⊔ endGraph D f).edgeSet.ncard ≤ H.edgeSet.ncard + D.second.card := by
  let B := (T.induce (D.second : Set U)).map ((secondInto D).trans f)
  change (H ⊔ (_ ⊔ B)).edgeSet.ncard ≤ _
  rw [← sup_assoc, sup_eq_left.mpr seed]
  have hB := mapped_tree_edge_card_le _ D.secondTree ((secondInto D).trans f) _
    (Fintype.card_coe D.second).le
  simp only [edge_card_eq_ncard] at hB
  exact (edge_ncard_sup_le H B).trans (Nat.add_le_add_left hB _)

theorem end_charge (H : SimpleGraph (Fin n)) (D : OrderedInitial.TwoEnds T)
    (f : ends D ↪ Fin n) :
    (H ⊔ endGraph D f).edgeSet.ncard ≤ H.edgeSet.ncard + (D.first.card + D.second.card) :=
  (edge_ncard_sup_le _ _).trans
    (Nat.add_le_add_left (edge_card_eq_ncard (endGraph D f) ▸ end_edge_card D f) _)

/-- Both remainder hosts have the same degree budgets. Their only different
edge charges are for the current ends and the other already embedded graph. -/
theorem remainder_ready (H B : SimpleGraph (Fin n)) {W X Wnext Q part deleted : Finset (Fin n)}
    (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (full : W ∪ X = univ) (mass : W.card ≤ s) (next : Wnext ⊆ W)
    (before : ∀ w ∈ W, ∀ x ∈ X, w < x)
    (fit : OrderedScale.D*s ≤ n) (hn : 2*OrderedScale.L ≤ n) (hd : d ≤ n/OrderedScale.L+2)
    (stage : q+3 ≤ s) (old : Old H X Wnext q s)
    (pool : Q = part \ (occupied D f ∪ deleted)) (retained : Q ⊆ Wnext)
    (hD : ∀ u, T.degree u ≤ d) (hB : ∀ v, B.degree v ≤ d)
    (hRight : ∀ v ∈ Wnext \ deleted, rightDegree B v ≤ 1)
    {aEdges bEdges : ℕ}
    (hAedges : (H ⊔ endGraph D f).edgeSet.ncard ≤ H.edgeSet.ncard + aEdges)
    (hBedges : B.edgeSet.ncard ≤ bEdges) (budget : 4*s + aEdges + bEdges ≤ 2*n) :
    Ready ((H ⊔ endGraph D f) ⊔ B) s Q := by
  refine ⟨degree_from_f6 _ W X full mass fit hn hd ?_, ?_,
    early_from_right _ W X Q full mass (retained.trans next) before ?_⟩
  · intro v
    have h := cross_three H (endGraph D f) B X v
    have ha := end_degree_le D f hD v
    have hb := hB v
    have hh := old.cross v
    omega
  · have h := edge_ncard_sup_le (H ⊔ endGraph D f) B
    have hh := old.edges
    simp only [edge_card_eq_ncard] at hh ⊢
    calc
      _ ≤ (q+1)*n+2*n := by omega
      _ = (q+3)*n := by ring
      _ ≤ s*n := Nat.mul_le_mul_right _ stage
  · intro v hv
    have hm := (mem_sdiff.mp (pool ▸ hv)).2
    have ha := end_right_off D f (fun he => hm (mem_union_left _ he))
    have hb := hRight v (mem_sdiff.mpr ⟨retained hv, fun hd => hm (mem_union_right _ hd)⟩)
    have hh := old.right v (retained hv)
    have h := right_three H (endGraph D f) B v
    omega

end Pair

section Prefix

open GoodSequence OrderedLayout InitialRanked

theorem ranked_even_end_sizes {r h : ℕ} {S : Finset (Fin r)}
    {hp : (univ \ S).card = 2*h+1} {U : Family}
    (seed : Initial n S hp U) (hs : S.card = (univ \ S).card) (hn : S.card ≤ n)
    (i : Fin h) :
    (seed.split i).first.card ≤ 2*S.card+2 ∧ (seed.split i).second.card ≤ 4*S.card := by
  have hc : (block n S hp i).card ≤ S.card := by
    refine (card_le_card (block_inside n hp i)).trans_eq ?_
    rw [card_band _ _ hn, Nat.sub_zero]
  have ha : (seed.split i).first.card ≤ 2*((block n S hp i).card+1) := (seed.sizes i).first.2
  have hb : (seed.split i).second.card ≤ 2*(2*(univ \ S).card) := (seed.sizes i).second.2
  omega

theorem prefix_ready {r h b : ℕ} {S : Finset (Fin r)}
    {hp : (univ \ S).card = 2*h+1} {U : Family} {seed : Initial n S hp U}
    (hb : b < h) (g : GoodPrefix hp U seed b hb.le)
    (hs : S.card = 2*h+1) (hn : S.card ≤ n)
    (hT : ∀ i : Fin (univ \ S).card, (U (kind n S i)).IsTree) :
    Old g.occupied (outside n S) (future n S (InitialRanked.next hp ⟨b, hb⟩)) (2*b) S.card := by
  refine ⟨g.globalF6, ?_, ?_⟩
  · have hsum := edge_card_finite_sup_le (stages S b) g.graphs n (fun i hi => by
      obtain ⟨e, rfl'⟩ := g.packing.realized i hi
      rw [rfl']
      simpa only [edge_card_eq_ncard] using
        mapped_tree_edge_card_le _ (hT i) e n (by rw [Fintype.card_fin]; exact Nat.sub_le ..))
    have hf := forest_edge_card_le_used seed.forest seed.isAcyclic seed.touched
      (fun _ ⟨_, adj⟩ => seed.adj_mem_touched adj)
    have ht := FirstRanked.seed_touched_card_le hp hn seed
    have hsup := edge_ncard_sup_le g.completed seed.forest
    simp only [edge_card_eq_ncard, stages_card hp hb.le] at hsum hf ⊢
    change g.completed.edgeSet.ncard ≤ _ at hsum
    change (g.completed ⊔ seed.forest).edgeSet.ncard ≤ _
    omega
  · intro v hv
    apply g.occupied_right_le v
    apply (future_anti S (show last hp b hb.le ≤ InitialRanked.next hp ⟨b, hb⟩ by
      change 2*b ≤ 2*b+2
      omega)) hv

end Prefix

end Erdos743.PairC3

/- The three new end placements in JM §4.7, before either remainder. -/
namespace Erdos743.PairEnds47

open Finset SimpleGraph OrderedInitial OrderedGoodStep PairRemainder
open Largest743.OrderedStage
open scoped Classical

variable {U V : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [LinearOrder V]
variable {T : SimpleGraph U}

/-- The finite image of one actual copy. -/
def image {S : Type*} [Fintype S] (f : S ↪ V) : Finset V := univ.map f

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
@[simp] theorem mem_image_iff {S : Type*} [Fintype S] (f : S ↪ V) (v : V) :
    v ∈ image f ↔ v ∈ Set.range f := by simp [image, Set.mem_range]

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
@[simp] theorem image_card {S : Type*} [Fintype S] (f : S ↪ V) :
    (image f).card = Fintype.card S := by simp [image]

omit [Fintype V] [DecidableEq V] [LinearOrder V] in
private theorem image_self {S : Type*} [Fintype S] (f : S ↪ V) (x : S) : f x ∈ image f :=
  (mem_image_iff _ _).mpr (Set.mem_range_self x)

/-- A single vertex injection on the union of the two ends. The restrictions
are definitionally its two placements; an edge between distinct pins is not an end edge. -/
structure Joined (D : TwoEnds T) where
  combined : ends D ↪ V

namespace Joined

variable {D : TwoEnds T} (J : Joined (V := V) D)

abbrev first := (firstInto D).trans J.combined
abbrev second := (secondInto D).trans J.combined
abbrev firstGraph : SimpleGraph V := (T.induce (D.first : Set U)).map J.first
abbrev secondGraph : SimpleGraph V := (T.induce (D.second : Set U)).map J.second

omit [Fintype V] [LinearOrder V] in
protected theorem occupied_eq : occupied D J.combined = image J.first ∪ image J.second := by
  ext x
  simp only [mem_occupied, mem_union, mem_image_iff, Set.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact (mem_union.mp u.property).imp (fun h => ⟨⟨u.val,h⟩,rfl⟩) (fun h => ⟨⟨u.val,h⟩,rfl⟩)
  · rintro (⟨u,rfl⟩ | ⟨u,rfl⟩)
    · exact ⟨firstInto D u,rfl⟩
    · exact ⟨secondInto D u,rfl⟩

omit [Fintype V] [LinearOrder V] in
protected theorem pins_eq : connectors D J.combined = {J.first D.firstRoot, J.second D.secondRoot} := by
  change Finset.map J.combined {firstInto D D.firstRoot, secondInto D D.secondRoot} = _
  rw [map_insert, map_singleton]
  rfl

end Joined

private theorem joinEnds {n : ℕ} (D : TwoEnds T)
    (f : D.first ↪ Fin n) (g : D.second ↪ Fin n)
    (hpin : f D.firstRoot = g D.secondRoot ↔ D.firstRoot.val = D.secondRoot.val)
    (hinter : image f ∩ image g ⊆ {f D.firstRoot} ∩ {g D.secondRoot}) :
    ∃ J : Joined (V := Fin n) D, J.first = f ∧ J.second = g := by
  have cross (a : D.first) (b : D.second) : f a = g b ↔ a.val = b.val := by
    constructor
    · intro eq
      obtain ⟨ea,eb⟩ := mem_inter.mp (hinter (mem_inter.mpr ⟨image_self _ _, eq.symm ▸ image_self g b⟩))
      have ha := f.injective (mem_singleton.mp ea)
      have hb := g.injective (eq.symm.trans (mem_singleton.mp eb))
      subst a; subst b; exact hpin.mp eq
    · intro eq
      have hit := mem_inter.mp (D.endsInter (mem_inter.mpr ⟨a.property,eq ▸ b.property⟩))
      have ea : a = D.firstRoot := Subtype.ext (mem_singleton.mp hit.1)
      have eb : b = D.secondRoot := Subtype.ext (eq.symm.trans (mem_singleton.mp hit.2))
      subst a; subst b; exact hpin.mpr eq
  obtain ⟨m,l,r⟩ := Largest743.OrderedStage.patchUnion (A := (↑D.first : Set U)) (B := (↑D.second : Set U)) f g cross
  let j : ends D ↪ (↑D.first ∪ ↑D.second : Set U) :=
    ⟨fun x => ⟨x.val,mem_union.mp x.property⟩,fun _ _ he =>
      Subtype.ext (congrArg (fun x : (↑D.first ∪ ↑D.second : Set U) => x.val) he)⟩
  exact ⟨⟨j.trans m⟩, Function.Embedding.ext l, Function.Embedding.ext r⟩

/-- Two disjoint auxiliary points, except that the designated pins coincide
precisely when the two source connectors coincide. -/
structure OddReserves (S : Finset V) (same : Prop) where
  first : Finset V
  second : Finset V
  a : V
  b : V
  first_size : first.card = 2
  second_size : second.card = 2
  first_sub : first ⊆ S
  second_sub : second ⊆ S
  a_mem : a ∈ first
  b_mem : b ∈ second
  pins_eq : a = b ↔ same
  inter_sub : first ∩ second ⊆ {a} ∩ {b}

omit [Fintype V] [LinearOrder V] in
private theorem pinnedReserves (S : Finset V) (same : Prop) (a : V) (ha : a ∈ S) (size : 4 ≤ S.card) :
    ∃ O : OddReserves S same, O.a = a := by
  classical
  obtain ⟨j⟩ : Nonempty (Fin 4 ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using size)
  let f := (j.trans (Equiv.swap (j 0) (⟨a,ha⟩ : S)).toEmbedding).trans (Function.Embedding.subtype _)
  have mem (i : Fin 4) : f i ∈ S := ((Equiv.swap (j 0) (⟨a,ha⟩ : S)) (j i)).property
  let b : Fin 4 := if same then 0 else 2
  have diff : b ≠ 3 ∧ b ≠ 1 := by by_cases h : same <;> simp [b,h]
  refine ⟨⟨{f 0,f 1},{f b,f 3},f 0,f b,?_,?_,insert_subset (mem _) (singleton_subset_iff.mpr (mem _)),
    insert_subset (mem _) (singleton_subset_iff.mpr (mem _)),by simp,by simp,?_,?_⟩,?_⟩
  · exact card_eq_two.mpr ⟨_,_,f.injective.ne (by decide),rfl⟩
  · exact card_eq_two.mpr ⟨_,_,f.injective.ne diff.1,rfl⟩
  · by_cases h : same <;> simp [b,h]
  · intro v hv
    rcases mem_inter.mp hv with ⟨hl,hr⟩
    simp only [mem_insert,mem_singleton,mem_inter] at hl hr ⊢
    rcases hl with rfl | rfl <;> rcases hr with h | h
    · exact ⟨rfl,h⟩
    · exact (f.injective.ne (by decide : (0 : Fin 4) ≠ 3) h).elim
    · exact (diff.2 (f.injective h.symm)).elim
    · exact (f.injective.ne (by decide : (1 : Fin 4) ≠ 3) h).elim
  · exact congrArg Subtype.val (Equiv.swap_apply_left (j 0) (⟨a,ha⟩ : S))

omit [Fintype V] [LinearOrder V] in
private theorem oddReserves (S : Finset V) (same : Prop) (size : 4 ≤ S.card) : Nonempty (OddReserves S same) := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨O,_⟩ := pinnedReserves S same a ha size
  exact ⟨O⟩

omit [Fintype V] [LinearOrder V] in
private theorem chooseEvenReserve (S : Finset V) (a : V) (ha : a ∈ S) (same : Prop) (size : 4 ≤ S.card) :
    ∃ (R : Finset V) (b : V), R.card = 2 ∧ R ⊆ S ∧ b ∈ R ∧
      (a = b ↔ same) ∧ ({a} ∩ R ⊆ {a} ∩ {b}) := by
  obtain ⟨O,rfl⟩ := pinnedReserves S same a ha size
  exact ⟨_,_,O.second_size,O.second_sub,O.b_mem,O.pins_eq,
    (inter_subset_inter (singleton_subset_iff.mpr O.a_mem) Subset.rfl).trans O.inter_sub⟩

section Ranked

variable {n q k l : ℕ}

/-- The targets omit the first member if there is one, with no distinguished
host point needed for empty classes. -/
noncomputable abbrev target (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) (j : Fin (q+3)) :=
  cls W c j \ marked (cls W c j) 0

private theorem target_sub (W : Finset (Fin n)) (c : Fin n → Fin (q+3)) (j : Fin (q+3)) :
    target W c j ⊆ W := fun _ h => (mem_cls.mp (mem_sdiff.mp h).1).1

private theorem target_ne_disjoint (W : Finset (Fin n)) (c : Fin n → Fin (q+3))
    {i j : Fin (q+3)} (h : i ≠ j) : Disjoint (target W c i) (target W c j) := by
  apply Finset.disjoint_left.mpr
  intro x hi hj
  exact h (((mem_cls.mp (mem_sdiff.mp hi).1).2).symm.trans
    ((mem_cls.mp (mem_sdiff.mp hj).1).2))

/-- The source and host count the same rightward neighbours at an image vertex. -/
theorem rightDegree_map_image {U : Type*} (A : SimpleGraph U) (f : U ↪ Fin n) (u : U) :
    rightDegree (A.map f) (f u) = (JMCoverEnd.rightSet A f u).ncard := by
  unfold rightDegree
  rw [← Set.ncard_coe_finset]
  have he : (rightNeighbors (A.map f) (f u) : Set (Fin n)) = f '' JMCoverEnd.rightSet A f u := by
    ext y
    rw [Finset.mem_coe, mem_rightNeighbors]
    constructor
    · rintro ⟨hy, hlt⟩
      obtain ⟨a, b, hab, ha, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hy
      obtain rfl := f.injective ha
      exact ⟨b, ⟨hab, hlt⟩, rfl⟩
    · rintro ⟨b, ⟨hab, hlt⟩, rfl⟩
      exact ⟨(SimpleGraph.map_adj _ _ _ _).mpr ⟨u, b, hab, rfl, rfl⟩, hlt⟩
  rw [he, Set.ncard_image_of_injective _ f.injective]

private theorem joined_right {D : TwoEnds T} (J : Joined (V := Fin n) D)
    (B C X : Finset (Fin n)) (hBX : Disjoint B X) (hCX : Disjoint C X) (hBC : Disjoint B C)
    (h₁ : image J.first ⊆ B ∪ X) (h₂ : image J.second ⊆ C ∪ X)
    (hr₁ : ∀ w ∈ B, rightDegree J.firstGraph w ≤ 1)
    (hr₂ : ∀ w ∈ C, rightDegree J.secondGraph w ≤ 1) :
    ∀ w ∈ B ∪ C, rightDegree (endGraph D J.combined) w ≤ 1 := by
  intro v hv
  have le := rightDegree_sup_add J.firstGraph J.secondGraph v
  rcases mem_union.mp hv with h | h
  · have hz : rightDegree J.secondGraph v = 0 := rightDegree_eq_zero fun _ e =>
      disjoint_left.mp (disjoint_union_right.mpr ⟨hBC,hBX⟩) h (h₂ ((mem_image_iff ..).mpr (map_left_mem_range e)))
    rw [hz, Nat.add_zero] at le
    exact le.trans (hr₁ v h)
  · have hz : rightDegree J.firstGraph v = 0 := rightDegree_eq_zero fun w e =>
      disjoint_left.mp (disjoint_union_right.mpr ⟨hBC.symm,hCX⟩) h (h₁ ((mem_image_iff ..).mpr (map_left_mem_range e)))
    rw [hz, Nat.zero_add] at le
    exact le.trans (hr₂ v h)

/-- Concrete preliminary maps and all the guarantees required by the two
remainder hosts. `H` already contains the even seed edges. -/
structure Placements {Te : SimpleGraph (Fin k)} {To : SimpleGraph (Fin l)}
    (H : SimpleGraph (Fin n))
    (W Wnext X A Aeven Aodd Xhigh : Finset (Fin n)) (c : Fin n → Fin (q+3))
    (De : TwoEnds Te) (Do : TwoEnds To) (seed : De.first ↪ Fin n) where
  even : Joined (V := Fin n) De
  odd : Joined (V := Fin n) Do
  even_first : even.first = seed
  evenImage : occupied De even.combined ⊆ evenCovered W Wnext c ∪ X
  oddImage : occupied Do odd.combined ⊆ oddCovered Wnext c ∪ X
  evenCovers : evenCovered W Wnext c ⊆ occupied De even.combined
  oddCovers : oddCovered Wnext c ⊆ occupied Do odd.combined
  evenPins : connectors De even.combined ⊆ Aeven
  oddPins : connectors Do odd.combined ⊆ Aodd
  evenUsed : (Aeven ∩ occupied De even.combined).card ≤ 4
  oddUsed : (Aodd ∩ occupied Do odd.combined).card ≤ 4
  evenSlot : occupied De even.combined ∩ A ⊆ Aeven
  oddSlot : occupied Do odd.combined ∩ A ⊆ Aodd
  evenNew : even.secondGraph ≤ Hᶜ
  oddNew : endGraph Do odd.combined ≤ Hᶜ
  edgeDisjoint : Disjoint (endGraph De even.combined) (endGraph Do odd.combined)
  evenRight : ∀ w ∈ evenCovered W Wnext c, rightDegree (endGraph De even.combined) w ≤ 1
  oddRight : ∀ w ∈ oddCovered Wnext c, rightDegree (endGraph Do odd.combined) w ≤ 1
  evenNewHigh : Disjoint (image even.second) Xhigh
  oddHigh : Disjoint (occupied Do odd.combined) Xhigh

private theorem private_pools (X F : Finset (Fin n)) (s d : ℕ)
    (hX : X.card + s = n) (hs : 432*s + 8*s ≤ n/100) (hd : d ≤ n/50) (hF : F.card ≤ 424*s) :
    ∃ P : Fin 3 → Finset (Fin n), (∀ i, (P i).card = 4*s+4*d) ∧ (∀ i, P i ⊆ X \ F) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  let C := X \ F
  let p := 4*s+4*d
  have room : Fintype.card (Fin 3 × Fin p) ≤ Fintype.card C := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have h := card_le_card_sdiff_add_card (s := X) (t := F)
    dsimp [C, p]; omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
  let row (i : Fin 3) : Fin p ↪ Fin n :=
    ⟨fun j => (f (i,j)).val, fun _ _ e => congrArg Prod.snd (f.injective (Subtype.ext e))⟩
  refine ⟨fun i => image (row i), fun i => by simp [p], ?_, ?_⟩
  · intro i x hx
    obtain ⟨j,rfl⟩ := (mem_image_iff _ _).mp hx
    exact (f (i,j)).property
  · intro i j ne
    refine disjoint_left.mpr fun x hi hj => ne ?_
    obtain ⟨a,ha⟩ := (mem_image_iff _ _).mp hi
    obtain ⟨b,hb⟩ := (mem_image_iff _ _).mp hj
    exact congrArg Prod.fst (f.injective (Subtype.ext (ha.trans hb.symm)))

private theorem overlap_pools {P Q R S : Finset (Fin n)} (pq : Disjoint P Q)
    (ps : Disjoint P S) (rq : Disjoint R Q) : (P ∪ R) ∩ (Q ∪ S) ⊆ R ∩ S := by
  intro x hx
  obtain ⟨p | r, q | s⟩ := (mem_inter.mp hx).imp mem_union.mp mem_union.mp
  · exact (disjoint_left.mp pq p q).elim
  · exact (disjoint_left.mp ps p s).elim
  · exact (disjoint_left.mp rq r q).elim
  · exact mem_inter.mpr ⟨r,s⟩

private theorem placeOne {S : Type*} [Fintype S] [DecidableEq S]
    (T : SimpleGraph S) (hT : T.IsTree) (t : S)
    (H : SimpleGraph (Fin n)) (B Y R : Finset (Fin n)) (a : Fin n) (d : ℕ)
    (hdeg : ∀ v, H.degree v ≤ d) (hLt : B.card < Fintype.card S)
    (hRoom : Fintype.card S + 4*d ≤ Y.card)
    (hOrd : ∀ w∈B, ∀ x∈Y, w < x) (hInd : ∀ w∈B, ∀ z∈B, ¬ H.Adj w z)
    (hR : R ⊆ Y) (hRsize : R.card = 2) (ha : a ∈ R) (hSafe : ReserveSafe H B R) :
    ∃ f : S ↪ Fin n, f t = a ∧ T.map f ≤ Hᶜ ∧ image f ⊆ B ∪ Y ∧ B ⊆ image f ∧
      ∀ w ∈ B, rightDegree (T.map f) w ≤ 1 := by
  classical
  have conn : (T.induce (({t} : Finset S) : Set S)).Connected := by
    rw [show (({t} : Finset S) : Set S) = {t} by ext; simp]
    exact Connected.of_subsingleton
  obtain ⟨K, sub, ck, kc⟩ := TreePieces.exists_connected_core_extension T hT.connected {t} conn
    (Fintype.card S - B.card) (by simp; omega) (by omega)
  have kt := sub (mem_singleton_self t)
  let O := JMCoverEnd.Fringe.outside K
  let J := JMCoverEnd.Fringe.roots T K
  have co : O.card = B.card := by
    change (univ \ K).card = _; rw [card_sdiff_of_subset (subset_univ K),card_univ,ck]; omega
  obtain ⟨Q, qB, cq, last⟩ := JMCoverEnd.exists_rightmost_reserve B J.card ((card_le_card (filter_subset ..)).trans_eq co)
  have sep : Disjoint Y Q := disjoint_left.mpr fun v hy hq => (hOrd v (qB hq) v hy).false
  have size : Fintype.card (K : Set S) = Fintype.card S - B.card := (Fintype.card_of_finset' K (fun _ => Iff.rfl)).trans ck
  let C := T.induce (K : Set S)
  have rows := SmallEnd.attachmentRows C Hᶜ H Y Q 2 d (fun u v ne => (em (H.Adj u v)).symm.imp_left fun nh => ⟨ne,nh⟩)
    hdeg sep (by rw [size]; omega) (fun _ => by rw [size]; omega)
  obtain ⟨f,ft,fm,fe,b,bm,be⟩ := Attachment.anchored (I := Unit) C ⟨kc,hT.isAcyclic.induce _⟩ Hᶜ Y Q R 2 rows
    (JMCoverEnd.Fringe.parent T K) (cq.trans (Fintype.card_coe J).symm)
    (Function.Embedding.punit (⟨t,kt⟩ : (K : Set S))) (Function.Embedding.punit a) (fun _ => ha) (by decide) hRsize.ge hR
    (fun u hu v hv ne => ⟨ne,hSafe u hu v (.inr hv)⟩)
    (fun u hu v hv => ⟨(hOrd v (qB hv) u (hR hu)).ne.symm,hSafe u hu v (.inl (qB hv))⟩)
  obtain ⟨F,fk,fg,fy,fw,right⟩ := JMCoverEnd.Fringe.fill T hT K kc t kt Hᶜ B Y Q qB last
    (congrArg₂ (· + ·) co cq) (fun u hu v hv ne => ⟨ne,hInd u hu v hv⟩) hOrd f fm
    (fun {u v} e => fe (x := u) (y := v) e) b bm be
  let g := (Function.Embedding.subtype (· ∈ O)).trans F
  have onto := IndependentFill.covers g B (by simpa only [Fintype.card_coe] using co.symm)
    (fun x => fw _ (mem_sdiff.mp x.property).2)
  refine ⟨F,(fk ⟨t,kt⟩).trans (ft PUnit.unit),fg,?_,?_,?_⟩
  · rintro v hv; obtain ⟨x,rfl⟩ := (mem_image_iff ..).mp hv
    by_cases h : x ∈ K
    · exact mem_union_right _ (fy x h)
    · exact mem_union_left _ (fw x h)
  · intro v hv; obtain ⟨x,rfl⟩ := onto v hv; exact image_self F x.val
  · intro v hv; obtain ⟨x,rfl⟩ := onto v hv
    change rightDegree (T.map F) (F x.val) ≤ 1
    rw [rightDegree_map_image]
    exact Set.ncard_le_one_iff_subsingleton.mpr fun _ hu _ hv => (right x.val (mem_sdiff.mp x.property).2).unique hu hv

/-- Allocate disjoint private pools before choosing the three new end maps. -/
theorem place {Te : SimpleGraph (Fin k)} {To : SimpleGraph (Fin l)}
    (H : SimpleGraph (Fin n))
    (W Wnext X A Aeven Aodd Xhigh : Finset (Fin n)) (c : Fin n → Fin (q+3))
    (De : TwoEnds Te) (Do : TwoEnds To) (seed : De.first ↪ Fin n)
    (s d : ℕ) (hnext : Wnext ⊆ W) (hWcard : W.card ≤ s)
    (hXcard : X.card + s = n) (hord : ∀ w ∈ W, ∀ x ∈ X, w < x)
    (hcolor : ∀ v ∈ Wnext, ∀ w ∈ Wnext, H.Adj v w → c v ≠ c w)
    (hA : A ⊆ X) (hAcard : A.card ≤ 20*s) (heA : Aeven ⊆ A) (hoA : Aodd ⊆ A)
    (hecard : Aeven.card = 20) (hoc : Aodd.card = 20) (hslots : Disjoint Aeven Aodd)
    (hsafe : ReserveSafe H Wnext (Aeven ∪ Aodd))
    (hHigh : Xhigh ⊆ X) (hHighCard : Xhigh.card ≤ 400*s)
    (hHighSlot : Disjoint Xhigh (Aeven ∪ Aodd))
    (hs : 432*s+8*s ≤ n/100) (hd : d ≤ n/50) (hdeg : ∀ v, H.degree v ≤ d)
    (heF : De.first.card ≤ 4*s) (heS : s < De.second.card ∧ De.second.card ≤ 4*s)
    (hoF : s < Do.first.card ∧ Do.first.card ≤ 4*s)
    (hoS : s < Do.second.card ∧ Do.second.card ≤ 4*s)
    (hseedR : ∀ w ∈ W \ Wnext,
      rightDegree ((Te.induce (De.first : Set (Fin k))).map seed) w ≤ 1)
    (hseedSub : image seed ⊆ (W \ Wnext) ∪ X)
    (hseedCov : W \ Wnext ⊆ image seed)
    (hseedSlot : image seed ∩ A = {seed De.firstRoot})
    (hseedPin : seed De.firstRoot ∈ Aeven) :
    Nonempty (Placements H W Wnext X A Aeven Aodd Xhigh c De Do seed) := by
  classical
  let B₀ := W \ Wnext
  let label (i : Fin 3) : Fin (q+3) := ⟨q+i.val, by omega⟩
  have linj : Function.Injective label := fun i j he => Fin.ext (by
    have e := congrArg Fin.val he
    change q+i.val = q+j.val at e
    omega)
  let B (i : Fin 3) := target Wnext c (label i)
  have bSub (i) : B i ⊆ W := (target_sub _ _ _).trans hnext
  have dWX : Disjoint W X := disjoint_left.mpr fun v hw hx => (lt_irrefl v) (hord v hw v hx)
  have dBX (i) : Disjoint (B i) X := dWX.mono_left (bSub i)
  have d₀X : Disjoint B₀ X := dWX.mono_left sdiff_subset
  have d₀B (i) : Disjoint B₀ (B i) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (target_sub Wnext c _ hy)
  have dBB {i j} (ne : i ≠ j) : Disjoint (B i) (B j) :=
    target_ne_disjoint _ _ (linj.ne ne)
  let dirt := (Xhigh ∪ A) ∪ image seed
  have sizeD : dirt.card ≤ 424*s := by
    have a := card_union_le Xhigh A
    have b := card_union_le (Xhigh ∪ A) (image seed)
    have u : (image seed).card ≤ 4*s := by simpa using heF
    dsimp [dirt]; omega
  obtain ⟨P, pCard, pClean, pp⟩ := private_pools X dirt s d hXcard hs hd sizeD
  have pX (i) : P i ⊆ X := (pClean i).trans sdiff_subset
  let space (i : Fin 3) := B i ∪ P i
  have spaceClean (i) : Disjoint (space i) dirt := by
    refine disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨?_, ?_⟩, ?_⟩
    · exact (dBX i).mono_right (union_subset hHigh hA)
    · exact (disjoint_union_right.mpr ⟨(d₀B i).symm, dBX i⟩).mono_right hseedSub
    · exact disjoint_left.mpr fun _ hp hd => (mem_sdiff.mp (pClean i hp)).2 hd
  have spaceDisj {i j : Fin 3} (ne : i ≠ j) : Disjoint (space i) (space j) := by
    simp only [space, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨dBB ne, ((dBX j).mono_right (pX i)).symm⟩, (dBX i).mono_right (pX j), pp ne⟩
  have reserveOnly {i : Fin 3} {I R Z : Finset (Fin n)} (hI : I ⊆ space i ∪ R) (hZ : Z ⊆ dirt) :
      Z ∩ I ⊆ R := fun _ hx => (mem_union.mp (hI (mem_inter.mp hx).2)).resolve_left
        (fun h => disjoint_left.mp (spaceClean i) h (hZ (mem_inter.mp hx).1))
  have inHost {i : Fin 3} {I R : Finset (Fin n)} (hI : I ⊆ space i ∪ R) (hR : R ⊆ A) :
      I ⊆ B i ∪ X := by
    apply hI.trans
    change (B i ∪ P i) ∪ R ⊆ B i ∪ X
    rw [union_assoc]
    exact union_subset_union Subset.rfl (union_subset (pX i) (hR.trans hA))
  have noHigh {i : Fin 3} {I R : Finset (Fin n)} (hI : I ⊆ space i ∪ R) (hR : R ⊆ Aeven ∪ Aodd) :
      Disjoint I Xhigh := disjoint_left.mpr fun v hi hx => disjoint_left.mp hHighSlot hx
        (hR (reserveOnly hI (subset_union_left.trans subset_union_left) (mem_inter.mpr ⟨hx,hi⟩)))
  have putEnd {S : Type} [Fintype S] [DecidableEq S]
      (T : SimpleGraph S) (hT : T.IsTree) (t : S) (i : Fin 3) (R : Finset (Fin n)) (a : Fin n)
      (hR : R ⊆ Aeven ∪ Aodd) (rc : R.card = 2) (ha : a ∈ R)
      (size : s < Fintype.card S ∧ Fintype.card S ≤ 4*s) :
      ∃ f : S ↪ Fin n, f t = a ∧ T.map f ≤ Hᶜ ∧ image f ⊆ space i ∪ R ∧ B i ⊆ image f ∧
        ∀ w ∈ B i, rightDegree (T.map f) w ≤ 1 := by
    have room : Fintype.card S + 4*d ≤ (P i ∪ R).card :=
      (Nat.add_le_add_right size.2 _).trans ((pCard i).symm ▸ card_le_card subset_union_left)
    have hRX := hR.trans ((union_subset heA hoA).trans hA)
    have ind (w) (hw : w ∈ B i) (z) (hz : z ∈ B i) (e : H.Adj w z) : False := by
      have hw' := mem_cls.mp (mem_sdiff.mp hw).1
      have hz' := mem_cls.mp (mem_sdiff.mp hz).1
      exact hcolor w hw'.1 z hz'.1 e (hw'.2.trans hz'.2.symm)
    simpa only [space, union_assoc] using placeOne T hT t H (B i) (P i ∪ R) R a d hdeg
      (((card_le_card (bSub i)).trans hWcard).trans_lt size.1) room
      (fun w hw x hx => hord w (bSub i hw) x ((union_subset (pX i) hRX) hx)) ind
      subset_union_right rc ha (hsafe.mono (target_sub _ _ _) hR)
  obtain ⟨O⟩ := oddReserves Aodd (Do.firstRoot.val = Do.secondRoot.val) (by omega)
  let a := seed De.firstRoot
  obtain ⟨R, b, rc, rSub, hbR, hab, rInter⟩ :=
    chooseEvenReserve Aeven a hseedPin (De.firstRoot.val = De.secondRoot.val) (by omega)
  have r₁ : O.first ⊆ Aeven ∪ Aodd := O.first_sub.trans subset_union_right
  have r₂ : O.second ⊆ Aeven ∪ Aodd := O.second_sub.trans subset_union_right
  have r₃ : R ⊆ Aeven ∪ Aodd := rSub.trans subset_union_left
  have a₁ : O.first ⊆ A := O.first_sub.trans hoA
  have a₂ : O.second ⊆ A := O.second_sub.trans hoA
  have a₃ : R ⊆ A := rSub.trans heA
  obtain ⟨f₁, pin₁, e₁, within₁, cover₁, right₁⟩ :=
    putEnd _ Do.firstTree Do.firstRoot 0 O.first O.a r₁ O.first_size O.a_mem (by simpa using hoF)
  obtain ⟨f₂, pin₂, e₂, within₂, cover₂, right₂⟩ :=
    putEnd _ Do.secondTree Do.secondRoot 1 O.second O.b r₂ O.second_size O.b_mem (by simpa using hoS)
  obtain ⟨f₃, pin₃, e₃, within₃, cover₃, right₃⟩ :=
    putEnd _ De.secondTree De.secondRoot 2 R b r₃ rc hbR (by simpa using heS)
  have overlaps {i j : Fin 3} (ne : i ≠ j) {I J R S : Finset (Fin n)}
      (hI : I ⊆ space i ∪ R) (hJ : J ⊆ space j ∪ S) (hR : R ⊆ A) (hS : S ⊆ A) :
      I ∩ J ⊆ R ∩ S := (inter_subset_inter hI hJ).trans
        (overlap_pools (spaceDisj ne) ((spaceClean i).mono_right (hS.trans (subset_union_right.trans subset_union_left)))
          ((spaceClean j).symm.mono_left (hR.trans (subset_union_right.trans subset_union_left))))
  obtain ⟨Jo, rfl, rfl⟩ := joinEnds Do f₁ f₂ (by simpa only [pin₁,pin₂] using O.pins_eq) (by
    rw [pin₁,pin₂]
    exact (overlaps (by decide) within₁ within₂ a₁ a₂).trans O.inter_sub)
  obtain ⟨Je, ef, rfl⟩ := joinEnds De seed f₃ (by rwa [pin₃]) (by
    rw [pin₃]
    intro x hx
    have r := reserveOnly within₃ subset_union_right hx
    exact rInter (mem_inter.mpr ⟨hseedSlot ▸ mem_inter.mpr ⟨(mem_inter.mp hx).1, a₃ r⟩,r⟩))
  let Io := occupied Do Jo.combined
  let Ie := occupied De Je.combined
  have hIo : Io = image Jo.first ∪ image Jo.second := Jo.occupied_eq
  have hIe : Ie = image seed ∪ image Je.second := by dsimp [Ie]; rw [Je.occupied_eq, ef]
  have hJoPin : connectors Do Jo.combined = {O.a,O.b} := by rw [Jo.pins_eq, pin₁, pin₂]
  have hJePin : connectors De Je.combined = {a,b} := by rw [Je.pins_eq, ef, pin₃]
  have h₁ := inHost within₁ a₁
  have h₂ := inHost within₂ a₂
  have h₃ := inHost within₃ a₃
  have hAgo : A ∩ Io ⊆ O.first ∪ O.second := by
    rw [hIo, inter_union_distrib_left]
    exact union_subset_union (reserveOnly within₁ (subset_union_right.trans subset_union_left))
      (reserveOnly within₂ (subset_union_right.trans subset_union_left))
  have hAge : A ∩ Ie ⊆ {a} ∪ R := by
    rw [hIe, inter_union_distrib_left, inter_comm A (image seed), hseedSlot]
    exact union_subset_union Subset.rfl (reserveOnly within₃ (subset_union_right.trans subset_union_left))
  have oddCompl : endGraph Do Jo.combined ≤ Hᶜ := sup_le e₁ e₂
  have evenSlot : Ie ∩ A ⊆ Aeven :=
    inter_comm A Ie ▸ hAge.trans (union_subset (singleton_subset_iff.mpr hseedPin) rSub)
  have oddSlot : Io ∩ A ⊆ Aodd := inter_comm A Io ▸ hAgo.trans (union_subset O.first_sub O.second_sub)
  have edgeDisj : Disjoint (endGraph De Je.combined) (endGraph Do Jo.combined) := by
    have hit : Ie ∩ Io ⊆ A := by
      rw [hIe,hIo, union_inter_distrib_right]
      simp only [inter_union_distrib_left]
      exact union_subset
        (union_subset ((reserveOnly within₁ subset_union_right).trans a₁) ((reserveOnly within₂ subset_union_right).trans a₂))
        (union_subset ((overlaps (by decide) within₃ within₁ a₃ a₁).trans (inter_subset_right.trans a₁))
          ((overlaps (by decide) within₃ within₂ a₃ a₂).trans (inter_subset_right.trans a₂)))
    apply SimpleGraph.disjoint_left.mpr
    intro x y he ho
    have hE := (endGraph_supported _ _ he).1
    have hO := (endGraph_supported _ _ ho).1
    have ha := hit (mem_inter.mpr ⟨hE,hO⟩)
    exact Finset.disjoint_left.mp hslots (evenSlot (mem_inter.mpr ⟨hE,ha⟩)) (oddSlot (mem_inter.mpr ⟨hO,ha⟩))
  refine ⟨{
    even := Je, odd := Jo, even_first := ef,
    evenImage := ?_, oddImage := ?_, evenCovers := ?_, oddCovers := ?_,
    evenPins := ?_, oddPins := ?_, evenUsed := ?_, oddUsed := ?_, evenSlot := ?_, oddSlot := ?_,
    evenNew := ?_, oddNew := oddCompl, edgeDisjoint := edgeDisj,
    evenRight := ?_, oddRight := ?_, evenNewHigh := ?_, oddHigh := ?_ }⟩
  · change Ie ⊆ (B₀ ∪ B 2) ∪ X
    rw [hIe, union_union_distrib_right]; exact union_subset_union hseedSub h₃
  · change Io ⊆ (B 0 ∪ B 1) ∪ X
    rw [hIo, union_union_distrib_right]; exact union_subset_union h₁ h₂
  · change B₀ ∪ B 2 ⊆ Ie
    rw [hIe]; exact union_subset_union hseedCov cover₃
  · change B 0 ∪ B 1 ⊆ Io
    rw [hIo]; exact union_subset_union cover₁ cover₂
  · rw [hJePin]; exact insert_subset hseedPin (singleton_subset_iff.mpr (rSub hbR))
  · rw [hJoPin]; exact insert_subset (O.first_sub O.a_mem) (singleton_subset_iff.mpr (O.second_sub O.b_mem))
  · exact (card_le_card ((inter_subset_inter_right heA).trans hAge)).trans
      ((card_union_le {a} R).trans (by rw [card_singleton,rc]; decide))
  · exact (card_le_card ((inter_subset_inter_right hoA).trans hAgo)).trans
      ((card_union_le ..).trans (by rw [O.first_size,O.second_size]))
  · exact evenSlot
  · exact oddSlot
  · exact e₃
  · exact joined_right Je B₀ (B 2) X d₀X (dBX _) (d₀B _) (by rwa [ef]) h₃
      (by simpa only [Joined.firstGraph, ef] using hseedR) right₃
  · exact joined_right Jo (B 0) (B 1) X (dBX _) (dBX _) (dBB (by decide)) h₁ h₂ right₁ right₂
  · exact noHigh within₃ r₃
  · change Disjoint Io Xhigh
    rw [hIo]; exact disjoint_union_left.mpr ⟨noHigh within₁ r₁,noHigh within₂ r₂⟩

end Ranked

end Erdos743.PairEnds47

/- Concrete host data for the next even/odd pair of the ordered packing. -/

namespace Erdos743.PrefixHost47

open Finset SimpleGraph OrderedLayout InitialRanked GoodSequence OrderedGoodStep HostDegreeBudget
open scoped Classical

variable {n r h b : ℕ} {S : Finset (Fin r)} {hp : (univ \ S).card = 2*h+1}
variable {U : Family} {seed : Initial n S hp U} {hb : b < h}

noncomputable abbrev Weven (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1) (hb : b < h) :=
  future n S (even hp ⟨b, hb⟩)

noncomputable abbrev Wnext (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1) (hb : b < h) :=
  future n S (next hp ⟨b, hb⟩)

abbrev Aeven (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1) (hb : b < h) :=
  slots n (univ \ S).card (even hp ⟨b, hb⟩)

abbrev Anext (n : ℕ) (S : Finset (Fin r)) (hp : (univ \ S).card = 2*h+1) (hb : b < h) :=
  slots n (univ \ S).card (next hp ⟨b, hb⟩)

theorem next_subset_even (hb : b < h) : Wnext n S hp hb ⊆ Weven n S hp hb := by
  apply future_anti
  change 2*b+1 ≤ 2*b+2
  omega

theorem even_subset_active (hb : b < h) : Weven n S hp hb ⊆ active n S hp b hb.le := by
  apply future_anti
  change 2*b ≤ 2*b+1
  omega

theorem even_disjoint_outside (hb : b < h) : Disjoint (Weven n S hp hb) (outside n S) := by
  exact Finset.disjoint_left.mpr fun _ hx hy => (not_le_of_gt (mem_band.mp hx).2) (mem_band.mp hy).1

theorem next_disjoint_outside (hb : b < h) : Disjoint (Wnext n S hp hb) (outside n S) :=
  (even_disjoint_outside hb).mono_left (next_subset_even hb)

theorem even_size (hb : b < h) (hr : r ≤ n) :
    (Weven n S hp hb ∪ outside n S).card = kind n S (even hp ⟨b, hb⟩) + (2*b+1) :=
  future_size S hr (even hp ⟨b, hb⟩)

theorem next_size (hb : b < h) (hr : r ≤ n) :
    (Wnext n S hp hb ∪ outside n S).card = kind n S (next hp ⟨b, hb⟩) + (2*b+2) :=
  future_size S hr (next hp ⟨b, hb⟩)

theorem allSlots_subset_outside (hs : S.card = (univ \ S).card)
    (hroom : 21*(univ \ S).card ≤ n) : allSlots n (univ \ S).card ⊆ outside n S := by
  intro x hx
  exact mem_band.mpr ⟨by have := (mem_band.mp hx).1; omega, x.isLt⟩

theorem slots_subset_allSlots (i : StarCompletion.PathIndex S) :
    slots n (univ \ S).card i ⊆ allSlots n (univ \ S).card := by
  intro x hx
  exact mem_band.mpr ⟨by have := (mem_band.mp hx).1; omega, x.isLt⟩

theorem reserves_subset_allSlots (b : ℕ) : reserves n S b ⊆ allSlots n (univ \ S).card := by
  intro x hx
  exact mem_band.mpr ⟨by have := (mem_band.mp hx).1; omega, x.isLt⟩

theorem mem_reserves_iff {i : StarCompletion.PathIndex S} {x : Fin n} (hx : x ∈ slots n (univ \ S).card i) :
    x ∈ reserves n S b ↔ 2*b+1 ≤ i.val := by
  obtain ⟨hlo, hhi⟩ := mem_band.mp hx
  rw [reserves, mem_band]
  exact ⟨fun h => by omega, fun h => ⟨by omega, x.isLt⟩⟩

theorem even_subset_reserves (hb : b < h) : Aeven n S hp hb ⊆ reserves n S b :=
  fun _ hx => (mem_reserves_iff hx).mpr (by rfl)

theorem next_subset_reserves (hb : b < h) : Anext n S hp hb ⊆ reserves n S b :=
  fun _ hx => (mem_reserves_iff hx).mpr (by change 2*b+1 ≤ 2*b+2; omega)

theorem even_next_disjoint (hb : b < h) : Disjoint (Aeven n S hp hb) (Anext n S hp hb) := by
  apply slots_disjoint
  intro he
  have hv := congrArg Fin.val he
  change 2*b+1 = 2*b+2 at hv
  omega

section Occupied

variable (old : GoodPrefix hp U seed b hb.le)

/-- The greedy coloring uses `2*b+3` colors: up to `2*b+1` rightward edges
from completed copies and one from the seed forest. Empty classes are allowed. -/
theorem color_exists : ∃ c : Fin n → Fin (2*b+3),
    ∀ v ∈ Wnext n S hp hb, ∀ w ∈ Wnext n S hp hb, old.occupied.Adj v w → c v ≠ c w := by
  apply exists_rightWeight_coloring _ _ (2*b+2)
  intro v hv
  exact old.occupied_right_le v (even_subset_active hb (next_subset_even hb hv))

private theorem seed_eq_reserve {i : Fin h} {v : Fin n} (hi : v ∈ seed.image i)
    (hA : v ∈ allSlots n (univ \ S).card) : v = seed.reserve i := by
  have h := mem_inter.mpr ⟨hi, hA⟩
  rwa [seed.only_reserve, mem_singleton] at h

/-- No seed fragment can create an edge inside the full reserve: its image
meets the global reserve in a single point. -/
theorem occupied_reserves_independent (x : Fin n) (hx : x ∈ reserves n S b)
    (y : Fin n) (hy : y ∈ reserves n S b) : ¬ old.occupied.Adj x y := by
  intro hxy
  rcases (sup_adj _ _ _ _).mp hxy with hprev | hseed
  · exact old.safe x hx y (Or.inr hy) hprev
  · obtain ⟨i, hi⟩ := iSup_adj.mp hseed
    obtain ⟨hxi, hyi⟩ := seed.endpoints hi
    exact hi.ne ((seed_eq_reserve hxi (reserves_subset_allSlots b hx)).trans
      (seed_eq_reserve hyi (reserves_subset_allSlots b hy)).symm)

/-- Only the designated reserve point of a seed piece can give an occupied
edge from a future reserve to a retained center. -/
theorem occupied_cross_except_seed (a : Fin n) (ha : a ∈ reserves n S b)
    (w : Fin n) (hw : w ∈ Weven n S hp hb) (hadj : old.occupied.Adj a w) :
    ∃ i : Fin h, a = seed.reserve i ∧ (seed.mapped i).Adj a w := by
  rcases (sup_adj _ _ _ _).mp hadj with hprev | hseed
  · exact (old.safe a ha w (Or.inl (even_subset_active hb hw)) hprev).elim
  · obtain ⟨i, h⟩ := iSup_adj.mp hseed
    exact ⟨i, seed_eq_reserve (seed.endpoints h).1 (reserves_subset_allSlots b ha), h⟩

/-- On the odd stage's center set, even the current seed's own slot is safe:
its seed only covers disappearing centers and outside vertices. -/
theorem even_slot_safe : PairRemainder.ReserveSafe old.occupied (Wnext n S hp hb) (Aeven n S hp hb) := by
  intro a ha w hw hadj
  rcases hw with hw | hw
  · obtain ⟨i, hai, hseed⟩ := occupied_cross_except_seed old a (even_subset_reserves hb ha) w
      (next_subset_even hb hw) hadj
    have hi : i = (⟨b, hb⟩ : Fin h) := by
      by_contra he
      have hd := slots_disjoint (n := n) (show even hp ⟨b, hb⟩ ≠ even hp i from fun e => by
        have hv := congrArg Fin.val e
        change 2*b+1 = 2*i.val+1 at hv
        exact he (Fin.ext (by change i.val = b; omega)))
      exact (Finset.disjoint_left.mp hd ha (hai.symm ▸ seed.reserve_mem i))
    subst i
    rcases mem_union.mp (seed.within _ (seed.endpoints hseed).2) with hW | hX
    · exact (mem_sdiff.mp hW).2 hw
    · exact (Finset.disjoint_left.mp (next_disjoint_outside hb)) hw hX
  · exact occupied_reserves_independent (hb := hb) old a (even_subset_reserves hb ha) w (even_subset_reserves hb hw) hadj

/-- Odd slots contain no point of any seed piece. -/
theorem next_slot_safe : PairRemainder.ReserveSafe old.occupied (Weven n S hp hb) (Anext n S hp hb) := by
  intro a ha w hw h
  rcases hw with hw | hw
  · obtain ⟨i, hai, _⟩ := occupied_cross_except_seed old a (next_subset_reserves hb ha) w hw h
    have he : next hp ⟨b, hb⟩ ≠ even hp i := by
      intro e
      have hv := congrArg Fin.val e
      change 2*b+2 = 2*i.val+1 at hv
      omega
    exact (Finset.disjoint_left.mp (slots_disjoint he)) ha (hai.symm ▸ seed.reserve_mem i)
  · exact occupied_reserves_independent (hb := hb) old a (next_subset_reserves hb ha) w (next_subset_reserves hb hw) h

/-- The protected threshold is high enough for handshaking and no future slot
is high, by the stronger reserve F6 invariant. -/
theorem high_cross_bounds (hs : S.card = 2*h+1) (fit : OrderedScale.D*S.card ≤ n)
    (hT : ∀ i : StarCompletion.PathIndex S, (U (kind n S i)).IsTree) :
    let q := n/100 - 2*(n/OrderedScale.L)
    (highCross old.occupied (outside n S) q).card ≤ 400*(2*b+2) ∧
      Disjoint (highCross old.occupied (outside n S) q) (reserves n S b) := by
  intro q
  have room := OrderedScale.pair_threshold_room (by omega : 0 < S.card) fit (show 2*b+1 ≤ S.card by omega)
  have sc : 4*S.card ≤ n := by dsimp [OrderedScale.D] at fit; omega
  have he := (PairC3.prefix_ready hb old hs (by omega) hT).edges
  have bound : old.occupied.edgeFinset.card ≤ (2*b+2)*n := by
    simp only [edge_card_eq_ncard] at he ⊢
    rw [show 2*b+2 = (2*b+1)+1 by omega, Nat.add_mul]
    omega
  exact ⟨highCross_card _ _ _ (pair_threshold_ge _ _ (by omega))
      (by simpa only [edge_card_eq_ncard] using bound),
    highCross_disjoint_reserve _ _ _ _ _ room old.reserveF6⟩

noncomputable abbrev Xhigh := highCross old.occupied (outside n S) (n/100 - 2*(n/OrderedScale.L))

/-- Data for both ordered end calls and the subsequent class-based
remainder calls, extracted from the actual occupied prefix. -/
structure HostReady where
  color : Fin n → Fin (2*b+3)
  proper : ∀ v ∈ Wnext n S hp hb, ∀ w ∈ Wnext n S hp hb, old.occupied.Adj v w → color v ≠ color w
  nextSubset : Wnext n S hp hb ⊆ Weven n S hp hb
  nextOutside : Disjoint (Wnext n S hp hb) (outside n S)
  before : ∀ w ∈ Weven n S hp hb, ∀ x ∈ outside n S, w < x
  outsideCard : S.card + (outside n S).card = n
  allSlotsOutside : allSlots n (univ \ S).card ⊆ outside n S
  allSlotsCard : (allSlots n (univ \ S).card).card = 20*S.card
  evenSlotCard : (Aeven n S hp hb).card = 20
  nextSlotCard : (Anext n S hp hb).card = 20
  currentSafe : PairRemainder.ReserveSafe old.occupied (Wnext n S hp hb) (Aeven n S hp hb ∪ Anext n S hp hb)
  highCard : (Xhigh (hb := hb) old).card ≤ 400*S.card
  highDisjoint : Disjoint (Xhigh (hb := hb) old) (Aeven n S hp hb ∪ Anext n S hp hb)
  degree : ∀ v, old.occupied.degree v ≤ n/50

theorem ready (hs : S.card = 2*h+1) (fit : OrderedScale.D*S.card ≤ n)
    (hT : ∀ i : StarCompletion.PathIndex S, (U (kind n S i)).IsTree) : Nonempty (HostReady (hb := hb) old) := by
  have hn : S.card ≤ n := by dsimp [OrderedScale.D] at fit; omega
  have hslots : 21*(univ \ S).card ≤ n := by rw [hp, ← hs]; dsimp [OrderedScale.D] at fit; omega
  have h20 : 20*(univ \ S).card ≤ n := by omega
  have hax := allSlots_subset_outside (hs.trans hp.symm) hslots
  obtain ⟨c, hc⟩ := color_exists (hb := hb) old
  have hx : S.card + (outside n S).card = n := by
    rw [outside, card_band _ _ le_rfl]
    omega
  have ha : (allSlots n (univ \ S).card).card = 20*S.card := by
    rw [allSlots, card_band _ _ le_rfl]
    omega
  have hsafe : PairRemainder.ReserveSafe old.occupied (Wnext n S hp hb) (Aeven n S hp hb ∪ Anext n S hp hb) := by
    intro a ha w hw he
    rcases hw with hw | hw
    · rcases mem_union.mp ha with ha | ha
      · exact even_slot_safe (hb := hb) old a ha w (Or.inl hw) he
      · exact next_slot_safe (hb := hb) old a ha w (Or.inl (next_subset_even hb hw)) he
    · exact occupied_reserves_independent (hb := hb) old a
        ((union_subset (even_subset_reserves hb) (next_subset_reserves hb)) ha) w
        ((union_subset (even_subset_reserves hb) (next_subset_reserves hb)) hw) he
  obtain ⟨hh, hhigh⟩ := high_cross_bounds (hb := hb) old hs fit hT
  refine ⟨⟨c, hc, next_subset_even hb,
    next_disjoint_outside hb, ?_, hx, hax, ha, slots_card h20 _,
    slots_card h20 _, hsafe, hh.trans (by omega),
    hhigh.mono_right (union_subset (even_subset_reserves hb) (next_subset_reserves hb)),
    ?_⟩⟩
  · intro w hw x hx
    exact (mem_band.mp hw).2.trans_le (mem_band.mp hx).1
  · intro v
    have h := GoodTerminal.degree_le_crossDegree_add old.occupied hn v
    simp only [degree_eq_ncard] at h ⊢
    have hf : crossDegree old.occupied (outside n S) v ≤ n/100+2*(2*b+1) := old.globalF6 v
    dsimp [OrderedScale.D] at fit
    omega

end Occupied

end Erdos743.PrefixHost47

/- Instantiate the three ordered end embeddings at an actual ranked prefix. -/

namespace Erdos743.RankedPlacements

open Finset SimpleGraph OrderedLayout InitialRanked GoodSequence PrefixHost47
open Largest743.OrderedStage
open scoped Classical

private theorem regular_size {m t : ℕ} (h : 2*m < t ∧ t ≤ 2*(2*m)) : m < t ∧ t ≤ 4*m := by omega

/-- The three fresh maps for the actual next pair, retaining the initial even
fragment. The prefix's chosen coloring is shared with the remainder hosts. -/
theorem place {n s h b : ℕ} {S : Finset (Fin (2*s))}
    {hp : (univ \ S).card = 2*h+1} {U : Family}
    (src : RankedInput.Sources n s h S hp U)
    (hcard : S.card = s) (hodd : s = 2*h+1) (fit : OrderedScale.D*s ≤ n) (hb : b < h)
    (old : GoodPrefix hp U src.seed b hb.le) (hr : HostReady (hb := hb) old) :
    Nonempty (PairEnds47.Placements old.occupied (Weven n S hp hb) (Wnext n S hp hb)
      (outside n S) (allSlots n (univ \ S).card) (Aeven n S hp hb) (Anext n S hp hb)
      (Xhigh (hb := hb) old) hr.color (src.seed.split ⟨b,hb⟩)
      (src.oddEnds ⟨b,hb⟩) (src.seed.embed ⟨b,hb⟩)) := by
  classical
  let i : Fin h := ⟨b,hb⟩
  have hn : S.card ≤ n := by rw [hcard]; dsimp [OrderedScale.D] at fit; omega
  have hpSize : (univ \ S).card = s := hp.trans hodd.symm
  have hWeven : (Weven n S hp hb).card ≤ s := by
    calc
      _ ≤ (band n 0 S.card).card := card_le_card (by
        intro v hv
        exact mem_band.mpr ⟨Nat.zero_le _, (mem_band.mp hv).2⟩)
      _ = s := by rw [card_band _ _ hn, Nat.sub_zero, hcard]
  have hblock : (block n S hp i).card ≤ s := (card_le_card sdiff_subset).trans hWeven
  have hFirst : (src.seed.split i).first.card ≤ 4*s := by
    have h := (src.seed.sizes i).first.2
    change (src.seed.split i).first.card ≤ 2*((block n S hp i).card+1) at h
    omega
  have hSecond : s < (src.seed.split i).second.card ∧ (src.seed.split i).second.card ≤ 4*s := by
    have h := regular_size (m := (univ \ S).card) (src.seed.sizes i).second
    omega
  have hBudget : 432*s+8*s ≤ n/100 := by dsimp [OrderedScale.D] at fit; omega
  have hRight (v : Fin n) : rightDegree (src.seed.mapped i) v ≤ 1 :=
    (rightDegree_mono (src.seed.mapped i) src.seed.forest v (le_iSup src.seed.mapped i)).trans
      (src.seed.right_card_le v)
  refine PairEnds47.place old.occupied (Weven n S hp hb) (Wnext n S hp hb)
    (outside n S) (allSlots n (univ \ S).card) (Aeven n S hp hb) (Anext n S hp hb)
    (Xhigh (hb := hb) old) hr.color (src.seed.split i) (src.oddEnds i) (src.seed.embed i)
    s (n/50) hr.nextSubset hWeven ?_ hr.before hr.proper hr.allSlotsOutside ?_
    (slots_subset_allSlots _) (slots_subset_allSlots _) hr.evenSlotCard hr.nextSlotCard
    (even_next_disjoint hb) hr.currentSafe (filter_subset _ _) ?_ hr.highDisjoint hBudget le_rfl ?_
    hFirst hSecond (regular_size (src.oddSize i).first) (regular_size (src.oddSize i).second)
    ?_ ?_ ?_ ?_ ?_
  · simpa only [hcard, add_comm] using hr.outsideCard
  · exact hr.allSlotsCard.trans_le (by rw [hcard])
  · exact hr.highCard.trans (by rw [hcard])
  · intro v
    simpa only [degree_eq_ncard] using hr.degree v
  · intro v _
    change rightDegree (src.seed.mapped i) v ≤ 1
    exact hRight v
  · exact src.seed.within i
  · exact src.seed.covers i
  · exact src.seed.only_reserve i
  · exact src.seed.reserve_mem i

end Erdos743.RankedPlacements

/- The hypotheses of Lemma 4.2 for each prepared remainder in Section 4.7. -/

namespace Erdos743.PairHost42

open Finset SimpleGraph PairRemainder OrderedLayout
open scoped Classical BigOperators

variable {n s r q m : ℕ} {H : SimpleGraph (Fin n)}

/-- Ordering and cardinality follow because each retained class is a subset
of the corresponding class of the old coloring. -/
structure Classes (W : Fin (q+3) → Finset (Fin n)) (X : Finset (Fin n)) (s : ℕ) : Prop where
  mass : (∑ i, (W i).card) ≤ s
  disjoint : Pairwise fun i j => Disjoint (W i) (W j)
  order : ∀ i, ∀ v ∈ W i, ∀ x ∈ X, v < x

private theorem classes {S : Finset (Fin r)} (hs : S.card = s) (fit : s ≤ n)
    (Wnext : Finset (Fin n)) (hnext : Wnext ⊆ band n 0 s) (c : Fin n → Fin (q+3))
    (W : Fin (q+3) → Finset (Fin n)) (hW : ∀ j, W j ⊆ cls Wnext c j) :
    Classes W (outside n S) s := by
  have hpair : Pairwise fun i j => Disjoint (W i) (W j) := by
    intro i j hij
    exact Finset.disjoint_left.mpr fun v hi hj =>
      hij ((mem_cls.mp (hW i hi)).2.symm.trans (mem_cls.mp (hW j hj)).2)
  have hsup : univ.biUnion W ⊆ band n 0 s := by
    intro v hv
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv
    exact hnext (mem_cls.mp (hW j hj)).1
  refine ⟨?_, hpair, ?_⟩
  · rw [← card_biUnion (fun i _ j _ ne => hpair ne)]
    exact (card_le_card hsup).trans_eq (by rw [card_band 0 s fit, Nat.sub_zero])
  · intro i v hv x hx
    have hv' := (mem_band.mp (hnext (mem_cls.mp (hW i hv)).1)).2
    have hx' := (mem_band.mp hx).1
    rw [hs] at hx'
    exact hv'.trans_le hx'

theorem layout_slots {S : Finset (Fin r)} (hs : S.card = s) (fit : 21*s ≤ n) :
    allSlots n s ⊆ outside n S ∧ (allSlots n s).card ≤ 20*s := by
  refine ⟨?_, ?_⟩
  · intro v hv
    have h := (mem_band.mp hv).1
    exact mem_band.mpr ⟨by omega, v.isLt⟩
  · rw [allSlots, card_band _ _ le_rfl]
    omega

open ActualCover42 in
noncomputable def make [DecidableRel H.Adj]
    (S : Finset (Fin r)) (hs : S.card = s) (fit : OrderedScale.D*s ≤ n)
    (hn : 2*OrderedScale.L ≤ n) (hstage : q+3 ≤ s)
    {W E deleted B K Wnext : Finset (Fin n)}
    (p : Hosts W (outside n S) E deleted B K m)
    {c : Fin n → Fin (q+3)} (hnext : Wnext ⊆ band n 0 s)
    (Wclass : Fin (q+3) → Finset (Fin n)) (hclass : ∀ j, Wclass j ⊆ cls Wnext c j)
    (hclasses : univ.biUnion Wclass = W \ (E ∪ deleted))
    (hC1 : ReserveSafe H (W \ (E ∪ deleted)) p.Aminus)
    (hC2 : ∀ j, ClassReady H (Wclass j)) (hC3 : PairC3.Ready H s (univ.biUnion Wclass)) :
    Host H s (q+3) :=
  let hc := classes hs (by dsimp [OrderedScale.D] at fit; omega) Wnext hnext c Wclass hclass
  {
  W := Wclass
  X := p.Xminus
  Xall := outside n S
  assist := p.Aminus
  slots := allSlots n s
  nlarge := hn
  scale := fit
  classes := hstage
  class_mass := hc.mass
  disjoint_classes := hc.disjoint
  X_subset := p.bulk_subset
  assist_subset := p.reserve_available
  assist_card := p.reserve_card
  slots_subset := (layout_slots hs (by dsimp [OrderedScale.D] at fit; omega)).1
  slots_card := (layout_slots hs (by dsimp [OrderedScale.D] at fit; omega)).2
  order := hc.order
  degree := by simpa only [degree_eq_ncard] using hC3.degree
  edges := by simpa only [edge_card_eq_ncard] using hC3.edges
  assist_cross := by
    intro j w hw a ha he
    exact hC1 a ha w (Or.inl (hclasses ▸ mem_biUnion.mpr ⟨j, mem_univ j, hw⟩)) he.symm
  assist_independent := fun a ha b hb => hC1 a ha b (Or.inr hb)
  coloring := fun j => Classical.choice (hC2 j).colorable
  least_isolated := fun j => (hC2 j).first_isolated
  early_degree := by
    intro j v hv
    simpa only [degree_eq_ncard] using hC3.early v (mem_biUnion.mpr ⟨j, mem_univ j, hv⟩)
  }

theorem occupied_card_le {k : ℕ} {T : SimpleGraph (Fin k)}
    (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (h₁ : D.first.card ≤ 4*s) (h₂ : D.second.card ≤ 4*s) :
    (occupied D f).card ≤ 8*s := by
  have hb : (occupied D f).card ≤ D.first.card + D.second.card := by
    simpa [occupied] using card_union_le D.first D.second
  omega

end Erdos743.PairHost42

/- The two trimmed host pools at the actual ranks of a good prefix. -/

namespace Erdos743.RankedPools

open Finset SimpleGraph GoodSequence PrefixHost47 OrderedLayout PairRemainder RankedInput InitialRanked
open scoped Classical

variable {n s h b : ℕ} {S : Finset (Fin (2*s))} {hp : (univ \ S).card = 2*h+1}
variable {U : Family} {hb : b < h} (src : Sources n s h S hp U)
variable (old : GoodPrefix hp U src.seed b hb.le) (hr : HostReady (hb := hb) old)
variable (P : PairEnds47.Placements old.occupied (Weven n S hp hb) (Wnext n S hp hb) (outside n S)
  (allSlots n (univ \ S).card) (Aeven n S hp hb) (Anext n S hp hb) (Xhigh (hb := hb) old) hr.color
  (src.seed.split ⟨b,hb⟩) (src.oddEnds ⟨b,hb⟩) (src.seed.embed ⟨b,hb⟩))

structure Data where
  even : Hosts (Weven n S hp hb) (outside n S) (occupied _ P.even.combined) (evenDeleted (Wnext n S hp hb) hr.color) (Aeven n S hp hb)
    (connectors _ P.even.combined) (src.seed.split ⟨b,hb⟩).remainder.card
  odd : Hosts (Wnext n S hp hb) (outside n S) (occupied _ P.odd.combined) (oddDeleted (Wnext n S hp hb) hr.color) (Anext n S hp hb)
    (connectors _ P.odd.combined) (src.oddEnds ⟨b,hb⟩).remainder.card
  evenCover : univ.biUnion (evenClass (Wnext n S hp hb) hr.color) = Weven n S hp hb \ (occupied _ P.even.combined ∪ evenDeleted (Wnext n S hp hb) hr.color)
  oddCover : univ.biUnion (oddClass (Wnext n S hp hb) hr.color) = Wnext n S hp hb \ (occupied _ P.odd.combined ∪ oddDeleted (Wnext n S hp hb) hr.color)

lemma prepare (hc : S.card = s) (oh : s = 2*h+1) (fit : OrderedScale.D*s ≤ n) : Nonempty (Data src old hr P) := by
  let i : Fin h := ⟨b,hb⟩
  have pc : (univ \ S).card = s := hp.trans oh.symm
  have eqn := hc.trans pc.symm
  have hrank : 2*s ≤ n := by dsimp [OrderedScale.D] at fit; omega
  have enough : 20*(univ \ S).card ≤ n := by dsimp [OrderedScale.D] at fit; omega
  obtain ⟨a₁,a₂⟩ := PairC3.ranked_even_end_sizes src.seed eqn (by omega) i
  obtain ⟨b₁,b₂⟩ := PairC3.odd_end_sizes (src.oddSize i)
  have esize := PairHost42.occupied_card_le (src.seed.split i) P.even.combined
    (s := S.card) (by dsimp [i] at a₁ ⊢; omega) a₂
  have osize := PairHost42.occupied_card_le (src.oddEnds i) P.odd.combined (s := S.card)
    (by rwa [hc]) (by rwa [hc])
  have room (E : Finset (Fin n)) (hE : E.card ≤ 8*S.card) (l : ℕ) (hl : l ≤ S.card) :
      E.card + 16 + l ≤ (outside n S).card := by
    rw [outside, card_band _ _ le_rfl]; dsimp [OrderedScale.D] at fit; omega
  have eDel := evenDeleted_subset (Wnext n S hp hb) hr.color
  have oDel := oddDeleted_subset (Wnext n S hp hb) hr.color
  obtain ⟨⟨e⟩,ce⟩ := PairRemainder.prepare enough (InitialRanked.even hp i) (src.seed.split i) P.even.combined (2*b+1)
    (even_disjoint_outside hb) (by simpa only [Fintype.card_fin] using even_size (n := n) (S := S) (hp := hp) hb hrank)
    P.evenImage P.evenCovers (evenCovered_allowed hr.nextSubset)
    (eDel.trans hr.nextSubset) (evenDeleted_card _ _)
    ((slots_subset_allSlots _).trans hr.allSlotsOutside) P.evenPins P.evenUsed (room _ esize _ (by omega))
  obtain ⟨⟨o⟩,co⟩ := PairRemainder.prepare enough (InitialRanked.next hp i) (src.oddEnds i) P.odd.combined (2*b+2)
    (next_disjoint_outside hb) (by simpa only [Fintype.card_fin] using next_size (n := n) (S := S) (hp := hp) hb hrank)
    P.oddImage P.oddCovers oddCovered_allowed oDel (oddDeleted_card _ _)
    ((slots_subset_allSlots _).trans hr.allSlotsOutside)
    P.oddPins P.oddUsed (room _ osize _ (by omega))
  exact ⟨⟨e,o,evenClasses_cover _ _ _ _ hr.nextSubset ce,oddClasses_cover _ _ _ co⟩⟩

end Erdos743.RankedPools

/- The heavy vertex and the leaf attachment counts in the many-leaf embedding. -/

namespace Erdos743.LeafRoot

open SimpleGraph
open scoped BigOperators Classical

variable {V : Type*} [Fintype V] (T : SimpleGraph V)

lemma core_tree (ht : T.IsTree) (S : Set V) (hs : S.Nonempty)
    (hdeg : ∀ v ∉ S, T.degree v = 1) : (T.induce S).IsTree := by
  let _ : Nonempty S := hs.to_subtype
  refine { preconnected := ht.preconnected.induce_of_degree_eq_one ?_, isAcyclic := ht.isAcyclic.induce S }
  intro v hv x hx y hy
  exact (degree_eq_one_iff_existsUnique_adj.mp (hdeg v hv)).unique hx hy

/-- Adjacent leaves form a whole connected component, so a tree of order at least three has no such edge. -/
theorem no_adjacent_leaves (ht : T.IsTree) (hn : 3 ≤ Fintype.card V) {v w : V} (e : T.Adj v w)
    (hv : T.degree v = 1) (hw : T.degree w = 1) : False := by
  classical
  have all : (Finset.univ : Finset V) ⊆ {v,w} := by
    intro x _
    change x ∈ ({v,w} : Finset V)
    simp only [Finset.mem_insert,Finset.mem_singleton]
    have path := (reachable_iff_reflTransGen ..).mp (ht.preconnected v x)
    induction path with
    | refl => exact Or.inl rfl
    | tail _ h ih =>
      rcases ih (Finset.mem_univ _) with rfl | rfl
      · exact Or.inr ((degree_eq_one_iff_existsUnique_adj.mp hv).unique h e)
      · exact Or.inl ((degree_eq_one_iff_existsUnique_adj.mp hw).unique h e.symm)
  have h := (Finset.card_le_card all).trans (Finset.card_insert_le ..)
  simp only [Finset.card_univ, Finset.card_singleton] at h; omega

end Erdos743.LeafRoot

/- Source and connector preparation for Janzer–Montgomery Lemma 6.6. -/

namespace Erdos743.GapSource42

open SimpleGraph Set CoverEndSourcePrep CompleteEndSchedule
open scoped Classical BigOperators

variable {U V : Type*} {T : SimpleGraph U} {G : SimpleGraph V} {A S : Set U}

/-- The selected leaves of the actual induced source piece and its rooted core.
Every selected leaf is an unmarked ambient leaf, not merely a leaf of the piece. -/
structure Layout (T : SimpleGraph U) (A S : Set U) (ell : ℕ) where
  leaves : Finset S
  card_leaves : leaves.card = ell
  nonconnector : ∀ l : leaves, l.val.val ∈ nonconnectorLeaves T A S
  parent : leaves → IndependentFill.Core leaves
  parent_adj : ∀ l : leaves, T.Adj l.val.val (parent l).val.val
namespace Layout

variable {ell : ℕ} (D : Layout T A S ell)

abbrev Core := IndependentFill.Core D.leaves
abbrev coreGraph : SimpleGraph D.Core := (T.induce S).induce {x | x ∉ D.leaves}

@[simp] lemma card_leaf_type : Fintype.card D.leaves = ell := by
  rw [Fintype.card_coe, D.card_leaves]

lemma sole_parent {x : D.Core} {l : D.leaves} (h : T.Adj x.val.val l.val.val) :
    x = D.parent l := by
  obtain ⟨p, hp, hu⟩ := (D.nonconnector l).2.2
  exact Subtype.ext (Subtype.ext ((hu _ h.symm).trans (hu _ (D.parent_adj l)).symm))

lemma leaf_of_degree [Fintype S] (l : D.leaves) : (T.induce S).degree l.val = 1 :=
  SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    (((mem_nonconnectorLeaves_iff T l.val).mp (D.nonconnector l)).2)

lemma core_tree [Fintype S] (hT : (T.induce S).IsTree) : D.coreGraph.IsTree := by
  obtain ⟨v⟩ := hT.connected.nonempty
  have core : {x : S | x ∉ D.leaves}.Nonempty := by
    by_cases hv : v ∈ D.leaves
    · exact ⟨_,(D.parent ⟨v,hv⟩).property⟩
    · exact ⟨v,hv⟩
  apply LeafRoot.core_tree (T.induce S) hT _ core
  intro x hx
  exact D.leaf_of_degree ⟨x, Classical.not_not.mp hx⟩

lemma core_card [Fintype S] : Fintype.card D.Core ≤ Fintype.card S :=
  Fintype.card_le_of_injective (Subtype.val : D.Core → S) Subtype.val_injective

/-- Identify the original prescribed vertices inside the leaf-stripped source. -/
def connector : markedBoundary T A S ↪ D.Core where
  toFun x := ⟨⟨x.val,markedBoundary_subset T A S x.property⟩,fun h => (D.nonconnector ⟨_,h⟩).2.1 x.property⟩
  inj' _ _ eq := Subtype.ext (congrArg (fun z : D.Core => z.val.val) eq)

end Layout

/-- Select one ambient nonconnector leaf for each missing target. -/
theorem choose [Fintype S] (hT : (T.induce S).IsTree) (hS : 3 ≤ Fintype.card S)
    {ell : ℕ} (hleaves : ell ≤ leafCount T A S) : Nonempty (Layout T A S ell) := by
  classical
  let B : Set S := (Subtype.val : S → U) ⁻¹' nonconnectorLeaves T A S
  have hB : B.ncard = leafCount T A S := by
    exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective (fun v hv => ⟨⟨v,hv.1⟩,rfl⟩)
  obtain ⟨L, hLB, hL⟩ := Finset.exists_subset_card_eq
    (show ell ≤ B.toFinset.card by rwa [← Set.ncard_eq_toFinset_card' B, hB])
  have hleaf (l : L) : l.val.val ∈ nonconnectorLeaves T A S :=
    (show l.val ∈ B from Set.mem_toFinset.mp (hLB l.property))
  have hdeg (l : L) : (T.induce S).degree l.val = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      (((mem_nonconnectorLeaves_iff T l.val).mp (hleaf l)).2)
  choose p hp using fun l : L => (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hdeg l)).exists
  let parent (l : L) : IndependentFill.Core L := ⟨p l, fun h =>
    LeafRoot.no_adjacent_leaves (T.induce S) hT hS (hp l) (hdeg l) (hdeg ⟨p l, h⟩)⟩
  exact ⟨⟨L,hL,hleaf,parent,hp⟩⟩

theorem finish_filled [Fintype V] {ell : ℕ} (D : Layout T A S ell)
    (c : Partial T G (markedBoundary T A S)) (W Y : Set V)
    (hW : W.ncard = ell) (hWY : Disjoint W Y)
    (f : D.Core ↪ V) (hf : range f ⊆ Y)
    (hfadj : ∀ ⦃a b⦄, D.coreGraph.Adj a b → G.Adj (f a) (f b))
    (hpins : ∀ x : markedBoundary T A S, f (D.connector x) = c.map x)
    (g : D.leaves ↪ V) (hg : ∀ l, g l ∈ W)
    (hgadj : ∀ l, G.Adj (f (D.parent l)) (g l)) :
    ∃ F : Partial T G S, F.Extends c (markedBoundary_subset T A S) ∧
      range F.map ⊆ W ∪ Y ∧ W ⊆ range F.map ∧
      ∀ x, F.map x ∈ W → x.val ∈ nonconnectorLeaves T A S := by
  classical
  have cross (l : D.leaves) (x : D.Core) (e : (T.induce S).Adj l.val x.val) :
      G.Adj (g l) (f x) := by
    rw [D.sole_parent e.symm]
    exact (hgadj l).symm
  have indep (l r : D.leaves) (e : (T.induce S).Adj l.val r.val) : False := by
    have u := (D.nonconnector l).2.2
    have eq := u.unique (D.parent_adj l) e
    exact (D.parent l).property (Subtype.ext eq ▸ r.property)
  obtain ⟨F, hF, hL, edge⟩ := IndependentFill.join (T.induce S) G D.leaves f g
    (fun l h => Set.disjoint_left.mp hWY (hg l) (hf h)) hfadj cross indep
  refine ⟨⟨F, edge⟩, fun x => (hF (D.connector x)).trans (hpins x), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ D.leaves
    · exact Or.inl (hL ⟨x, hx⟩ ▸ hg ⟨x, hx⟩)
    · exact Or.inr (hF ⟨x, hx⟩ ▸ hf (mem_range_self (⟨x, hx⟩ : D.Core)))
  · intro w hw
    have hc : W.toFinset.card = Fintype.card D.leaves := by
      rw [← Set.ncard_eq_toFinset_card' W, hW, D.card_leaf_type]
    obtain ⟨l, hl⟩ := IndependentFill.covers g W.toFinset hc
      (fun l => Set.mem_toFinset.mpr (hg l)) w (Set.mem_toFinset.mpr hw)
    exact ⟨l.val, (hL l).trans hl⟩
  · intro x hx
    by_cases h : x ∈ D.leaves
    · exact D.nonconnector ⟨x, h⟩
    · exact (Set.disjoint_left.mp hWY hx
        (hF ⟨x, h⟩ ▸ hf (mem_range_self (⟨x, h⟩ : D.Core)))).elim

/-- The actual second piece of the source layout meets all size and connector
bounds of Lemma 6.6, and has one eligible source leaf for each prescribed gap. -/
theorem piece_source [Finite U] {I : Type*} [Fintype I] {m : I → ℕ} {n : ℕ}
    (L : SourceLayout T A n m) [Fintype L.F₂] (hT : T.IsTree) (hn : 3000 ≤ n)
    {ell : ℕ} (hleaves : ell ≤ leafCount T A L.F₂) :
    (T.induce L.F₂).IsTree ∧
      4 * Fintype.card L.F₂ ≤ n ∧ (markedBoundary T A L.F₂).ncard ≤ 2 ∧
      Nonempty (Layout T A L.F₂ ell) := by
  have hc : Fintype.card L.F₂ = L.F₂.ncard :=
    Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq _)
  have h₁ := L.size₂.1
  have h₂ := L.size₂.2
  change n ≤ 1000 * L.F₂.ncard at h₁
  change 100 * L.F₂.ncard ≤ n at h₂
  have ht : (T.induce L.F₂).IsTree :=
    ⟨L.pieces.connected 1, hT.isAcyclic.induce _⟩
  have hs : 3 ≤ Fintype.card L.F₂ := by omega
  exact ⟨ht, by omega, L.pieces.marked 1, choose ht hs hleaves⟩

end Erdos743.GapSource42

/- Simultaneously place the core and the leaves assigned to reserved gaps. -/

namespace Erdos743.ActualGap66

open SimpleGraph

variable {U : Type*} {T : SimpleGraph U} {A : Set U}

theorem gapPlacement [Finite U] {n s k : ℕ} {H : SimpleGraph (Fin n)}
    [DecidableRel H.Adj] (h : ActualCover42.Host H s k) (hT : T.IsTree) :
    ActualCover42.GapPlacement h T A := by
  classical
  intro L spare _ hSpareCard c W Y hWW hW hY hRoom hc hSpare
  have hn : 3000 ≤ Fintype.card (Fin n) := by
    have hl := h.nlarge
    norm_num [OrderedScale.L] at hl
    rw [Fintype.card_fin]
    omega
  let : Fintype L.F₂ := Fintype.ofFinite _
  obtain ⟨ht,size,marks,⟨D⟩⟩ := GapSource42.piece_source L hT hn hW
  let B := (Y ∩ (h.assist : Set (Fin n))).toFinset
  have three : 3 ≤ B.card := hSpareCard ▸ Finset.card_le_card (show spare ⊆ B from fun _ hv => Set.mem_toFinset.mpr (hSpare hv))
  have clique : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → Hᶜ.Adj u v := fun u hu v hv ne =>
    ⟨ne,h.assist_independent u (Set.mem_toFinset.mp hu).2 v (Set.mem_toFinset.mp hv).2⟩
  have sep : Disjoint W Y := Set.disjoint_left.mpr fun _ hw hy => Set.disjoint_left.mp h.early_disjoint (hWW hw) (h.X_subset (hY hy))
  have pins (x) (hx : x ∈ B) (w) (hw : w ∈ W.toFinset) : Hᶜ.Adj x w := by
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hWW (Set.mem_toFinset.mp hw))
    have hb := Set.mem_toFinset.mp hx
    exact ⟨(h.order i w hi _ (h.X_subset (hY hb.1))).ne.symm,fun adj => h.assist_cross i w hi _ hb.2 adj.symm⟩
  have budget : Fintype.card D.Core + 3*(n/50) + 2*(n/50) ≤ Y.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card']; have := D.core_card
    have size' := size.trans_eq (Fintype.card_fin n)
    have room : 5*n ≤ 6*Y.ncard := by simpa only [Fintype.card_fin] using hRoom
    omega
  have rows := SmallEnd.attachmentRows D.coreGraph Hᶜ H Y.toFinset W.toFinset 3 (n/50)
    (fun x y ne => (em (H.Adj x y)).symm.imp_left fun nh => ⟨ne,nh⟩) h.degree
    (Finset.disjoint_left.mpr fun v hy hw => Set.disjoint_left.mp sep (Set.mem_toFinset.mp hw) (Set.mem_toFinset.mp hy))
    (by omega) (fun _ => budget)
  let C := CoverEndSourcePrep.markedBoundary T A L.F₂
  let _ : Fintype C := Fintype.ofFinite _
  have sizeC : Fintype.card C + 1 ≤ 3 := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; change C.ncard ≤ 2 at marks; omega
  obtain ⟨f,keep,inY,fe,g,inW,ge⟩ := Attachment.anchored D.coreGraph (D.core_tree ht) Hᶜ Y.toFinset W.toFinset B 3 rows
    D.parent ((Set.ncard_eq_toFinset_card' W).symm.trans D.card_leaf_type.symm)
    D.connector c.map (fun i => Set.mem_toFinset.mpr (hc (Set.mem_range_self i))) sizeC three
    (fun _ hx => Set.mem_toFinset.mpr (Set.mem_toFinset.mp hx).1) clique pins
  exact GapSource42.finish_filled D c W Y rfl sep f (fun _ ⟨x,eq⟩ => eq ▸ Set.mem_toFinset.mp (inY x)) fe
    keep g (fun l => Set.mem_toFinset.mp (inW l)) ge

end Erdos743.ActualGap66

namespace Erdos743.PairConstructor

open Finset SimpleGraph GoodSequence OrderedLayout PairRemainder InitialRanked PairGlue
open scoped Classical

variable {n s k t j : ℕ} {T : SimpleGraph (Fin k)}
variable {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]

abbrev remainderTree (D : OrderedInitial.TwoEnds T) := T.induce (D.remainder : Set (Fin k))

def pinSet (D : OrderedInitial.TwoEnds T) : Set D.remainder :=
  {x | x.val ∈ ends D}

private def pinInto (D : OrderedInitial.TwoEnds T) : pinSet D ↪ ends D :=
  ⟨fun x => ⟨x.val.val, x.property⟩,
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : ends D => z.val) h))⟩

private theorem pinInto_mem (D : OrderedInitial.TwoEnds T) (x : pinSet D) :
    pinInto D x ∈ pins D := by
  have h := mem_inter.mpr ⟨x.property, x.val.property⟩
  rw [ends_inter_remainder D] at h
  obtain ⟨y, hy, he⟩ := mem_image.mp h
  exact (show y = pinInto D x from Subtype.ext he) ▸ hy

private theorem pin_card (D : OrderedInitial.TwoEnds T) : (pinSet D).ncard ≤ 2 := by
  let e : pinSet D ↪ pins D := ⟨fun x => ⟨pinInto D x, pinInto_mem D x⟩,
    fun _ _ h => (pinInto D).injective (congrArg Subtype.val h)⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hc := Fintype.card_le_of_injective e e.injective
  rw [Fintype.card_coe] at hc
  exact hc.trans ((card_insert_le _ _).trans_eq (by simp))

private def anchored (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n)
    (H : SimpleGraph (Fin n))
    (hsafe : ∀ u ∈ connectors D f, ∀ v ∈ connectors D f, ¬ H.Adj u v) :
    CompleteEndSchedule.Partial (remainderTree D) Hᶜ (pinSet D) where
  map := (pinInto D).trans f
  adj := fun {x y} h => ⟨fun he => h.ne (((pinInto D).trans f).injective he |> congrArg Subtype.val),
    hsafe _ (mem_map.mpr ⟨_, pinInto_mem D x, rfl⟩) _ (mem_map.mpr ⟨_, pinInto_mem D y, rfl⟩)⟩

structure Result (D : OrderedInitial.TwoEnds T) (f : ends D ↪ Fin n) (host : ActualCover42.Host H t j) where
  pins : CompleteEndSchedule.Partial (remainderTree D) Hᶜ (pinSet D)
  output : ActualCover42.Output host (remainderTree D) pins
  pieces : Maps (n := n) D
  rem : pieces.remainder = output.map
  fst : pieces.first = (firstInto D).trans f
  snd : pieces.second = (secondInto D).trans f

lemma Result.guarded {D : OrderedInitial.TwoEnds T} {f : ends D ↪ Fin n} {host : ActualCover42.Host H t j}
    (r : Result D f host) : r.pieces.remainderGraph ≤ Hᶜ := by
  rw [Maps.remainderGraph, r.rem]
  rintro _ _ ⟨_, _x, _y, h, rfl, rfl⟩
  exact r.output.adj h

lemma place (S : Finset (Fin (2*s))) (i : StarCompletion.PathIndex S) (U : Family)
    (D : OrderedInitial.TwoEnds (U (kind n S i))) (f : ends D ↪ Fin n)
    (host : ActualCover42.Host H t j) {W E X B : Finset (Fin n)}
    (pool : Hosts W X (occupied D f) E B (connectors D f) D.remainder.card)
    (classes : univ.biUnion host.W = W \ (occupied D f ∪ E))
    (hx : host.X = pool.Xminus) (ha : host.assist = pool.Aminus)
    (t_eq : t = s) (hs : 0 < s) (inputs : (U (kind n S i)).IsTree ∧
      (BarePaths.leafVertices (U (kind n S i))).card ≤ n/OrderedScale.L)
    (h₁ : D.first.card ≤ 4*s+2) (h₂ : D.second.card ≤ 4*s) : Nonempty (Result D f host) := by
  obtain ⟨lo,hi⟩ := PairC3.ranked_kind_bounds (n := n) S (s := s) rfl i
  obtain ⟨span, -, leaves⟩ := PairC3.remainder_source D f inputs.1
    (inputs.2.trans (Nat.le_add_right _ 2)) (t_eq ▸ hs) host.scale host.nlarge
    (by simpa only [Fintype.card_fin,t_eq] using lo) (by simpa using hi)
    (by rwa [t_eq]) (by rwa [t_eq])
  have pinAvail : connectors D f ⊆ host.assist := ha.symm ▸ pool.pins_kept
  let e := anchored D f H (fun u hu v hv => host.assist_independent u (pinAvail hu) v (pinAvail hv))
  have he : Set.range e.map ⊆ (host.assist : Set (Fin n)) := by
    rintro _ ⟨x, rfl⟩
    exact pinAvail (mem_map.mpr ⟨_, pinInto_mem D x, rfl⟩)
  have early : host.early = (↑(W \ (occupied D f ∪ E)) : Set (Fin n)) := by
    rw [← classes]
    ext x
    simp [ActualCover42.Host.early, ActualCover42.Host.blocks]
  obtain ⟨o⟩ := ActualCover42.embed_of_local host _ D.remainderTree (pin_card D) e he span
    (by rw [early, ← Finset.coe_union, Set.ncard_coe_finset, hx, pool.exact_size]
        exact (Fintype.card_coe _).symm.trans Nat.card_eq_fintype_card.symm)
    leaves (ActualGap66.gapPlacement host D.remainderTree)
  let x₁ : pinSet D := ⟨PairGlue.firstConnector D, (firstPin D).property⟩
  let x₂ : pinSet D := ⟨PairGlue.secondConnector D, (secondPin D).property⟩
  have h₁ : f (firstPin D) = o.map (PairGlue.firstConnector D) := (o.extends_seed x₁).symm
  have h₂ : f (secondPin D) = o.map (PairGlue.secondConnector D) := (o.extends_seed x₂).symm
  have hOnly : Set.range f ∩ Set.range o.map ⊆ {f (firstPin D), f (secondPin D)} := by
    intro v hv
    have hmem := hv.2
    rw [o.range_eq, early, hx, ← Finset.coe_union] at hmem
    have hm := mem_inter.mpr ⟨hmem, (mem_occupied _ _).mpr hv.1⟩
    rw [pool.no_other_overlap] at hm
    simpa [connectors, pins] using hm
  obtain ⟨p,hr,hf,hg⟩ := PairGlue.join f o.map h₁ h₂ hOnly
  exact ⟨⟨e,o,p,hr,hf,hg⟩⟩

end Erdos743.PairConstructor

/- Both F6 fields of a pair update, with charges on the actual prefix and the fixed seed forest. -/

namespace Erdos743.PairF6

open SimpleGraph Finset GoodSequence InitialRanked OrderedLayout OrderedGoodStep HostDegreeBudget
open Largest743.OrderedStage (TreeAssignment rightDegree)
open scoped Classical

variable {n r h b : ℕ} {S : Finset (Fin r)} {hp : (univ \ S).card = 2*h+1}
variable {U : Family} {seed : Initial n S hp U} {hb : b ≤ h}

abbrev threshold (n : ℕ) := n/100 - 2*(n/OrderedScale.L)

noncomputable abbrev watch (g : GoodPrefix hp U seed b hb) :=
  highCross g.occupied (outside n S) (threshold n) ∪ reserves n S (b+1)

lemma threshold_low (hn : 2*OrderedScale.L ≤ n) : n ≤ 200*threshold n := by
  apply pair_threshold_ge
  dsimp [OrderedScale.L] at hn ⊢; omega

lemma high_free (g : GoodPrefix hp U seed b hb) {s : ℕ} (hs : s = 2*h+1)
    (fit : OrderedScale.D*s ≤ n) :
    Disjoint (highCross g.occupied (outside n S) (threshold n)) (reserves n S b) := by
  exact highCross_disjoint_reserve _ _ _ (2*b+1) _
    (OrderedScale.pair_threshold_room (by omega : 0 < s) fit (show 2*b+1 ≤ s by omega)) g.reserveF6

lemma reserve_outside (hp : (univ \ S).card = 2*h+1)
    (hs : S.card = 2*h+1) (room : 21*(2*h+1) ≤ n) :
    reserves n S b ⊆ outside n S := by
  intro v hv
  have bound := (mem_band.mp hv).1
  change n - 20*(univ \ S).card + 20*(2*b+1) ≤ v.val at bound
  exact mem_band.mpr ⟨by omega,v.isLt⟩

lemma current_slots (i : Fin (univ \ S).card) (lo : 2*b+1 ≤ i.val) (hi : i.val < 2*b+3) :
    slots n (univ \ S).card i ⊆ reserves n S b ∧ Disjoint (reserves n S (b+1)) (slots n (univ \ S).card i) := by
  refine ⟨?_,disjoint_left.mpr ?_⟩
  · intro v hv
    have w := (mem_band.mp hv).1
    change n - 20*(univ \ S).card + 20*i.val ≤ v.val at w
    apply mem_band.mpr; exact ⟨by omega,v.isLt⟩
  · intro v hv hs
    have l := (mem_band.mp hv).1; have u := (mem_band.mp hs).2
    change n - 20*(univ \ S).card + 20*(2*(b+1)+1) ≤ v.val at l
    change v.val < n - 20*(univ \ S).card + 20*i.val + 20 at u
    omega

lemma watch_free (g : GoodPrefix hp U seed b hb) {s : ℕ} (hs : s = 2*h+1)
    (fit : OrderedScale.D*s ≤ n)
    (i : Fin (univ \ S).card) (lo : 2*b+1 ≤ i.val) (hi : i.val < 2*b+3) :
    Disjoint (watch g) (slots n (univ \ S).card i) := by
  obtain ⟨now,later⟩ := current_slots (n := n) i lo hi
  exact Finset.disjoint_union_left.mpr ⟨(high_free g hs fit).mono_right now,later⟩

lemma charges (g : GoodPrefix hp U seed b hb) (A B : SimpleGraph (Fin n))
    (whole : ∀ v, crossDegree A (outside n S) v + crossDegree B (outside n S) v ≤ 2*(n/OrderedScale.L)+4)
    (right : ∀ w ∈ band n 0 S.card, rightDegree (A ⊔ B) w ≤ 2)
    (freshA : ∀ v ∈ watch g, crossDegree (A \ g.occupied) (outside n S) v ≤ 2)
    (freshB : ∀ v ∈ watch g, crossDegree (B \ g.occupied) (outside n S) v ≤ 2) :
    (∀ v, crossDegree (g.occupied ⊔ A ⊔ B) (outside n S) v ≤ n/100+2*(2*(b+1)+1)) ∧
    (∀ v ∈ reserves n S (b+1), crossDegree (g.occupied ⊔ A ⊔ B) (outside n S) v ≤ n/200+2*(2*(b+1)+1)) := by
  let F := (A ⊔ B) \ g.occupied
  let X := outside n S
  have step (v) : crossDegree (g.occupied ⊔ A ⊔ B) X v ≤ crossDegree g.occupied X v + crossDegree F X v := by
    rw [show g.occupied ⊔ A ⊔ B = g.occupied ⊔ F by rw [sup_assoc, sup_sdiff_self]]
    exact crossDegree_sup_add ..
  have small (v) (hv : v ∈ watch g) : crossDegree F X v ≤ 4 := by
    dsimp only [F]; rw [sup_sdiff]
    exact (crossDegree_sup_add ..).trans (Nat.add_le_add (freshA v hv) (freshB v hv))
  refine ⟨fun v => (step v).trans ?_, fun v hv => (step v).trans ?_⟩
  · have prev := g.globalF6 v
    change crossDegree g.occupied X v ≤ _ at prev
    have bound : crossDegree F X v ≤ crossDegree (A ⊔ B) X v := crossDegree_mono sdiff_le X v
    by_cases early : v.val < S.card
    · have r := (cross_le_right (A ⊔ B) X v (fun w hw => early.trans_le (mem_band.mp hw).1)).trans
        (right v (mem_band.mpr ⟨Nat.zero_le _,early⟩))
      omega
    · by_cases hi : threshold n ≤ crossDegree g.occupied X v
      · have z := small v (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem_band.mpr ⟨by omega,v.isLt⟩,hi⟩))
        omega
      · have z := bound.trans ((crossDegree_sup_add ..).trans (whole v))
        dsimp only [threshold, OrderedScale.L] at hi z
        omega
  · have prev := g.reserveF6 v (reserves_anti (by omega : b ≤ b+1) hv)
    have z := small v (Finset.mem_union_right _ hv)
    change crossDegree g.occupied X v ≤ _ at prev
    omega

end Erdos743.PairF6

/- Supply the protected-source premise of the pair degree budget from a concrete remainder placement. -/

namespace Erdos743.PairWatch

open OrderedInitial GoodSequence OrderedLayout PairF6 SimpleGraph OrderedGoodStep HostDegreeBudget
open scoped Classical

variable {n r h b k t m : ℕ} {S : Finset (Fin r)} {hp : (Finset.univ \ S).card = 2*h+1}
variable {U : Family} {seed : Initial n S hp U} {hb : b ≤ h}
variable {T : SimpleGraph (Fin k)} {D : TwoEnds T}

lemma fresh (g : GoodPrefix hp U seed b hb) (hn : 2*OrderedScale.L ≤ n)
    (sc : S.card = 2*h+1) (room : 21*(2*h+1) ≤ n)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (sub : g.occupied ≤ H)
    (host : ActualCover42.Host H t m) {A : Set D.remainder}
    {e : CompleteEndSchedule.Partial (T.induce (D.remainder : Set _)) Hᶜ A}
    (out : ActualCover42.Output host _ e) (p : PairGlue.Maps (n := n) D) (same : p.remainder = out.map)
    (early : host.early ⊆ (band n 0 S.card : Set (Fin n)))
    (slots : reserves n S (b+1) ⊆ host.slots) (assist : Disjoint (watch g) host.assist)
    (second : Disjoint (Set.range p.second) (watch g : Set (Fin n)))
    (first : p.firstGraph ≤ g.occupied ∨ Disjoint (Set.range p.first) (watch g : Set (Fin n))) :
    ∀ v ∈ watch g, crossDegree (p.glued.mapped \ g.occupied) (outside n S) v ≤ 2 := by
  intro v hv
  have rem : (p.glued.mapped \ g.occupied).neighborSet v ⊆ p.remainderGraph.neighborSet v := by
    intro y hy
    obtain ⟨edge,unused⟩ := (sdiff_adj ..).mp hy
    rw [p.mapped_eq] at edge
    rcases edge with (hf | hs) | hr
    · exact (first.elim (fun old => unused (old hf)) (fun dis => Set.disjoint_left.mp dis (map_left_mem_range hf) hv)).elim
    · exact (Set.disjoint_left.mp second (map_left_mem_range hs) hv).elim
    · exact hr
  apply (crossDegree_le_degree ..).trans
  rw [degree_eq_ncard]
  apply (Set.ncard_le_ncard rem).trans
  rw [PairGlue.Maps.remainderGraph, same]
  by_cases hit : v ∈ Set.range out.map
  · obtain ⟨x,rfl⟩ := hit
    rw [neighborSet_map, Set.ncard_image_of_injective _ out.map.injective]
    apply (out.marked_degree x ?_).le
    have bulk : out.map x ∈ outside n S := (Finset.mem_union.mp hv).elim
      (fun h => (Finset.mem_filter.mp h).1) (fun h => reserve_outside hp sc room h)
    have loc := out.range_eq ▸ Set.mem_range_self (f := out.map) x
    have hx := loc.resolve_left (fun h => (mem_band.mp (early h)).2.not_ge (mem_band.mp bulk).1)
    simp only [Finset.mem_coe, ActualCover42.Host.marked, CoverForbidden.mem_marked, Fintype.card_fin, degree_eq_ncard]
    refine ⟨hx, fun ha => Finset.disjoint_left.mp assist hv ha, ?_⟩
    rcases Finset.mem_union.mp hv with hi | hl
    · left
      have hd := crossDegree_le_degree H (outside n S) (out.map x)
      rw [degree_eq_ncard] at hd
      exact (threshold_low hn).trans (Nat.mul_le_mul_left 200
        (((Finset.mem_filter.mp hi).2.trans (crossDegree_mono sub _ _)).trans hd))
    · exact Or.inr (slots hl)
  · rw [show ((T.induce (D.remainder : Set _)).map out.map).neighborSet v = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ edge => hit (map_left_mem_range edge), Set.ncard_empty]
    decide

end Erdos743.PairWatch

/- Rightward degree and deferred-reserve invariants for the two glued copies. -/

namespace Erdos743.PairRight

open SimpleGraph Finset OrderedInitial PairGlue PairRemainder CompleteEndSchedule
open Largest743.OrderedStage
open scoped Classical

variable {k n q : ℕ} {T : SimpleGraph (Fin k)} {D : TwoEnds T}

/-- No preimage means no rightward neighbour. -/
theorem rightDegree_off_range {U : Type*} (A : SimpleGraph U) (f : U ↪ Fin n)
    (v : Fin n) (hv : v ∉ Set.range f) : rightDegree (A.map f) v = 0 :=
  rightDegree_eq_zero fun _ h => hv (map_left_mem_range h)

variable (p : Maps (n := n) D)

/-- The occupied host points of the two end maps, before completing the remainder. -/
def endImage : Finset (Fin n) := univ.image p.first ∪ univ.image p.second

theorem mem_endImage {v : Fin n} : v ∈ endImage p ↔ v ∈ Set.range p.first ∨ v ∈ Set.range p.second := by
  simp [endImage, Set.mem_range]

/-- The occupied set from a combined end injection, in the equality form
returned by `PairConstructor.place`. -/
theorem endImage_eq_occupied (f : ends D ↪ Fin n)
    (h₁ : p.first = (firstInto D).trans f) (h₂ : p.second = (secondInto D).trans f) :
    endImage p = occupied D f := by
  rw [endImage, h₁, h₂, (⟨f⟩ : PairEnds47.Joined D).occupied_eq]
  simp only [PairEnds47.image, map_eq_image]

private theorem first_image_exclusive {v : Fin n} (h : v ∈ Set.range p.first)
    (hc : v ≠ p.first D.firstRoot) : v ∉ Set.range p.second ∧ v ∉ Set.range p.remainder := by
  obtain ⟨a, rfl⟩ := h
  constructor
  · rintro ⟨b, hb⟩
    have he := p.crossEnds a b hb.symm
    have ha : a.val ∈ D.second := by rw [he]; exact b.property
    have hi := (Finset.mem_inter.mp (D.endsInter (Finset.mem_inter.mpr ⟨a.property, ha⟩))).1
    exact hc (congrArg p.first (Subtype.ext (Finset.mem_singleton.mp hi)))
  · rintro ⟨r, hr⟩
    have he := p.crossFirst a r hr.symm
    have ha : a.val ∈ D.remainder := by rw [he]; exact r.property
    have hi := Finset.mem_inter.mpr ⟨a.property, ha⟩
    rw [D.firstInter] at hi
    exact hc (congrArg p.first (Subtype.ext (Finset.mem_singleton.mp hi)))

/-- On the terminal even block, each incident edge is already in the seed:
these points have nonconnector preimages in the first end. -/
theorem terminal_edges (Wcur Wnext : Finset (Fin n))
    (hseed : (↑(Wcur \ Wnext) : Set (Fin n)) ⊆ Set.range p.first)
    (hc : p.first D.firstRoot ∉ Wcur) :
    ∀ v ∈ Wcur \ Wnext, ∀ w, p.glued.mapped.Adj v w ↔ p.firstGraph.Adj v w := by
  intro v hv w
  have ho := first_image_exclusive p (hseed hv) (fun h => hc (h ▸ (mem_sdiff.mp hv).1))
  rw [p.mapped_eq, SimpleGraph.sup_adj, SimpleGraph.sup_adj]
  constructor
  · rintro ((h | h) | h)
    · exact h
    · exact (ho.1 (map_left_mem_range h)).elim
    · exact (ho.2 (map_left_mem_range h)).elim
  · intro h
    exact Or.inl (Or.inl h)

/-- The rightward information for one completed side, on its actual mapped tree. -/
structure SideBounds (A : SimpleGraph (Fin n)) (W part deleted special : Finset (Fin n)) : Prop where
  cap : ∀ v ∈ part, rightDegree A v ≤ if v ∈ special then 2 else 1
  omitted : ∀ v ∈ deleted, rightDegree A v = 0
  outside : ∀ v ∈ W, v ∉ part → rightDegree A v = 0

/-- At a vertex of `W`, only the ends or only the remainder can contribute:
its exact early pool excludes the end image and the designated deletions. -/
theorem completed_side (p : Maps (n := n) D) (f : ends D ↪ Fin n)
    {W part deleted special covered X : Finset (Fin n)}
    {s t : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (h : ActualCover42.Host H s t) {A : Set D.remainder}
    {e : Partial (T.induce (D.remainder : Set _)) Hᶜ A}
    (o : ActualCover42.Output h (T.induce (D.remainder : Set _)) e)
    (hmap : p.remainder = o.map)
    (h₁ : p.first = (firstInto D).trans f) (h₂ : p.second = (secondInto D).trans f)
    (pool : univ.biUnion h.W = part \ (occupied D f ∪ deleted))
    (hpart : part ⊆ W) (hdel : deleted ⊆ W) (hWX : Disjoint W X) (hX : h.X ⊆ X)
    (hEnds : occupied D f ⊆ covered ∪ X) (hCovered : covered ⊆ part \ deleted)
    (hRight : ∀ v ∈ covered, rightDegree (endGraph D f) v ≤ 1)
    (hmin : ∀ j v, v ∈ h.W j → (∀ w ∈ h.W j, v ≤ w) → v ∈ special) :
    SideBounds p.glued.mapped W part deleted special ∧ p.glued.image ⊆ (part \ deleted) ∪ X := by
  have early {v : Fin n} (hv : v ∈ h.early) : v ∈ part \ (occupied D f ∪ deleted) := by
    rw [← pool]
    simpa using hv
  have rem {v : Fin n} (hv : v ∈ Set.range p.remainder) : v ∈ h.early ∨ v ∈ h.X := by
    rwa [hmap, o.range_eq] at hv
  have occ := endImage_eq_occupied p f h₁ h₂
  have glued := p.mapped_eq_ends f h₁ h₂
  have inside : p.glued.image ⊆ (part \ deleted) ∪ X := by
    intro v hv
    change v ∈ (p.glued.image : Set (Fin n)) at hv
    rw [p.image_eq] at hv
    rcases hv with he | hr
    · exact union_subset_union hCovered Subset.rfl (hEnds (occ ▸ (mem_endImage p).mpr he))
    · exact (rem hr).elim (fun h => mem_union_left _ (mem_sdiff.mpr
        ⟨(mem_sdiff.mp (early h)).1, fun hd => (mem_sdiff.mp (early h)).2 (mem_union_right _ hd)⟩))
        (fun h => mem_union_right _ (hX h))
  have zero (v : Fin n) (hv : v ∈ W) (ha : v ∉ part \ deleted) :
      rightDegree p.glued.mapped v = 0 := by
    rw [p.glued.mapped_eq]
    apply rightDegree_off_range
    rintro ⟨u, rfl⟩
    have hi : p.glued.embed u ∈ p.glued.image := by
      rw [p.glued.image_eq]; exact mem_image_of_mem _ (mem_univ _)
    exact (mem_union.mp (inside hi)).elim ha (Finset.disjoint_left.mp hWX hv)
  refine ⟨⟨?_, fun v hv => zero v (hdel hv) (fun h => (mem_sdiff.mp h).2 hv),
    fun v hv hn => zero v hv (fun h => hn (mem_sdiff.mp h).1)⟩, inside⟩
  intro v hv
  have notX : v ∉ X := Finset.disjoint_left.mp hWX (hpart hv)
  have sum := rightDegree_sup_add (endGraph D f) p.remainderGraph v
  rw [← glued] at sum
  refine sum.trans ?_
  by_cases hr : v ∈ Set.range p.remainder
  · have hC := (rem hr).resolve_right fun hh => notX (hX hh)
    have noEnd : v ∉ occupied D f := fun he => (mem_sdiff.mp (early hC)).2 (mem_union_left _ he)
    rw [PairC3.end_right_off D f noEnd, Nat.zero_add]
    obtain ⟨u, rfl⟩ : v ∈ Set.range o.map := hmap ▸ hr
    rw [Maps.remainderGraph, hmap, PairEnds47.rightDegree_map_image]
    refine (o.right u hC).trans ?_
    unfold endCap
    split
    · rename_i hl
      obtain ⟨j, hj, hleast⟩ := hl
      simp [hmin j _ hj hleast]
    · split <;> decide
  · rw [Maps.remainderGraph, rightDegree_off_range _ p.remainder v hr, Nat.add_zero]
    exact (PairC3.end_right_on_left D f W X covered hWX hEnds hRight v (hpart hv)).trans
      (by split <;> decide)

/-- An exceptional point with cap two on one side is omitted on the other. -/
theorem pair_right_from_sides (A B : SimpleGraph (Fin n)) (W Wcur Wnext : Finset (Fin n))
    (c : Fin n → Fin (q+3))
    (he : SideBounds A W Wcur (evenDeleted Wnext c) (oddDeleted Wnext c))
    (ho : SideBounds B W Wnext (oddDeleted Wnext c) (evenDeleted Wnext c)) :
    ∀ v ∈ W, rightDegree (A ⊔ B) v ≤ 2 := by
  intro v hv
  have bound {G : SimpleGraph (Fin n)} {P D S : Finset (Fin n)} (side : SideBounds G W P D S) :
      rightDegree G v ≤ if v ∈ S then 2 else 1 := by
    by_cases hp : v ∈ P
    · exact side.cap v hp
    · rw [side.outside v hv hp]; exact Nat.zero_le _
  have ha := bound he
  have hb := bound ho
  have sum := rightDegree_sup_add A B v
  by_cases E : v ∈ evenDeleted Wnext c
  · simp only [if_pos E] at hb; have := he.omitted v E; omega
  · by_cases O : v ∈ oddDeleted Wnext c <;> simp_all [he.omitted,ho.omitted] <;> omega

/-- A disjoint reserved slot remains protected after both ends and the remainder. -/
theorem reserve_from_slot (f : ends D ↪ Fin n) (W F R : Finset (Fin n))
    {s t : ℕ} {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (h : ActualCover42.Host H s t) {A : Set D.remainder}
    {e : Partial (T.induce (D.remainder : Set _)) Hᶜ A}
    (o : ActualCover42.Output h (T.induce (D.remainder : Set _)) e)
    (rem : p.remainder = o.map) (fst : p.first = (firstInto D).trans f)
    (snd : p.second = (secondInto D).trans f)
    (available : F ⊆ h.slots) (sep : Disjoint F R) (assist : h.assist ⊆ R)
    (used : occupied D f ∩ h.slots ⊆ R)
    (hWX : Disjoint W h.Xall) (early : h.early ⊆ (W : Set (Fin n))) :
    PairRemainder.ReserveSafe p.glued.mapped W F := by
  have future {v : Fin n} (hv : v ∈ F) : v ∈ h.future :=
    mem_sdiff.mpr ⟨available hv, fun hh => Finset.disjoint_left.mp sep hv (assist hh)⟩
  have markedReserve {v : Fin n} (hv : v ∈ F) (hm : v ∈ Set.range o.map) : v ∈ h.protectedSlots := by
    rw [o.range_eq] at hm
    exact ⟨future hv,hm.resolve_left fun hh => Finset.disjoint_left.mp hWX (early hh) (h.slots_subset (available hv))⟩
  intro v hv w hw edge
  rw [p.mapped_eq_ends f fst snd, sup_adj] at edge
  rcases edge with edge | edge
  · exact Finset.disjoint_left.mp sep hv (used (mem_inter.mpr ⟨(endGraph_supported _ _ edge).1,available hv⟩))
  rw [Maps.remainderGraph, rem] at edge
  obtain ⟨a,b,hab,rfl,rfl⟩ := (map_adj _ _ _ _).mp edge
  have ha := markedReserve hv (Set.mem_range_self a)
  rcases hw with hw | hw
  · have hb : o.map b ∈ Set.range o.map := Set.mem_range_self b
    rw [o.range_eq] at hb
    exact o.reserve_no_W ha (hb.resolve_right fun hh => Finset.disjoint_left.mp hWX hw (h.X_subset hh)) hab
  · exact o.reserve_independent ha (markedReserve hw (Set.mem_range_self b)) hab

end Erdos743.PairRight

/- Protection and right-degree fields for a pair built from the actual end and remainder maps. -/

namespace Erdos743.PairUpdateTail

open Finset SimpleGraph OrderedInitial OrderedLayout InitialRanked GoodSequence PairRemainder
open PairF6 PairGlue PairEnds47 PrefixHost47
open Largest743.OrderedStage (rightDegree)
open scoped Classical

variable {n r h b : ℕ} {S : Finset (Fin r)} {hp : (univ \ S).card = 2*h+1}
variable {U : Family} {seed : Initial n S hp U} {hb : b < h}
variable {k : ℕ} {T : SimpleGraph (Fin k)} {D : TwoEnds T}

private theorem in_centers {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    (host : ActualCover42.Host H t m) (Xall : host.Xall = outside n S)
    (hs : S.card < n) : host.early ⊆ (band n 0 S.card : Set (Fin n)) := by
  let z : Fin n := ⟨S.card,hs⟩
  have hz : z ∈ host.Xall := Xall ▸ mem_band.mpr ⟨le_rfl,hs⟩
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact mem_band.mpr ⟨Nat.zero_le _,host.order i x hi z hz⟩

structure Side (old : GoodPrefix hp U seed b hb.le) (p : Maps (n := n) D) : Prop where
  fresh : ∀ v ∈ watch old, OrderedGoodStep.crossDegree (p.glued.mapped \ old.occupied) (outside n S) v ≤ 2
  reserve : PairRemainder.ReserveSafe p.glued.mapped (band n 0 S.card) (reserves n S (b+1))

lemma side (old : GoodPrefix hp U seed b hb.le) (sc : S.card = 2*h+1)
    (hn : 2*OrderedScale.L ≤ n) (fit : OrderedScale.D*S.card ≤ n)
    (i : Fin (univ \ S).card) (lo : 2*b+1 ≤ i.val) (hi : i.val < 2*b+3)
    {H : SimpleGraph (Fin n)} [DecidableRel H.Adj] (sub : old.occupied ≤ H)
    {t m : ℕ} (host : ActualCover42.Host H t m) (Xall : host.Xall = outside n S)
    (slots : host.slots = allSlots n (univ \ S).card) (assist : host.assist ⊆ OrderedLayout.slots n (univ \ S).card i)
    {A : Set D.remainder} {e : CompleteEndSchedule.Partial (T.induce (D.remainder : Set _)) Hᶜ A}
    (o : ActualCover42.Output host _ e) (p : Maps (n := n) D) (J : Joined (V := Fin n) D)
    (rem : p.remainder = o.map) (fst : p.first = (firstInto D).trans J.combined)
    (snd : p.second = (secondInto D).trans J.combined)
    (endSlot : occupied D J.combined ∩ allSlots n (univ \ S).card ⊆ OrderedLayout.slots n (univ \ S).card i)
    (noHigh : Disjoint (PairEnds47.image J.second) (Xhigh (hb := hb) old))
    (oldFirst : J.firstGraph ≤ old.occupied ∨ Disjoint (occupied D J.combined) (Xhigh (hb := hb) old)) :
    Side (hb := hb) old p := by
  have room : 21*(2*h+1) ≤ n := sc ▸ (Nat.mul_le_mul_right S.card (by decide : 21 ≤ OrderedScale.D)).trans fit
  have scfit : S.card < n := by omega
  have e₁ : p.first = J.first := fst
  have e₂ : p.second = J.second := snd
  have inW := in_centers host Xall scfit
  have dis := (current_slots (n := n) i lo hi).2
  have avoidSlot := (watch_free old sc fit i lo hi).mono_right assist
  have late : reserves n S (b+1) ⊆ host.slots := slots.symm ▸ reserves_subset_allSlots _
  have ends := PairRight.endImage_eq_occupied p J.combined fst snd
  have disEnds : Disjoint (reserves n S (b+1)) (PairRight.endImage p) :=
    Finset.disjoint_left.mpr fun x hx hy => Finset.disjoint_left.mp dis hx
      (endSlot (mem_inter.mpr ⟨ends ▸ hy,reserves_subset_allSlots _ hx⟩))
  have nor (x : Fin n) (hx : x ∈ PairRight.endImage p) : x ∉ reserves n S (b+1) :=
    fun h => Finset.disjoint_left.mp disEnds h hx
  refine ⟨PairWatch.fresh old hn sc room sub host o p rem inW late avoidSlot ?_ ?_,
    PairRight.reserve_from_slot p J.combined _ _ _ host o rem fst snd late dis assist (slots.symm ▸ endSlot) ?_ inW⟩
  · apply Set.disjoint_left.mpr; intro x hx hw
    rcases mem_union.mp hw with hh | hl
    · exact Finset.disjoint_left.mp noHigh ((PairEnds47.mem_image_iff ..).mpr (e₂ ▸ hx)) hh
    · exact nor x ((PairRight.mem_endImage p).mpr (Or.inr hx)) hl
  · rcases oldFirst with old | none
    · exact Or.inl (by simpa only [Maps.firstGraph,e₁] using old)
    · right; apply Set.disjoint_left.mpr; intro x hx hw
      have hit := (PairRight.mem_endImage p).mpr (Or.inl hx)
      exact (mem_union.mp hw).elim (fun hh => Finset.disjoint_left.mp none (ends ▸ hit) hh) (nor x hit)
  · rw [Xall]
    exact Finset.disjoint_left.mpr fun x hw hx => Nat.not_lt_of_ge (mem_band.mp hx).1 (mem_band.mp hw).2

end Erdos743.PairUpdateTail

/- Whole-tree rightward bounds for the actual §4.7 end placements. -/

namespace Erdos743.PairPlacedRight

open SimpleGraph Finset OrderedInitial PairGlue PairRemainder PairRight PairEnds47
open Largest743.OrderedStage CompleteEndSchedule
open scoped Classical

variable {n q k l : ℕ} {Te : SimpleGraph (Fin k)} {To : SimpleGraph (Fin l)}
variable {De : TwoEnds Te} {Do : TwoEnds To}
variable {H : SimpleGraph (Fin n)} {W₀ Weven Wnext X A Ae Ao Xhigh : Finset (Fin n)}
variable {c : Fin n → Fin (q+3)} {seed : De.first ↪ Fin n}

private theorem band_disjoint (h : ∀ w ∈ W₀, ∀ x ∈ X, w < x) : Disjoint W₀ X :=
  Finset.disjoint_left.mpr fun v hw hx => (lt_irrefl v) (h v hw v hx)

variable (P : Placements H Weven Wnext X A Ae Ao Xhigh c De Do seed)

/-- Terminal even vertices belong to the initial seed itself, not merely
somewhere among the combined placement's ends. No new edge is incident to them. -/
theorem terminal (p : Maps (n := n) De)
    (hfirst : p.first = (firstInto De).trans P.even.combined)
    (hSeedCover : Weven \ Wnext ⊆ image seed) (hAe : Ae ⊆ A) (hA : A ⊆ X)
    (hpart : Weven ⊆ W₀) (horder : ∀ v ∈ W₀, ∀ x ∈ X, v < x) :
    ∀ v ∈ Weven \ Wnext, ∀ w, p.glued.mapped.Adj v w → p.firstGraph.Adj v w := by
  have hs : p.first = seed := hfirst.trans P.even_first
  have hReserve : Ae ⊆ X := hAe.trans hA
  have hcov : (↑(Weven \ Wnext) : Set (Fin n)) ⊆ Set.range p.first := by
    rw [hs]
    exact fun v hv => (mem_image_iff seed v).mp (hSeedCover hv)
  have ha : p.first De.firstRoot ∈ Ae := by
    apply P.evenPins
    rw [P.even.pins_eq, hs, P.even_first]
    exact mem_insert_self _ _
  have hc : p.first De.firstRoot ∉ Weven := fun hv =>
    (Finset.disjoint_left.mp (band_disjoint horder)) (hpart hv) (hReserve ha)
  intro v hv w hadj
  exact (terminal_edges p Weven Wnext hcov hc v hv w).mp hadj

end Erdos743.PairPlacedRight

/- Actual old/future/pair edge-disjointness for one Section 4.7 update. -/
namespace Erdos743.PairUpdateEdges

open Finset SimpleGraph GoodSequence PairRemainder PairEnds47
open OrderedInitial InitialRanked InitialAssignments Largest743.OrderedStage
open scoped Classical

variable {n m h : ℕ} {S : Finset (Fin m)}
variable {hp : (univ \ S).card = 2*h+1} {U : GoodSequence.Family}
variable {src : GoodSequence.Initial n S hp U}
variable {b : ℕ} {hb₀ : b ≤ h} {hb : b < h}
variable (old : GoodSequence.GoodPrefix hp U src b hb₀)

private theorem seed_mapped_disjoint {i j : Fin h} (hij : i ≠ j) :
    Disjoint (src.mapped i) (src.mapped j) := by
  rw [SimpleGraph.disjoint_left]
  intro x y hxi hyj
  exact Finset.disjoint_left.mp (src.pair_disjoint i j hij) (src.endpoints hxi).1 (src.endpoints hyj).1

structure Edges (A : Copy n S U (even hp ⟨b,hb⟩)) (B : Copy n S U (next hp ⟨b,hb⟩)) : Prop where
  evenOld : Disjoint A.mapped old.completed
  oddOld : Disjoint B.mapped old.completed
  futureDisjoint : ∀ i : Fin h, b < i.val → Disjoint (A.mapped ⊔ B.mapped) (src.mapped i)
  pairDisjoint : Disjoint A.mapped B.mapped

open PairGlue in
theorem of_placements {t : ℕ} {W Wnext X A Ae Ao Xhigh : Finset (Fin n)} {c : Fin n → Fin (t+3)}
    (Do : TwoEnds (U (kind n S (next hp ⟨b,hb⟩))))
    (P : Placements old.occupied W Wnext X A Ae Ao Xhigh c (src.split ⟨b,hb⟩) Do (src.embed ⟨b,hb⟩))
    (p : Maps (n := n) (src.split ⟨b,hb⟩)) (q : Maps (n := n) Do)
    (f₁ : p.first = (firstInto _).trans P.even.combined) (g₁ : p.second = (secondInto _).trans P.even.combined)
    (f₂ : q.first = (firstInto _).trans P.odd.combined) (g₂ : q.second = (secondInto _).trans P.odd.combined)
    (er : p.remainderGraph ≤ (old.occupied ⊔ endGraph Do P.odd.combined)ᶜ)
    (orr : q.remainderGraph ≤ (old.occupied ⊔ p.glued.mapped)ᶜ) :
    Edges (hb := hb) old p.glued q.glued := by
  let i : Fin h := ⟨b,hb⟩
  have seedEq : p.firstGraph = src.mapped i := by
    rw [Maps.firstGraph, f₁.trans P.even_first]; rfl
  have eg : p.secondGraph = P.even.secondGraph := by rw [Maps.secondGraph, g₁]
  have og := q.mapped_eq_ends _ f₂ g₂
  have seedIn (j : Fin h) : src.mapped j ≤ old.occupied := (le_iSup src.mapped j).trans le_sup_right
  have eNew : p.secondGraph ⊔ p.remainderGraph ≤ old.occupiedᶜ :=
    sup_le (eg ▸ P.evenNew) (er.trans (compl_le_compl le_sup_left))
  have eAvoid {G : SimpleGraph (Fin n)} (hG : G ≤ old.occupied) (hSeed : Disjoint p.firstGraph G) :
      Disjoint p.glued.mapped G := by
    rw [p.mapped_eq, sup_assoc, disjoint_sup_left]
    exact ⟨hSeed, (le_compl_iff_disjoint_right.mp eNew).mono_right hG⟩
  have oAvoid : Disjoint q.glued.mapped old.occupied := by
    rw [og, disjoint_sup_left]
    exact ⟨le_compl_iff_disjoint_right.mp P.oddNew,
      le_compl_iff_disjoint_right.mp (orr.trans (compl_le_compl le_sup_left))⟩
  refine ⟨eAvoid le_sup_left (seedEq ▸ (old.futureDisjoint i le_rfl).symm),
    oAvoid.mono_right le_sup_left, ?_, ?_⟩
  · intro j hj
    rw [disjoint_sup_left]
    exact ⟨eAvoid (seedIn j) (seedEq ▸ seed_mapped_disjoint (by
      intro eq; exact (lt_irrefl b) (hj.trans_eq (congrArg Fin.val eq.symm)))), oAvoid.mono_right (seedIn j)⟩
  · rw [og, disjoint_sup_right]
    refine ⟨?_, (le_compl_iff_disjoint_right.mp (orr.trans (compl_le_compl le_sup_right))).symm⟩
    rw [p.mapped_eq_ends _ f₁ g₁, disjoint_sup_left]
    exact ⟨P.edgeDisjoint, le_compl_iff_disjoint_right.mp (er.trans (compl_le_compl le_sup_right))⟩

end Erdos743.PairUpdateEdges

/- The paired induction for the Janzer–Montgomery packing of the largest trees. -/

namespace Erdos743.Final743

open Finset SimpleGraph PrefixHost47 GoodSequence OrderedLayout InitialRanked PairRemainder PairConstructor
open PairGlue PairEnds47
open scoped Classical

section
variable {n s : ℕ} {S : Finset (Fin (2*s))} {U : Family}

private theorem degree (fit : OrderedScale.D*s ≤ n)
    (hnlarge : 2*OrderedScale.L ≤ n)
    (inputs : ∀ i : StarCompletion.PathIndex S,
      (U (kind n S i)).IsTree ∧
        (BarePaths.leafVertices (U (kind n S i))).card ≤ n/OrderedScale.L)
    (i : StarCompletion.PathIndex S) (u : Fin (kind n S i)) :
    (U (kind n S i)).degree u ≤ n/OrderedScale.L+2 := by
  have htree := (inputs i).1
  have hleaves := (inputs i).2
  have hsize : 1 < Fintype.card (Fin (kind n S i)) := by
    simp only [Fintype.card_fin]
    dsimp [kind]
    have hr := (OrderedH1.pathRank S i).isLt
    dsimp [OrderedScale.D, OrderedScale.L] at fit hnlarge
    omega
  exact PairC3.source_degree (U (kind n S i)) htree hsize
    (hleaves.trans (Nat.le_add_right _ _)) u

end

set_option maxHeartbeats 1600000 in
theorem extension : Outer743.PairExtension 0 := by
  intro n s h _ hn fit oh S hc hp U src inputs b hb old
  let i : Fin h := ⟨b,hb⟩
  let ie := InitialRanked.even hp i
  let io := InitialRanked.next hp i
  have pc : (univ \ S).card = s := hp.trans oh.symm
  have hs : 0 < s := by omega
  have trees (j : StarCompletion.PathIndex S) := (inputs j).1
  have scale : OrderedScale.D*S.card ≤ n := by rwa [hc]
  have cards : S.card = (univ \ S).card := hc.trans pc.symm
  obtain ⟨hr⟩ := PrefixHost47.ready (hb := hb) old (hc.trans oh) scale trees
  obtain ⟨P⟩ := RankedPlacements.place src hc oh fit hb old hr
  obtain ⟨d⟩ := RankedPools.prepare src old hr P hc oh fit
  have oldSeed : src.seed.mapped i ≤ old.occupied := (le_iSup src.seed.mapped i).trans le_sup_right
  have fSeed : (firstInto (src.seed.split i)).trans P.even.combined = src.seed.embed i :=
    P.even_first
  have seedIn : ((U (kind n S ie)).induce ((src.seed.split i).first : Set _)).map
      ((firstInto (src.seed.split i)).trans P.even.combined) ≤ old.occupied := by rw [fSeed]; exact oldSeed
  have ij : ie ≠ io := by
    intro eq; have z := congrArg Fin.val eq; change 2*b+1 = 2*b+2 at z; omega
  have retained : Weven n S hp hb \ (occupied _ P.even.combined ∪ evenDeleted (Wnext n S hp hb) hr.color)
      ⊆ Wnext n S hp hb := by
    rw [← d.evenCover]
    intro v hv
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hv
    exact (mem_cls.mp (evenClass_subset _ _ j hj)).1
  have eAssist := d.even.reserve_subset
  have oAssist := d.odd.reserve_subset
  have e1 := remainder_c1 (src.seed.split i) P.even.combined d.even eAssist
    (hr.currentSafe.mono retained subset_union_left) (by
      intro v hv w _ edge
      exact disjoint_left.mp (slots_disjoint ij) hv
        (P.oddSlot (mem_inter.mpr ⟨(endGraph_supported _ _ edge).1,slots_subset_allSlots ie hv⟩)))
  have e2 := classes_ready (src.seed.split i) P.even.combined old.occupied (endGraph _ P.odd.combined)
    hr.color hr.proper (evenClass_subset _ _) d.evenCover (endGraph_colorable _ _ (trees io))
    (fun {_ _} h => P.oddImage (endGraph_supported _ _ h).1)
    (disjoint_union_right.mpr ⟨oddDeleted_disjoint _ _, hr.nextOutside.mono_left (oddDeleted_subset _ _)⟩)
    (fun j _ => even_first_deleted_odd _ _ j)
  let W := band n 0 S.card
  have fitS : S.card ≤ n := by dsimp [OrderedScale.D] at scale; omega
  have full : W ∪ outside n S = univ := by ext x; simp [W, band, outside]; omega
  have mass : W.card ≤ s := by rw [card_band _ _ fitS, Nat.sub_zero, hc]
  have part := PairC3.future_subset_left (n := n) S ie
  have nextPart := hr.nextSubset.trans part
  have before (w : Fin n) (hw : w ∈ W) (x : Fin n) (hx : x ∈ outside n S) : w < x :=
    (mem_band.mp hw).2.trans_le (mem_band.mp hx).1
  have Wdis : Disjoint W (outside n S) := Finset.disjoint_left.mpr fun v hv hx => lt_irrefl v (before v hv v hx)
  have oldBounds : PairC3.Old old.occupied (outside n S) (Wnext n S hp hb) (2*b) s := by
    simpa only [hc] using PairC3.prefix_ready hb old (hc.trans oh) fitS trees
  have evsz := PairC3.ranked_even_end_sizes src.seed cards fitS i
  have odsz := PairC3.odd_end_sizes (src.oddSize i)
  have room : 16*s ≤ n := by dsimp [OrderedScale.D] at fit; omega
  have stage : 2*b+3 ≤ s := by omega
  have es := degree fit hn inputs ie
  have os := degree fit hn inputs io
  have oddEdges := Erdos743.edge_card_eq_ncard (endGraph (src.oddEnds i) P.odd.combined) ▸
    PairC3.end_edge_card (src.oddEnds i) P.odd.combined
  have e3 := PairC3.remainder_ready old.occupied (endGraph _ P.odd.combined) (src.seed.split i) P.even.combined
    full mass nextPart before fit hn le_rfl stage oldBounds d.evenCover (d.evenCover.symm ▸ retained)
    es (PairC3.end_degree_le _ _ os)
    (fun v hv => PairC3.end_right_on_left _ _ _ _ _ (Wdis.mono_left nextPart) P.oddImage P.oddRight v
      (mem_sdiff.mp hv).1) (PairC3.seeded_charge _ _ _ seedIn) oddEdges (by omega)
  have slotFit' : OrderedScale.D*(univ \ S).card ≤ n := pc.symm ▸ fit
  have classes : 2*b+3 ≤ (univ \ S).card := pc.symm ▸ stage
  have next' : Wnext n S hp hb ⊆ band n 0 (univ \ S).card := cards ▸ nextPart
  let E := PairHost42.make S cards slotFit' hn classes d.even next' _ (evenClass_subset _ _) d.evenCover
    e1 e2 (by simpa only [pc] using e3)
  obtain ⟨e⟩ := PairConstructor.place S ie U (src.seed.split i) P.even.combined E d.even d.evenCover
    rfl rfl pc hs (inputs ie) (by have := evsz.1; omega) (by have := evsz.2; omega)
  obtain ⟨eCap,eOK⟩ := PairRight.completed_side e.pieces P.even.combined E e.output e.rem e.fst e.snd
    d.evenCover part ((evenDeleted_subset _ _).trans nextPart) Wdis E.X_subset
    P.evenImage (evenCovered_allowed hr.nextSubset) P.evenRight (fun j _ => even_first_deleted_odd _ _ j)
  have eReserve := PairRight.reserve_from_slot e.pieces P.even.combined (Wnext n S hp hb) _ _ E
    e.output e.rem e.fst e.snd (slots_subset_allSlots io) (slots_disjoint ij.symm) eAssist P.evenSlot
    (Wdis.mono_left nextPart) (by
      intro v hv
      obtain ⟨j,hv⟩ := Set.mem_iUnion.mp hv
      exact (mem_cls.mp (evenClass_subset _ _ j hv)).1)
  have eDeleted : Disjoint e.pieces.glued.image (evenDeleted (Wnext n S hp hb) hr.color) :=
    disjoint_left.mpr fun v hv hd => (mem_union.mp (eOK hv)).elim
      (fun h => (mem_sdiff.mp h).2 hd) (disjoint_left.mp Wdis (nextPart (evenDeleted_subset _ _ hd)))
  have o1 := remainder_c1 (src.oddEnds i) P.odd.combined d.odd oAssist
    (hr.currentSafe.mono sdiff_subset subset_union_right) (eReserve.mono sdiff_subset Subset.rfl)
  have o2 := classes_ready (src.oddEnds i) P.odd.combined old.occupied e.pieces.glued.mapped
    hr.color hr.proper (oddClass_subset _ _) d.oddCover
    (e.pieces.glued.mapped_eq ▸ (trees ie).colorable_two.map e.pieces.glued.embed)
    (by
      intro v w h
      rw [e.pieces.glued.mapped_eq] at h
      obtain ⟨a, _, _, rfl, _⟩ := (map_adj _ _ _ _).mp h
      exact e.pieces.glued.image_eq ▸ mem_image_of_mem _ (mem_univ a))
    eDeleted.symm (fun j _ => odd_first_deleted_even _ _ j)
  have evenEdges : e.pieces.glued.mapped.edgeSet.ncard ≤ n := by
    simpa only [Erdos743.edge_card_eq_ncard, e.pieces.glued.mapped_eq] using
      HostDegreeBudget.mapped_tree_edge_card_le _ (trees ie) e.pieces.glued.embed n
        (by rw [Fintype.card_fin]; dsimp [kind]; omega)
  have evenDegree (v : Fin n) : e.pieces.glued.mapped.degree v ≤ n/OrderedScale.L+2 := by
    simpa only [Erdos743.degree_eq_ncard, e.pieces.glued.mapped_eq] using
      HostDegreeBudget.mapped_degree_le _ e.pieces.glued.embed _ es v
  have o3 := PairC3.remainder_ready old.occupied e.pieces.glued.mapped (src.oddEnds i) P.odd.combined
    full mass nextPart before fit hn le_rfl stage oldBounds d.oddCover (d.oddCover.symm ▸ sdiff_subset)
    os evenDegree (fun v hv => by simpa [(mem_sdiff.mp hv).2] using eCap.cap v (hr.nextSubset (mem_sdiff.mp hv).1))
    (PairC3.end_charge _ _ _) evenEdges (by omega)
  let O := PairHost42.make S cards slotFit' hn classes d.odd next' _ (oddClass_subset _ _) d.oddCover
    o1 o2 (by simpa only [pc] using o3)
  obtain ⟨o⟩ := PairConstructor.place S io U (src.oddEnds i) P.odd.combined O d.odd d.oddCover
    rfl rfl pc hs (inputs io) (odsz.1.trans (Nat.le_add_right _ 2)) odsz.2
  obtain ⟨oCap,oOK⟩ := PairRight.completed_side o.pieces P.odd.combined O o.output o.rem o.fst o.snd
    d.oddCover nextPart ((oddDeleted_subset _ _).trans nextPart) Wdis O.X_subset
    P.oddImage oddCovered_allowed P.oddRight (fun j _ => odd_first_deleted_even _ _ j)
  have fixedSeed : P.even.firstGraph ≤ old.occupied := by rw [Joined.firstGraph,P.even_first]; exact oldSeed
  have eSide := PairUpdateTail.side old (hc.trans oh) hn scale ie (by rfl) (by change 2*b+1 < 2*b+3; omega)
    (le_sup_left.trans le_sup_left) E rfl rfl eAssist
    e.output e.pieces P.even e.rem e.fst e.snd P.evenSlot P.evenNewHigh (Or.inl fixedSeed)
  have highOdd : Disjoint (PairEnds47.image P.odd.second) (Xhigh (hb := hb) old) := by
    apply P.oddHigh.mono_left; rw [P.odd.occupied_eq]; exact subset_union_right
  have oSide := PairUpdateTail.side old (hc.trans oh) hn scale io (by change 2*b+1 ≤ 2*b+2; omega)
    (by change 2*b+2 < 2*b+3; omega) (le_sup_left.trans le_sup_left) O rfl rfl
    oAssist o.output o.pieces P.odd
    o.rem o.fst o.snd P.oddSlot highOdd (Or.inr P.oddHigh)
  have seedForest : e.pieces.firstGraph ≤ src.seed.forest := by
    rw [Maps.firstGraph,e.fst,fSeed]; exact le_iSup src.seed.mapped i
  have cover : Weven n S hp hb \ Wnext n S hp hb ⊆ PairEnds47.image (src.seed.embed i) := src.seed.covers i
  have terminal := PairPlacedRight.terminal P e.pieces e.fst cover (slots_subset_allSlots _) hr.allSlotsOutside part before
  have right := PairRight.pair_right_from_sides _ _ _ _ _ hr.color eCap oCap
  have whole (v : Fin n) : OrderedGoodStep.crossDegree e.pieces.glued.mapped (outside n S) v +
      OrderedGoodStep.crossDegree o.pieces.glued.mapped (outside n S) v ≤ 2*(n/OrderedScale.L)+4 := by
    have ev := evenDegree v
    have od := HostDegreeBudget.mapped_degree_le _ o.pieces.glued.embed _ os v
    have he := OrderedGoodStep.crossDegree_le_degree e.pieces.glued.mapped (outside n S) v
    have ho := OrderedGoodStep.crossDegree_le_degree o.pieces.glued.mapped (outside n S) v
    simp only [o.pieces.glued.mapped_eq, degree_eq_ncard] at ev od he ho ⊢
    omega
  have ⟨global,reserve⟩ := PairF6.charges old _ _ whole right eSide.fresh oSide.fresh
  have activeLeft : active n S hp (b+1) (by omega) ⊆ W := fun x hx => mem_band.mpr ⟨Nat.zero_le _,(mem_band.mp hx).2⟩
  have edges := PairUpdateEdges.of_placements (hb := hb) old (src.oddEnds i) P e.pieces o.pieces e.fst e.snd o.fst o.snd
    (e.guarded.trans (compl_le_compl (sup_le_sup_right le_sup_left _)))
    (o.guarded.trans (compl_le_compl (sup_le_sup_right le_sup_left _)))
  refine ⟨⟨e.pieces.glued,o.pieces.glued,eOK.trans (union_subset_union sdiff_subset Subset.rfl),
    oOK.trans (union_subset_union sdiff_subset Subset.rfl), edges.evenOld,edges.oddOld,edges.futureDisjoint,
    edges.pairDisjoint,fun x hx y he => seedForest (terminal x hx y he),
    fun v hv => right v (activeLeft hv),global,reserve,?_⟩⟩
  intro x hx y hy edge
  exact edge.elim (eSide.reserve x hx y (hy.imp_left fun h => activeLeft h))
    (oSide.reserve x hx y (hy.imp_left fun h => activeLeft h))

end Erdos743.Final743

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_largest_trees_R1.H1 :=
  Erdos743.Outer743.h1_of_extension Erdos743.Final743.extension
