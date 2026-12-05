import OMAStatements.S_arxiv_2311_00075

/-!
A counterexample to the connected-dominating-set part of Conjecture 1.1 of
Cambie, Goedgebeur and Jooken (arXiv:2311.00075, EJC 32(1), P1.20).

For n=12,d=7 the join of two six-vertex matchings has at least 63^2=3969
connected dominating sets. Every conjectured-form graph contains an independent
five-vertex block complete to its complement. The remaining seven vertices have
internal degree two. A connected dominating set wholly in that remainder omits
at most two vertices, giving at most 29 such sets. Mixed sets contribute at most
31*127=3937 and the independent block contributes none. The resulting upper bound
3966 is strictly smaller. Existence of a maximum on the finite class of regular
graphs then refutes the root statement, without asserting that our witness is
itself a maximizer.

Credit: @MattGaiser. Statement formalization: @ishaanko, PR #66461.
The proof and counterexample argument below are independently written.
-/




open Finset
open scoped BigOperators

namespace D6

theorem induce_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = (S.filter (G.Adj v)).card := by
  classical
  let e : (G.induce (S : Set V)).neighborSet v ≃ (S.filter (G.Adj v)) :=
    { toFun := fun w => ⟨w.val.val,mem_filter.mpr ⟨w.val.property,w.property⟩⟩
      invFun := fun w => ⟨⟨w.val,(mem_filter.mp w.property).1⟩,(mem_filter.mp w.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Fintype.card ((G.induce (S : Set V)).neighborSet v) :=
      (SimpleGraph.card_neighborSet_eq_degree _ _).symm
    _ = Fintype.card (S.filter (G.Adj v)) := Fintype.card_congr e
    _ = _ := Fintype.card_coe _

/-- A connected dominating set in a graph of maximum degree two omits at most two vertices. -/
theorem connected_dom_degree_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U S : Finset V) (hsub : S ⊆ U)
    (hc : (G.induce (S : Set V)).Connected)
    (hdeg : ∀ v ∈ S, (U.filter (G.Adj v)).card ≤ 2)
    (hd : ∀ v ∈ U \ S, ∃ u ∈ S, G.Adj u v) :
    U.card ≤ S.card + 2 := by
  classical
  let D := U \ S
  have hsplit (v : V) :
      (S.filter (G.Adj v)).card + (D.filter (G.Adj v)).card =
        (U.filter (G.Adj v)).card := by
    have he : S ∪ D = U := Finset.union_sdiff_of_subset hsub
    have hj : Disjoint S D := disjoint_left.mpr (fun x hx hd => (mem_sdiff.mp hd).2 hx)
    rw [← he, filter_union, card_union_of_disjoint
      (hj.mono (filter_subset _ _) (filter_subset _ _))]
  have hi : (∑ v ∈ S, (S.filter (G.Adj v)).card) =
      2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp_rw [induce_degree]
    exact (Finset.sum_attach S (fun v => (S.filter (G.Adj v)).card)).symm
  have he := hc.card_vert_le_card_edgeSet_add_one
  have he' : S.card ≤ (G.induce (S : Set V)).edgeFinset.card + 1 := by
    have hcs : Fintype.card (S : Set V) = S.card :=
      Fintype.card_of_finset' S (fun _ => Iff.rfl)
    simpa only [Nat.card_eq_fintype_card, hcs, SimpleGraph.card_edgeSet] using he
  have hb : D.card ≤ ∑ u ∈ S, (D.filter (G.Adj u)).card := by
    calc
      D.card = ∑ v ∈ D, (1 : ℕ) := by simp
      _ ≤ ∑ v ∈ D, (S.filter (fun u => G.Adj u v)).card := by
        apply sum_le_sum
        intro v hv
        obtain ⟨u,hu,huv⟩ := hd v hv
        exact Nat.succ_le_of_lt (card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,huv⟩⟩)
      _ = ∑ u ∈ S, (D.filter (G.Adj u)).card := by
        simp_rw [card_eq_sum_ones, sum_filter]
        exact sum_comm
  have hs : (∑ v ∈ S, (S.filter (G.Adj v)).card) +
      (∑ v ∈ S, (D.filter (G.Adj v)).card) ≤ 2 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v ∈ S, (U.filter (G.Adj v)).card := by
        apply sum_congr rfl
        intro v _
        exact hsplit v
      _ ≤ ∑ v ∈ S, 2 := sum_le_sum (fun v hv => hdeg v hv)
      _ = 2 * S.card := by simp [Nat.mul_comm]
  have hcard : S.card + D.card = U.card := by
    simpa only [D, Nat.add_comm] using Finset.card_sdiff_add_card_eq_card hsub
  omega


def mixed {V : Type*} [DecidableEq V] (a b : Finset V) : Finset (Finset V) :=
  ((a.powerset.erase ∅) ×ˢ (b.powerset.erase ∅)).image (fun p => p.1 ∪ p.2)

theorem mixed_card {V : Type*} [DecidableEq V] (a b : Finset V)
    (hab : Disjoint a b) :
    (mixed a b).card = (2 ^ a.card - 1) * (2 ^ b.card - 1) := by
  classical
  have hrec (p : Finset V × Finset V)
      (hp : p ∈ (a.powerset.erase ∅) ×ˢ (b.powerset.erase ∅)) :
      (p.1 ∪ p.2) ∩ a = p.1 ∧ (p.1 ∪ p.2) ∩ b = p.2 := by
    have h1 : p.1 ⊆ a := mem_powerset.mp (mem_erase.mp (mem_product.mp hp).1).2
    have h2 : p.2 ⊆ b := mem_powerset.mp (mem_erase.mp (mem_product.mp hp).2).2
    have hd := Finset.disjoint_left.mp hab
    constructor
    · ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hv | hv,ha⟩
        · exact hv
        · exact False.elim (hd ha (h2 hv))
      · intro hv
        exact ⟨Or.inl hv,h1 hv⟩
    · ext v
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨hv | hv,hb⟩
        · exact False.elim (hd (h1 hv) hb)
        · exact hv
      · intro hv
        exact ⟨Or.inr hv,h2 hv⟩
  rw [mixed, card_image_of_injOn]
  · simp [card_product, card_erase_of_mem, empty_mem_powerset, card_powerset]
  · intro p hp q hq he
    have hp' := hrec p hp
    have hq' := hrec q hq
    apply Prod.ext
    · exact hp'.1.symm.trans ((congrArg (fun s => s ∩ a) he).trans hq'.1)
    · exact hp'.2.symm.trans ((congrArg (fun s => s ∩ b) he).trans hq'.2)

def witness : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ (u.val / 6 ≠ v.val / 6 ∨ u.val / 2 = v.val / 2)
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm,h.2.imp Ne.symm Eq.symm⟩
  loopless := ⟨by intro v; simp⟩

instance : DecidableRel witness.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    (u.val / 6 ≠ v.val / 6 ∨ u.val / 2 = v.val / 2)))

theorem witness_regular : witness.IsRegularOfDegree 7 := by
  intro v
  fin_cases v <;> decide +kernel

def left : Finset (Fin 12) := univ.filter (fun v => v.val < 6)
def right : Finset (Fin 12) := univ \ left

theorem sides : Disjoint left right ∧ left.card = 6 ∧ right.card = 6 := by
  decide +kernel

theorem witness_cross : ∀ u ∈ left, ∀ v ∈ right, witness.Adj u v := by
  decide +kernel

theorem cross_good {n : ℕ} (G : SimpleGraph (Fin n)) (a b : Finset (Fin n))
    (hcover : a ∪ b = univ)
    (hcross : ∀ u ∈ a, ∀ v ∈ b, G.Adj u v)
    (S : Finset (Fin n)) (hs : S ∈ mixed a b) :
    OMA.S_arxiv_2311_00075.IsConnSet G S ∧ OMA.S_arxiv_2311_00075.IsDom G S := by
  classical
  obtain ⟨⟨A,B⟩,hp,rfl⟩ := mem_image.mp hs
  obtain ⟨hA,hB⟩ := mem_product.mp hp
  have hAsub : A ⊆ a := mem_powerset.mp (mem_erase.mp hA).2
  have hBsub : B ⊆ b := mem_powerset.mp (mem_erase.mp hB).2
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hA).1
  obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp hB).1
  let x' : ((A ∪ B : Finset (Fin n)) : Set (Fin n)) := ⟨x,mem_union_left B hx⟩
  let y' : ((A ∪ B : Finset (Fin n)) : Set (Fin n)) := ⟨y,mem_union_right A hy⟩
  have hxy : (G.induce (↑(A ∪ B) : Set (Fin n))).Adj x' y' :=
    hcross x (hAsub hx) y (hBsub hy)
  constructor
  · have hr : ∀ v, (G.induce (↑(A ∪ B) : Set (Fin n))).Reachable x' v := by
      intro v
      rcases mem_union.mp v.property with hv | hv
      · have hyv : (G.induce (↑(A ∪ B) : Set (Fin n))).Adj y' v :=
          (hcross v (hAsub hv) y (hBsub hy)).symm
        exact hxy.reachable.trans hyv.reachable
      · have hxv : (G.induce (↑(A ∪ B) : Set (Fin n))).Adj x' v :=
          hcross x (hAsub hx) v (hBsub hv)
        exact hxv.reachable
    letI : Nonempty ((↑(A ∪ B)) : Set (Fin n)) := ⟨x'⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  · intro v _
    have hv : v ∈ a ∪ b := by rw [hcover]; exact mem_univ v
    rcases mem_union.mp hv with hv | hv
    · exact ⟨y,mem_union_right A hy,(hcross v hv y (hBsub hy)).symm⟩
    · exact ⟨x,mem_union_left B hx,hcross x (hAsub hx) v hv⟩

set_option maxRecDepth 4096 in
theorem witness_count : 3969 ≤ OMA.S_arxiv_2311_00075.numConnDom witness := by
  classical
  have hm : (mixed left right).card = 3969 := by
    rw [mixed_card left right sides.1, sides.2.1, sides.2.2]
    norm_num
  have hcover : left ∪ right = univ := by
    exact Finset.union_sdiff_of_subset (subset_univ left)
  rw [← hm]
  unfold OMA.S_arxiv_2311_00075.numConnDom
  apply card_le_card
  intro S hS
  apply mem_filter.mpr
  exact ⟨mem_univ _, cross_good witness left right hcover witness_cross S hS⟩


open OMA.S_arxiv_2311_00075

theorem form_block (G : SimpleGraph (Fin 12)) (hf : IsConjForm 12 7 G) :
    ∃ b : Finset (Fin 12), b.card = 5 ∧
      ∀ u ∈ b, ∀ v, G.Adj u v ↔ v ∉ b := by
  classical
  obtain ⟨t,B,H,ht,_,hB,_,_,_,hcomp⟩ := hf
  let i : Fin t := ⟨0,by omega⟩
  refine ⟨B i,by simpa using hB i,?_⟩
  intro u hu v
  have h := hcomp i u hu v
  rw [SimpleGraph.compl_adj] at h
  constructor
  · intro ha hv
    exact (h.mpr ⟨hv,ha.ne⟩).2 ha
  · intro hv
    by_contra hn
    have hne : u ≠ v := fun he => hv (he ▸ hu)
    exact hv (h.mp ⟨hne,hn⟩).1

theorem remainder_degree (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 7)
    (b : Finset (Fin 12)) (hb : b.card = 5)
    (hadj : ∀ u ∈ b, ∀ v, G.Adj u v ↔ v ∉ b) :
    ∀ u ∈ univ \ b, ((univ \ b).filter (G.Adj u)).card ≤ 2 := by
  classical
  intro u hu
  have hub : u ∉ b := (mem_sdiff.mp hu).2
  have he : G.neighborFinset u = b ∪ ((univ \ b).filter (G.Adj u)) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ,
      true_and]
    constructor
    · intro huv
      by_cases hv : v ∈ b
      · exact Or.inl hv
      · exact Or.inr ⟨hv,huv⟩
    · rintro (hv | ⟨_,huv⟩)
      · exact ((hadj v hv u).mpr hub).symm
      · exact huv
  have hd : Disjoint b ((univ \ b).filter (G.Adj u)) := by
    apply disjoint_left.mpr
    intro v hv hw
    exact (mem_sdiff.mp (mem_filter.mp hw).1).2 hv
  have hc := congrArg Finset.card he
  rw [SimpleGraph.card_neighborFinset_eq_degree,hr.degree_eq u,
    card_union_of_disjoint hd,hb] at hc
  omega

theorem block_no_good (G : SimpleGraph (Fin 12)) (b : Finset (Fin 12))
    (hb : b.card = 5) (hadj : ∀ u ∈ b, ∀ v, G.Adj u v ↔ v ∉ b)
    (S : Finset (Fin 12)) (hsub : S ⊆ b)
    (hc : IsConnSet G S) (hd : IsDom G S) : False := by
  classical
  have hbsub : b ⊆ S := by
    intro v hv
    by_contra hn
    obtain ⟨u,hu,huv⟩ := hd v hn
    exact ((hadj u (hsub hu) v).mp huv) hv
  have hs : S = b := Subset.antisymm hsub hbsub
  subst S
  have hbot : G.induce (b : Set (Fin 12)) = ⊥ := by
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun ha => ((hadj u u.property v).mp ha) v.property
  change (G.induce (b : Set (Fin 12))).Connected at hc
  rw [hbot,SimpleGraph.connected_bot_iff] at hc
  have hcard : b.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    exact congrArg Subtype.val (@Subsingleton.elim (b : Set (Fin 12)) hc.1 ⟨u,hu⟩ ⟨v,hv⟩)
  omega

theorem mixed_of_inter {V : Type*} [Fintype V] [DecidableEq V]
    (a b S : Finset V) (hcover : a ∪ b = univ)
    (ha : (S ∩ a).Nonempty) (hb : (S ∩ b).Nonempty) : S ∈ mixed a b := by
  classical
  apply mem_image.mpr
  refine ⟨(S ∩ a,S ∩ b),?_,?_⟩
  · apply mem_product.mpr
    constructor
    · exact mem_erase.mpr ⟨ha.ne_empty,mem_powerset.mpr inter_subset_right⟩
    · exact mem_erase.mpr ⟨hb.ne_empty,mem_powerset.mpr inter_subset_right⟩
  · change (S ∩ a) ∪ (S ∩ b) = S
    rw [← inter_union_distrib_left,hcover,inter_univ]

set_option maxRecDepth 4096 in
theorem formed_count (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hr : G.IsRegularOfDegree 7)
    (hf : IsConjForm 12 7 G) : numConnDom G ≤ 3966 := by
  classical
  obtain ⟨b,hb,hadj⟩ := form_block G hf
  let c : Finset (Fin 12) := univ \ b
  have hdisj : Disjoint b c :=
    disjoint_left.mpr (fun x hx hc => (mem_sdiff.mp hc).2 hx)
  have hcover : b ∪ c = univ := union_sdiff_of_subset (subset_univ b)
  have hcc : c.card = 7 := by
    dsimp [c]
    rw [card_sdiff_of_subset (subset_univ b),card_univ,Fintype.card_fin,hb]
  have hdeg := remainder_degree G hr b hb hadj
  have hsub : (univ.filter (fun S => IsConnSet G S ∧ IsDom G S)) ⊆
      mixed b c ∪ ((c.powersetCard 5 ∪ c.powersetCard 6) ∪ c.powersetCard 7) := by
    intro S hS
    obtain ⟨hc,hd⟩ := (mem_filter.mp hS).2
    by_cases hSb : (S ∩ b).Nonempty
    · by_cases hSc : (S ∩ c).Nonempty
      · exact mem_union_left _ (mixed_of_inter b c S hcover hSb hSc)
      · have hs : S ⊆ b := by
          intro v hv
          by_contra hn
          exact hSc ⟨v,mem_inter.mpr ⟨hv,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩⟩
        exact False.elim (block_no_good G b hb hadj S hs hc hd)
    · have hs : S ⊆ c := by
        intro v hv
        apply mem_sdiff.mpr
        refine ⟨mem_univ _,fun h => hSb ⟨v,mem_inter.mpr ⟨hv,h⟩⟩⟩
      have hh : c.card ≤ S.card + 2 := connected_dom_degree_two G c S hs hc
        (fun v hv => hdeg v (hs hv))
        (fun v hv => hd v (mem_sdiff.mp hv).2)
      have hsc : S.card ≤ 7 := (card_le_card hs).trans_eq hcc
      have hcases : S.card = 5 ∨ S.card = 6 ∨ S.card = 7 := by omega
      apply mem_union_right
      rcases hcases with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr ⟨hs,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr ⟨hs,h⟩))
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨hs,h⟩)
  have hm : (mixed b c).card = 3937 := by
    rw [mixed_card b c hdisj,hb,hcc]
    norm_num
  have h5 : (c.powersetCard 5).card = 21 := by rw [card_powersetCard,hcc]; decide +kernel
  have h6 : (c.powersetCard 6).card = 7 := by rw [card_powersetCard,hcc]; decide +kernel
  have h7 : (c.powersetCard 7).card = 1 := by rw [card_powersetCard,hcc]; decide +kernel
  have h1 := card_union_le (mixed b c) ((c.powersetCard 5 ∪ c.powersetCard 6) ∪ c.powersetCard 7)
  have h2 := card_union_le (c.powersetCard 5 ∪ c.powersetCard 6) (c.powersetCard 7)
  have h3 := card_union_le (c.powersetCard 5) (c.powersetCard 6)
  have h4 := card_le_card hsub
  unfold numConnDom
  omega


set_option maxRecDepth 4096 in
theorem root_disproof : ¬ (∀ d n : ℕ, d + 1 ≤ n → n ≤ 2 * d →
    MaximizersHaveForm n d numIndep ∧ MaximizersHaveForm n d numConn ∧
      MaximizersHaveForm n d numConnDom) := by
  classical
  intro hall
  letI : Fintype (SimpleGraph (Fin 12)) := Fintype.ofFinite _
  let graphs : Finset (SimpleGraph (Fin 12)) :=
    univ.filter (fun G => G.IsRegularOfDegree 7)
  have hw : witness ∈ graphs := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro v
    convert witness_regular.degree_eq v using 1
    exact congrArg (@SimpleGraph.degree (Fin 12) witness v) (Subsingleton.elim _ _)
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image graphs (fun G => numConnDom G) ⟨witness,hw⟩
  have hr : M.IsRegularOfDegree 7 := (mem_filter.mp hM).2
  have hf : IsConjForm 12 7 M := (hall 7 12 (by omega) (by omega)).2.2 M hr (by
    intro G hG
    exact hmax G (mem_filter.mpr ⟨mem_univ _,hG⟩))
  have hupper := formed_count M hr hf
  have hlower := witness_count.trans (hmax witness hw)
  omega


end D6

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_00075.main) :=
  D6.root_disproof
