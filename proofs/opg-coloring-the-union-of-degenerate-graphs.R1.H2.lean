import OMAReductions.R_opg_coloring_the_union_of_degenerate_graphs_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Perm.Basic

section P62_Part_GallaiStructure


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

def localDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def noCross (G : SimpleGraph V) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y

inductive GallaiTreeOn (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
  | singleton (v : V) : GallaiTreeOn G {v}
  | clique (S : Finset V) (hcard : 2 ≤ S.card)
      (hclique : G.IsClique (S : Set V)) : GallaiTreeOn G S
  | regular (S : Finset V) (hcard : 3 ≤ S.card)
      (hconn : (G.induce (S : Set V)).Connected)
      (hdegree : ∀ v ∈ S, localDegree G S v = 2) : GallaiTreeOn G S
  | glue (S T : Finset V) (v : V)
      (hS : GallaiTreeOn G S) (hT : GallaiTreeOn G T)
      (hcardS : 2 ≤ S.card) (hcardT : 2 ≤ T.card)
      (hinter : S ∩ T = {v})
      (hcross : noCross G (S.erase v) (T.erase v)) : GallaiTreeOn G (S ∪ T)

inductive GallaiForestOn (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
  | empty : GallaiForestOn G ∅
  | tree (S : Finset V) (h : GallaiTreeOn G S) : GallaiForestOn G S
  | union (S T : Finset V) (hS : GallaiForestOn G S) (hT : GallaiForestOn G T)
      (hdisjoint : Disjoint S T) (hcross : noCross G S T) : GallaiForestOn G (S ∪ T)

lemma GallaiTreeOn.nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : S.Nonempty := by
  induction h with
  | singleton v => exact singleton_nonempty v
  | clique S hcard hclique => exact card_pos.mp (by omega)
  | regular S hcard hconn hdegree => exact card_pos.mp (by omega)
  | glue S T v hS hT hcardS hcardT hinter hcross ihS ihT =>
      exact ihS.mono (subset_union_left)

lemma localDegree_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : S ⊆ T) (v : V) :
    localDegree G S v ≤ localDegree G T v := by
  exact card_le_card (filter_subset_filter _ h)

lemma localDegree_eq_card_sub_one_of_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : G.IsClique (S : Set V)) {v : V} (hv : v ∈ S) :
    localDegree G S v = S.card - 1 := by
  have heq : S.filter (G.Adj v) = S.erase v := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, hadj⟩
      exact ⟨hadj.ne.symm, hw⟩
    · rintro ⟨hne, hw⟩
      exact ⟨hw, h hv hw hne.symm⟩
  simp only [localDegree, heq, card_erase_of_mem hv]

end P62
end P62_Part_GallaiStructure

section P62_Part_ListColoring


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def HasListColoringOn (S : Finset V) (L : V → Finset (Fin 5)) : Prop :=
  ∃ f : V → Fin 5,
    (∀ v ∈ S, f v ∈ L v) ∧
    ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → f v ≠ f w

lemma hasListColoringOn_empty (L : V → Finset (Fin 5)) :
    HasListColoringOn G ∅ L := by
  refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp

lemma HasListColoringOn.mono_lists {S : Finset V}
    {L M : V → Finset (Fin 5)} (h : HasListColoringOn G S L)
    (hLM : ∀ v ∈ S, L v ⊆ M v) : HasListColoringOn G S M := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨f, fun v hv => hLM v hv (hf v hv), hvalid⟩

lemma HasListColoringOn.restrict {S T : Finset V}
    {L : V → Finset (Fin 5)} (h : HasListColoringOn G S L)
    (hTS : T ⊆ S) : HasListColoringOn G T L := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨f, fun v hv => hf v (hTS hv),
    fun v hv w hw => hvalid v (hTS hv) w (hTS hw)⟩

lemma greedy_order (S : Finset V) (L : V → Finset (Fin 5)) (rank : V → ℕ)
    (hbound : ∀ v ∈ S,
      (S.filter fun w => G.Adj v w ∧ rank v ≤ rank w).card < (L v).card) :
    HasListColoringOn G S L := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S = ∅
    · subst S
      exact hasListColoringOn_empty G L
    obtain ⟨v, hv, hmin⟩ := S.exists_min_image rank (Finset.nonempty_iff_ne_empty.mpr hS)
    have hsmall : ∀ w ∈ S.erase v,
        ((S.erase v).filter fun z => G.Adj w z ∧ rank w ≤ rank z).card < (L w).card := by
      intro w hw
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans_lt
        (hbound w (Finset.mem_of_mem_erase hw))
    obtain ⟨f, hf, hvalid⟩ := ih (S.erase v) (Finset.erase_ssubset hv) hsmall
    let N := (S.erase v).filter (G.Adj v)
    have hN : N.card < (L v).card := by
      apply lt_of_le_of_lt _ (hbound v hv)
      apply Finset.card_le_card
      intro w hw
      obtain ⟨hw, hadj⟩ := Finset.mem_filter.mp hw
      have hwS := Finset.mem_of_mem_erase hw
      exact Finset.mem_filter.mpr ⟨hwS, hadj, hmin w hwS⟩
    have hcolors : (N.image f).card < (L v).card :=
      (Finset.card_image_le).trans_lt hN
    obtain ⟨c, hc, hcf⟩ := Finset.exists_mem_notMem_of_card_lt_card hcolors
    refine ⟨Function.update f v c, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · subst w
        simpa using hc
      · simpa [Function.update_of_ne hwv] using hf w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · subst x
        have hyv : y ≠ v := hxy.ne.symm
        simp only [Function.update_self, Function.update_of_ne hyv]
        intro he
        apply hcf
        exact Finset.mem_image.mpr ⟨y,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩, hxy⟩, he.symm⟩
      · by_cases hyv : y = v
        · subst y
          simp only [Function.update_self, Function.update_of_ne hxv]
          intro he
          apply hcf
          exact Finset.mem_image.mpr ⟨x,
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hx⟩, hxy.symm⟩, he⟩
        · simpa only [Function.update_of_ne hxv, Function.update_of_ne hyv] using
            hvalid x (Finset.mem_erase.mpr ⟨hxv, hx⟩)
              y (Finset.mem_erase.mpr ⟨hyv, hy⟩) hxy

lemma exists_neighbor_nearer [Fintype V] (hconn : G.Connected) {v r : V}
    (hne : v ≠ r) : ∃ w, G.Adj v w ∧ G.dist w r < G.dist v r := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons v w r h_vw p =>
    refine ⟨w, h_vw, ?_⟩
    have hle := G.dist_le p
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

lemma localDegree_univ [Fintype V] (v : V) :
    localDegree G Finset.univ v = G.degree v := by
  rw [localDegree, SimpleGraph.degree]
  congr 1
  ext w
  simp

lemma connected_strict_univ [Fintype V] (hconn : G.Connected)
    (L : V → Finset (Fin 5)) (r : V)
    (hbound : ∀ v, G.degree v ≤ (L v).card)
    (hstrict : G.degree r < (L r).card) :
    HasListColoringOn G Finset.univ L := by
  apply greedy_order G Finset.univ L (fun v => G.dist v r)
  intro v _
  by_cases hvr : v = r
  · subst v
    have hle : (Finset.univ.filter fun w => G.Adj r w ∧ G.dist r r ≤ G.dist w r).card ≤
        G.degree r := by
      rw [← localDegree_univ G]
      apply Finset.card_le_card
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.1⟩
    exact hle.trans_lt hstrict
  · obtain ⟨w, hadj, hnear⟩ := exists_neighbor_nearer G hconn hvr
    have hsub : (Finset.univ.filter fun z => G.Adj v z ∧ G.dist v r ≤ G.dist z r) ⊂
        Finset.univ.filter (G.Adj v) := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro z hz
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.1⟩
      · intro he
        have hw : w ∈ Finset.univ.filter (G.Adj v) := by simpa using hadj
        rw [← he] at hw
        exact hnear.not_ge (Finset.mem_filter.mp hw).2.2
    have hlt := Finset.card_lt_card hsub
    have hdeg : (Finset.univ.filter (G.Adj v)).card = G.degree v := localDegree_univ G v
    rw [hdeg] at hlt
    exact hlt.trans_le (hbound v)

lemma degree_induce_finset (S : Finset V) (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = localDegree G S v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  unfold localDegree
  apply Finset.card_bij (fun w _ => w.val)
  · intro w hw
    exact Finset.mem_filter.mpr ⟨w.property,
      ((G.induce (S : Set V)).mem_neighborFinset v w).mp hw⟩
  · intro w hw z hz he
    exact Subtype.ext he
  · intro w hw
    obtain ⟨hwS, hadj⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨w, hwS⟩,
      ((G.induce (S : Set V)).mem_neighborFinset v ⟨w, hwS⟩).mpr hadj, rfl⟩

lemma HasListColoringOn.of_induce (S : Finset V) (L : V → Finset (Fin 5))
    (h : HasListColoringOn (G.induce (S : Set V)) Finset.univ (fun v => L v.val)) :
    HasListColoringOn G S L := by
  obtain ⟨f, hf, hvalid⟩ := h
  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simpa only [dif_pos hv] using hf ⟨v, hv⟩ (Finset.mem_univ _)
  · intro v hv w hw hadj
    simpa only [dif_pos hv, dif_pos hw] using
      hvalid ⟨v, hv⟩ (Finset.mem_univ _) ⟨w, hw⟩ (Finset.mem_univ _) hadj

lemma HasListColoringOn.to_induce {S : Finset V} {L : V → Finset (Fin 5)}
    (h : HasListColoringOn G S L) :
    HasListColoringOn (G.induce (S : Set V)) Finset.univ (fun v => L v.val) := by
  obtain ⟨f, hf, hvalid⟩ := h
  exact ⟨fun v => f v.val, fun v _ => hf v.val v.property,
    fun v _ w _ => hvalid v.val v.property w.val w.property⟩

lemma connected_strict (S : Finset V) (hconn : (G.induce (S : Set V)).Connected)
    (L : V → Finset (Fin 5)) {r : V} (hr : r ∈ S)
    (hbound : ∀ v ∈ S, localDegree G S v ≤ (L v).card)
    (hstrict : localDegree G S r < (L r).card) :
    HasListColoringOn G S L := by
  apply HasListColoringOn.of_induce G S L
  apply connected_strict_univ (G.induce (S : Set V)) hconn
    (fun v => L v.val) ⟨r, hr⟩
  · intro v
    rw [degree_induce_finset]
    exact hbound v.val v.property
  · rw [degree_induce_finset]
    exact hstrict

lemma localDegree_erase (S : Finset V) (u v : V) :
    localDegree G (S.erase u) v =
      ((S.filter (G.Adj v)).erase u).card := by
  unfold localDegree
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

lemma edge_list_difference (S : Finset V) (L : V → Finset (Fin 5))
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (hvu : G.Adj v u)
    (hconn : (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    {c : Fin 5} (hcu : c ∈ L u) (hcv : c ∉ L v) :
    HasListColoringOn G S L := by
  let M : V → Finset (Fin 5) := fun w => if G.Adj w u then (L w).erase c else L w
  have hM : ∀ w ∈ S.erase u, localDegree G (S.erase u) w ≤ (M w).card := by
    intro w hw
    have hL := hbound w (Finset.mem_of_mem_erase hw)
    rw [localDegree_erase]
    by_cases hwu : G.Adj w u
    · have humem : u ∈ S.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hu, hwu⟩
      rw [Finset.card_erase_of_mem humem]
      change _ ≤ ((if G.Adj w u then (L w).erase c else L w)).card
      rw [if_pos hwu]
      have hcard : (L w).card - 1 ≤ ((L w).erase c).card := by
        by_cases hc : c ∈ L w
        · rw [Finset.card_erase_of_mem hc]
        · rw [Finset.erase_eq_of_notMem hc]
          omega
      exact (Nat.sub_le_sub_right hL 1).trans hcard
    · have hunot : u ∉ S.filter (G.Adj w) := by simp [hwu]
      rw [Finset.erase_eq_of_notMem hunot]
      simpa only [M, if_neg hwu, localDegree] using hL
  have hMv : localDegree G (S.erase u) v < (M v).card := by
    rw [localDegree_erase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu, hvu⟩)]
    have hpos : 0 < (S.filter (G.Adj v)).card := Finset.card_pos.mpr
      ⟨u, Finset.mem_filter.mpr ⟨hu, hvu⟩⟩
    have hL := hbound v hv
    simp only [M, if_pos hvu, Finset.erase_eq_of_notMem hcv]
    unfold localDegree at hL
    omega
  obtain ⟨f, hf, hvalid⟩ := connected_strict G (S.erase u) hconn M
    (Finset.mem_erase.mpr ⟨hvu.ne, hv⟩) hM hMv
  refine ⟨Function.update f u c, ?_, ?_⟩
  · intro w hw
    by_cases hwu : w = u
    · subst w
      simpa using hcu
    · rw [Function.update_of_ne hwu]
      have h := hf w (Finset.mem_erase.mpr ⟨hwu, hw⟩)
      dsimp only [M] at h
      split_ifs at h with hwu'
      · exact Finset.mem_of_mem_erase h
      · exact h
  · intro x hx y hy hxy
    by_cases hxu : x = u
    · subst x
      have hyu := hxy.ne.symm
      have hyM := hf y (Finset.mem_erase.mpr ⟨hyu, hy⟩)
      simp only [M, if_pos hxy.symm, Finset.mem_erase] at hyM
      simpa only [Function.update_self, Function.update_of_ne hyu] using hyM.1.symm
    · by_cases hyu : y = u
      · subst y
        have hxM := hf x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
        simp only [M, if_pos hxy, Finset.mem_erase] at hxM
        simpa only [Function.update_self, Function.update_of_ne hxu] using hxM.1
      · simpa only [Function.update_of_ne hxu, Function.update_of_ne hyu] using
          hvalid x (Finset.mem_erase.mpr ⟨hxu, hx⟩)
            y (Finset.mem_erase.mpr ⟨hyu, hy⟩) hxy

end P62
end P62_Part_ListColoring

section P62_Part_RootBadColors



namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def rootColorableOn (S : Finset V) (L : V → Finset (Fin 5))
    (v : V) (c : Fin 5) : Prop :=
  ∃ f : V → Fin 5,
    (∀ w ∈ S, f w ∈ L w) ∧
    (∀ w ∈ S, ∀ z ∈ S, G.Adj w z → f w ≠ f z) ∧ f v = c

noncomputable def badColors (S : Finset V) (L : V → Finset (Fin 5))
    (v : V) : Finset (Fin 5) := by
  classical
  exact (L v).filter (fun c => ¬ rootColorableOn G S L v c)

lemma mem_badColors {S : Finset V} {L : V → Finset (Fin 5)}
    {v : V} {c : Fin 5} :
    c ∈ badColors G S L v ↔ c ∈ L v ∧ ¬ rootColorableOn G S L v c := by
  classical
  simp only [badColors, Finset.mem_filter]

lemma badColors_subset (S : Finset V) (L : V → Finset (Fin 5)) (v : V) :
    badColors G S L v ⊆ L v := by
  intro c hc
  exact ((mem_badColors G).mp hc).1

lemma rootColorableOn.hasListColoringOn {S : Finset V} {L : V → Finset (Fin 5)}
    {v : V} {c : Fin 5} (h : rootColorableOn G S L v c) :
    HasListColoringOn G S L := by
  obtain ⟨f, hf, hvalid, hroot⟩ := h
  exact ⟨f, hf, hvalid⟩

lemma not_hasListColoringOn_update_bad (S : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hv : v ∈ S) :
    ¬ HasListColoringOn G S (Function.update L v (badColors G S L v)) := by
  intro h
  obtain ⟨f, hf, hvalid⟩ := h
  have hbad : f v ∈ badColors G S L v := by
    simpa only [Function.update_self] using hf v hv
  apply ((mem_badColors G).mp hbad).2
  refine ⟨f, ?_, hvalid, rfl⟩
  intro w hw
  by_cases hwv : w = v
  · subst w
    exact (badColors_subset G S L v) hbad
  · simpa only [Function.update_of_ne hwv] using hf w hw

lemma badColors_card_le (S : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hv : v ∈ S) (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, w ≠ v → localDegree G S w ≤ (L w).card) :
    (badColors G S L v).card ≤ localDegree G S v := by
  classical
  by_contra hle
  have hstrict : localDegree G S v < (badColors G S L v).card :=
    Nat.lt_of_not_ge hle
  apply not_hasListColoringOn_update_bad G S L hv
  apply connected_strict G S hconn (Function.update L v (badColors G S L v)) hv
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [Function.update_self] using hstrict.le
    · simpa only [Function.update_of_ne hwv] using hbound w hw hwv
  · simpa only [Function.update_self] using hstrict

lemma rootColorableOn_glue (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} {c : Fin 5} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hA : rootColorableOn G A L v c) (hB : rootColorableOn G B L v c) :
    rootColorableOn G (A ∪ B) L v c := by
  obtain ⟨f, hf, hfvalid, hfv⟩ := hA
  obtain ⟨g, hg, hgvalid, hgv⟩ := hB
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply Finset.mem_inter.mp
    rw [hinter]
    exact Finset.mem_singleton_self v
  have heq : ∀ w ∈ A, w ∈ B → f w = g w := by
    intro w hwA hwB
    have hwv : w = v := by
      have hw : w ∈ A ∩ B := Finset.mem_inter.mpr ⟨hwA, hwB⟩
      rw [hinter] at hw
      exact Finset.mem_singleton.mp hw
    simpa only [hwv] using hfv.trans hgv.symm
  refine ⟨fun w => if w ∈ A then f w else g w, ?_, ?_, ?_⟩
  · intro w hw
    by_cases hwA : w ∈ A
    · simpa only [if_pos hwA] using hf w hwA
    · have hwB := (Finset.mem_union.mp hw).resolve_left hwA
      simpa only [if_neg hwA] using hg w hwB
  · intro w hw z hz hwz
    by_cases hwA : w ∈ A
    · by_cases hzA : z ∈ A
      · simpa only [if_pos hwA, if_pos hzA] using hfvalid w hwA z hzA hwz
      · have hzB := (Finset.mem_union.mp hz).resolve_left hzA
        by_cases hwB : w ∈ B
        · simpa only [if_pos hwA, if_neg hzA, heq w hwA hwB] using
            hgvalid w hwB z hzB hwz
        · have hwv : w ≠ v := fun e => hwB (e.symm ▸ hvAB.2)
          have hzv : z ≠ v := fun e => hzA (e.symm ▸ hvAB.1)
          exact (hcross w (Finset.mem_erase.mpr ⟨hwv, hwA⟩)
            z (Finset.mem_erase.mpr ⟨hzv, hzB⟩) hwz).elim
    · have hwB := (Finset.mem_union.mp hw).resolve_left hwA
      by_cases hzA : z ∈ A
      · by_cases hzB : z ∈ B
        · simpa only [if_neg hwA, if_pos hzA, heq z hzA hzB] using
            hgvalid w hwB z hzB hwz
        · have hzv : z ≠ v := fun e => hzB (e.symm ▸ hvAB.2)
          have hwv : w ≠ v := fun e => hwA (e.symm ▸ hvAB.1)
          exact (hcross z (Finset.mem_erase.mpr ⟨hzv, hzA⟩)
            w (Finset.mem_erase.mpr ⟨hwv, hwB⟩) hwz.symm).elim
      · have hzB := (Finset.mem_union.mp hz).resolve_left hzA
        simpa only [if_neg hwA, if_neg hzA] using hgvalid w hwB z hzB hwz
  · simpa only [if_pos hvAB.1] using hfv

lemma lists_subset_badColors_union (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    L v ⊆ badColors G A L v ∪ badColors G B L v := by
  classical
  intro c hc
  by_cases hA : rootColorableOn G A L v c
  · by_cases hB : rootColorableOn G B L v c
    · exact (hbad (rootColorableOn.hasListColoringOn G
        (rootColorableOn_glue G A B L hinter hcross hA hB))).elim
    · exact Finset.mem_union_right _ ((mem_badColors G).mpr ⟨hc, hB⟩)
  · exact Finset.mem_union_left _ ((mem_badColors G).mpr ⟨hc, hA⟩)

lemma localDegree_union_at_root (A B : Finset V) {v : V}
    (hinter : A ∩ B = {v}) :
    localDegree G (A ∪ B) v = localDegree G A v + localDegree G B v := by
  have hd : Disjoint (A.filter (G.Adj v)) (B.filter (G.Adj v)) := by
    apply Finset.disjoint_left.mpr
    intro w hwA hwB
    have hwv : w = v := by
      have hw : w ∈ A ∩ B := Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hwA).1, (Finset.mem_filter.mp hwB).1⟩
      rw [hinter] at hw
      exact Finset.mem_singleton.mp hw
    have hadj := (Finset.mem_filter.mp hwA).2
    exact hadj.ne hwv.symm
  simp only [localDegree, Finset.filter_union, Finset.card_union_of_disjoint hd]

lemma cutvertex_badColors_cards (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hconnA : (G.induce (A : Set V)).Connected)
    (hconnB : (G.induce (B : Set V)).Connected)
    (hbound : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    (badColors G A L v).card = localDegree G A v ∧
      (badColors G B L v).card = localDegree G B v := by
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply Finset.mem_inter.mp
    rw [hinter]
    exact Finset.mem_singleton_self v
  have hA : (badColors G A L v).card ≤ localDegree G A v := by
    apply badColors_card_le G A L hvAB.1 hconnA
    intro w hw hne
    exact (localDegree_mono (G := G) (Finset.subset_union_left) w).trans
      (hbound w (Finset.mem_union_left B hw))
  have hB : (badColors G B L v).card ≤ localDegree G B v := by
    apply badColors_card_le G B L hvAB.2 hconnB
    intro w hw hne
    exact (localDegree_mono (G := G) (Finset.subset_union_right) w).trans
      (hbound w (Finset.mem_union_right A hw))
  have hcover : (L v).card ≤ (badColors G A L v ∪ badColors G B L v).card :=
    Finset.card_le_card (lists_subset_badColors_union G A B L hinter hcross hbad)
  have hsum := Finset.card_union_le (badColors G A L v) (badColors G B L v)
  have hvbound := hbound v (Finset.mem_union_left B hvAB.1)
  rw [localDegree_union_at_root G A B hinter] at hvbound
  omega

lemma cutvertex_bad_lists (A B : Finset V) (L : V → Finset (Fin 5))
    {v : V} (hinter : A ∩ B = {v})
    (hcross : noCross G (A.erase v) (B.erase v))
    (hconnA : (G.induce (A : Set V)).Connected)
    (hconnB : (G.induce (B : Set V)).Connected)
    (hbound : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    (∀ w ∈ A, localDegree G A w ≤
      ((Function.update L v (badColors G A L v)) w).card) ∧
    (¬ HasListColoringOn G A (Function.update L v (badColors G A L v))) ∧
    (∀ w ∈ B, localDegree G B w ≤
      ((Function.update L v (badColors G B L v)) w).card) ∧
    ¬ HasListColoringOn G B (Function.update L v (badColors G B L v)) := by
  have hvAB : v ∈ A ∧ v ∈ B := by
    apply Finset.mem_inter.mp
    rw [hinter]
    exact Finset.mem_singleton_self v
  obtain ⟨hA, hB⟩ := cutvertex_badColors_cards G A B L hinter hcross
    hconnA hconnB hbound hbad
  refine ⟨?_, not_hasListColoringOn_update_bad G A L hvAB.1,
    ?_, not_hasListColoringOn_update_bad G B L hvAB.2⟩
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [Function.update_self] using hA.ge
    · rw [Function.update_of_ne hwv]
      exact (localDegree_mono (G := G) (Finset.subset_union_left) w).trans
        (hbound w (Finset.mem_union_left B hw))
  · intro w hw
    by_cases hwv : w = v
    · subst w
      simpa only [Function.update_self] using hB.ge
    · rw [Function.update_of_ne hwv]
      exact (localDegree_mono (G := G) (Finset.subset_union_right) w).trans
        (hbound w (Finset.mem_union_right A hw))

end P62
end P62_Part_RootBadColors

section P62_Part_CutVertex


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma connected_induce_of_boundary (S T : Finset V) {r : V}
    (hTS : T ⊆ S) (hr : r ∈ T) (hconn : (G.induce (S : Set V)).Connected)
    (hboundary : ∀ x ∈ T, x ≠ r → ∀ y ∈ S, G.Adj x y → y ∈ T) :
    (G.induce (T : Set V)).Connected := by
  have lift_path {x y : (S : Set V)} (p : (G.induce (S : Set V)).Walk x y) :
      ∀ hx : x.val ∈ T, y.val = r →
        (G.induce (T : Set V)).Reachable ⟨x.val, hx⟩ ⟨r, hr⟩ := by
    induction p with
    | @nil x =>
      intro hx he
      have he' : (⟨x.val, hx⟩ : (T : Set V)) = ⟨r, hr⟩ := Subtype.ext he
      rw [he']
    | @cons x z y hadj p ih =>
      intro hx he
      by_cases hxr : x.val = r
      · have he' : (⟨x.val, hx⟩ : (T : Set V)) = ⟨r, hr⟩ := Subtype.ext hxr
        rw [he']
      · have hz : z.val ∈ T := hboundary x.val hx hxr z.val z.property hadj
        have hxz : (G.induce (T : Set V)).Adj ⟨x.val, hx⟩ ⟨z.val, hz⟩ := hadj
        exact hxz.reachable.trans (ih hz he)
  have reach (x : (T : Set V)) :
      (G.induce (T : Set V)).Reachable x ⟨r, hr⟩ := by
    obtain ⟨p⟩ := hconn ⟨x.val, hTS x.property⟩ ⟨r, hTS hr⟩
    exact lift_path p x.property rfl
  exact { preconnected := fun x y => (reach x).trans (reach y).symm
          nonempty := ⟨⟨r, hr⟩⟩ }

lemma cutvertex_split (S : Finset V) (hcard : 2 ≤ S.card) {r : V} (hr : r ∈ S)
    (hconn : (G.induce (S : Set V)).Connected)
    (hcut : ¬ (G.induce ((S.erase r : Finset V) : Set V)).Connected) :
    ∃ A B : Finset V,
      A ∪ B = S ∧ A ∩ B = {r} ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧
      A.card < S.card ∧ B.card < S.card ∧
      noCross G (A.erase r) (B.erase r) ∧
      (G.induce (A : Set V)).Connected ∧ (G.induce (B : Set V)).Connected := by
  classical
  let T := S.erase r
  let H := G.induce (T : Set V)
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [T]
    rw [Finset.card_erase_of_mem hr]
    omega
  have hnotpre : ¬ H.Preconnected := by
    intro hpre
    apply hcut
    exact { preconnected := hpre
            nonempty := ⟨⟨hT.choose, hT.choose_spec⟩⟩ }
  obtain ⟨a, b, hab⟩ : ∃ a b : (T : Set V), ¬ H.Reachable a b := by
    simpa only [SimpleGraph.Preconnected, not_forall] using hnotpre
  let C := T.filter fun x => ∃ hx : x ∈ T, H.Reachable a ⟨x, hx⟩
  have hCT : C ⊆ T := Finset.filter_subset _ _
  have hCS : C ⊆ S := hCT.trans (Finset.erase_subset _ _)
  have haC : a.val ∈ C := Finset.mem_filter.mpr ⟨a.property, a.property, .rfl⟩
  have hbC : b.val ∉ C := by
    intro hb
    obtain ⟨_, hbT, hreach⟩ := Finset.mem_filter.mp hb
    exact hab hreach
  have hrC : r ∉ C := by
    intro h
    exact (Finset.mem_erase.mp (hCT h)).1 rfl
  have ha_ne : a.val ≠ r := (Finset.mem_erase.mp a.property).1
  have hb_ne : b.val ≠ r := (Finset.mem_erase.mp b.property).1
  have closedC : ∀ x ∈ C, ∀ y ∈ T, G.Adj x y → y ∈ C := by
    intro x hx y hy hxy
    obtain ⟨_, hxT, hreach⟩ := Finset.mem_filter.mp hx
    have hxy' : H.Adj ⟨x, hxT⟩ ⟨y, hy⟩ := hxy
    exact Finset.mem_filter.mpr ⟨hy, hy, hreach.trans hxy'.reachable⟩
  let A := insert r C
  let B := S \ C
  have hrA : r ∈ A := Finset.mem_insert_self _ _
  have hrB : r ∈ B := Finset.mem_sdiff.mpr ⟨hr, hrC⟩
  have hAS : A ⊆ S := Finset.insert_subset hr hCS
  have hBS : B ⊆ S := Finset.sdiff_subset
  have haA : a.val ∈ A := Finset.mem_insert_of_mem haC
  have hbB : b.val ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase b.property, hbC⟩
  have haB : a.val ∉ B := by simp [B, haC]
  have hbA : b.val ∉ A := by simp [A, hb_ne, hbC]
  have hAB : A ∪ B = S := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
    constructor
    · rintro ((rfl | hx) | ⟨hx, _⟩)
      · exact hr
      · exact hCS hx
      · exact hx
    · intro hx
      by_cases hxC : x ∈ C
      · exact Or.inl (Or.inr hxC)
      · exact Or.inr ⟨hx, hxC⟩
  have hinter : A ∩ B = {r} := by
    ext x
    simp only [A, B, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hxC, hxS, hxnot⟩
      · rfl
      · exact (hxnot hxC).elim
    · rintro rfl
      exact ⟨Or.inl rfl, hr, hrC⟩
  have hcardA : 2 ≤ A.card := by
    have : 1 < A.card := Finset.one_lt_card.mpr ⟨r, hrA, a.val, haA, ha_ne.symm⟩
    omega
  have hcardB : 2 ≤ B.card := by
    have : 1 < B.card := Finset.one_lt_card.mpr ⟨r, hrB, b.val, hbB, hb_ne.symm⟩
    omega
  have hltA : A.card < S.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hAS, fun he => hbA (he ▸ Finset.mem_of_mem_erase b.property)⟩)
  have hltB : B.card < S.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hBS, fun he => haB (he ▸ hCS haC)⟩)
  have hcross : noCross G (A.erase r) (B.erase r) := by
    intro x hx y hy hxy
    obtain ⟨hxr, hxA⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyr, hyB⟩ := Finset.mem_erase.mp hy
    have hxC : x ∈ C := (Finset.mem_insert.mp hxA).resolve_left hxr
    obtain ⟨hyS, hyC⟩ := Finset.mem_sdiff.mp hyB
    exact hyC (closedC x hxC y (Finset.mem_erase.mpr ⟨hyr, hyS⟩) hxy)
  have hconnA : (G.induce (A : Set V)).Connected := by
    apply connected_induce_of_boundary G S A hAS hrA hconn
    intro x hx hxr y hy hxy
    by_cases hyr : y = r
    · simpa [hyr] using hrA
    · have hxC : x ∈ C := (Finset.mem_insert.mp hx).resolve_left hxr
      exact Finset.mem_insert_of_mem (closedC x hxC y
        (Finset.mem_erase.mpr ⟨hyr, hy⟩) hxy)
  have hconnB : (G.induce (B : Set V)).Connected := by
    apply connected_induce_of_boundary G S B hBS hrB hconn
    intro x hx hxr y hy hxy
    by_cases hyr : y = r
    · simpa [hyr] using hrB
    · apply Finset.mem_sdiff.mpr
      refine ⟨hy, ?_⟩
      intro hyC
      obtain ⟨hxS, hxC⟩ := Finset.mem_sdiff.mp hx
      exact hxC (closedC y hyC x (Finset.mem_erase.mpr ⟨hxr, hxS⟩) hxy.symm)
  exact ⟨A, B, hAB, hinter, hcardA, hcardB, hltA, hltB, hcross, hconnA, hconnB⟩

end P62
end P62_Part_CutVertex

section P62_Part_Brooks



/-
Copyright (c) 2026 Brian Rabern. All rights reserved.
Released under Apache 2.0 license as described in the source repository LICENSE.
Authors: Brian Rabern and Opus 5.

Ordinary Brooks proof adapted from plby/lean-proofs commit
8822f7ddef30fadbd92e1c6ab4ed897af356af5e, modules
ErdosProblems.Erdos1091.BrooksOddCycle, BrooksVertexLemmas, and Brooks.
The proof follows Landon Rabern, Yet another proof of Brooks' theorem,
Discrete Mathematics 346 (2023), 113261.

The connected complete-graph and odd-cycle wrappers are adapted from
The Omega Institute trureturing commit 7749f67b4f7a8e6d08fd5cb20dfb9ab9b0a2966a,
D5/S3/Combinatorics/Graph/Brooks/General.lean.
Changes: combined import closure, module framing, and pinned-Mathlib compatibility.
-/

/-!
# Bipartite graphs and odd cycles

This file proves that a graph is `2`-colorable if and only if it contains no odd cycle, which is
recorded as a TODO in `Mathlib/Combinatorics/SimpleGraph/Bipartite.lean`.

Mathlib already knows `two_colorable_iff_forall_loop_even`: a graph is `2`-colorable iff every
*closed walk* has even length. So the entire content that is missing is the passage from closed
walks to cycles:

> a closed walk of odd length yields a *cycle* of odd length.

That is `hasOddCycle_of_odd_length` below. It is proved by induction on an upper bound for the
length, peeling the first edge to write `w = cons h p`. By `Walk.cons_isCycle_iff`, `cons h p` is a
cycle exactly when `p` is a path avoiding the edge `uv`, which gives three cases:

* `p` is a path avoiding `uv`: then `w` is already an odd cycle.
* `p` is a path using `uv`: then `p` *is* that edge by `IsPath.length_eq_one_of_mem_edges`, so `w`
  has length `2`, contradicting oddness.
* `p` is not a path: some vertex repeats, and `w` splits into two strictly shorter closed walks
  whose lengths sum to `w.length`. One of them is odd, so the induction hypothesis applies.

## Main declarations

* `SimpleGraph.HasOddCycle`: `G` contains a cycle of odd length.
* `SimpleGraph.hasOddCycle_of_odd_length`: an odd closed walk yields an odd cycle.
* `SimpleGraph.colorable_two_iff_not_hasOddCycle`: `G.Colorable 2 ↔ ¬G.HasOddCycle`.
* `SimpleGraph.isBipartite_iff_not_hasOddCycle`: the same, phrased with `IsBipartite`.
-/

section

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V}

/-- `G` contains a cycle of odd length. -/
def HasOddCycle (G : SimpleGraph V) : Prop :=
  ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length

/-- An odd cycle is in particular an odd closed walk. -/
theorem exists_odd_length_of_hasOddCycle (h : G.HasOddCycle) :
    ∃ (u : V) (w : G.Walk u u), Odd w.length := by
  obtain ⟨v, c, _, hodd⟩ := h
  exact ⟨v, c, hodd⟩

/-- Induction for `hasOddCycle_of_odd_length`, on an upper bound for the length of the walk. -/
private theorem hasOddCycle_aux :
    ∀ (n : ℕ) {u : V} (w : G.Walk u u), w.length ≤ n → Odd w.length → G.HasOddCycle := by
  intro n
  induction n with
  | zero =>
    intro u w hlen hodd
    rw [Nat.le_zero.1 hlen] at hodd
    simp at hodd
  | succ k ih =>
    intro u w hlen hodd
    classical
    cases w with
    | nil => simp at hodd
    | @cons _ v _ h p =>
      rw [Walk.length_cons] at hlen hodd
      by_cases hp : p.IsPath
      · by_cases he : s(u, v) ∈ p.edges
        · -- `p` is a path from `v` to `u` using the edge `uv`, so `p` *is* that edge and the closed
          -- walk has length `2`, contradicting oddness.
          exact absurd (hp.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he) ▸ hodd) (by simp)
        · -- `p` is a path avoiding `uv`, so `cons h p` is already an odd cycle.
          exact ⟨u, Walk.cons h p, (Walk.cons_isCycle_iff p h).2 ⟨hp, he⟩, by
            rwa [Walk.length_cons]⟩
      · -- `p` is not a path, so some vertex `x` occurs twice in `p.support`. Writing
        -- `p = A ++ (cons hb (C ++ D))` where `A : Walk v x`, `C : Walk _ x` and `D : Walk x u`,
        -- the two closed walks `cons hb C : Walk x x` and `cons h (A ++ D) : Walk u u` have lengths
        -- `C.length + 1` and `A.length + D.length + 1`, summing to `w.length`. Both are nonzero, so
        -- both are strictly shorter than `w`, and one of them is odd.
        rw [Walk.isPath_def] at hp
        obtain ⟨x, hdup⟩ := List.exists_duplicate_iff_not_nodup.2 hp
        have hx : x ∈ p.support := hdup.mem
        -- Split `p` at the first occurrence of `x`.
        have hspec := p.take_spec hx
        have hA1 : (p.takeUntil x hx).support.count x = 1 := p.count_support_takeUntil_eq_one hx
        -- `x` occurs again after the split, so the second piece is not `nil`.
        have hBt : 1 ≤ (p.dropUntil x hx).support.tail.count x := by
          have hsupp : p.support
              = (p.takeUntil x hx).support ++ (p.dropUntil x hx).support.tail :=
            (congrArg Walk.support hspec.symm).trans (Walk.support_append _ _)
          have hsplit : p.support.count x
              = (p.takeUntil x hx).support.count x + (p.dropUntil x hx).support.tail.count x := by
            rw [hsupp, List.count_append]
          have := List.duplicate_iff_two_le_count.1 hdup
          lia
        have hBnil : ¬(p.dropUntil x hx).Nil := by
          intro hnil
          rw [Walk.nil_iff_support_eq.1 hnil] at hBt
          simp at hBt
        obtain ⟨y, hb, Bt, hBeq⟩ := Walk.not_nil_iff.1 hBnil
        have hx2 : x ∈ Bt.support := by
          have hsupp : (p.dropUntil x hx).support.tail = Bt.support := by rw [hBeq]; simp
          rw [hsupp] at hBt
          exact List.count_pos_iff.1 (by lia)
        -- Split the second piece again at the next occurrence of `x`.
        have hspec2 := Bt.take_spec hx2
        -- Length bookkeeping: the two loops partition the length of `w`.
        have hlenp : p.length
            = (p.takeUntil x hx).length + (p.dropUntil x hx).length :=
          (congrArg Walk.length hspec.symm).trans (Walk.length_append _ _)
        have hlenB : (p.dropUntil x hx).length = Bt.length + 1 := by rw [hBeq]; simp
        have hlenBt : (Bt.takeUntil x hx2).length + (Bt.dropUntil x hx2).length = Bt.length :=
          ((Walk.length_append _ _).symm.trans (congrArg Walk.length hspec2))
        rcases Nat.even_or_odd (Walk.cons hb (Bt.takeUntil x hx2)).length with hev | hod
        · -- The loop through `x` is even, so the loop through `u` is odd.
          refine ih (Walk.cons h ((p.takeUntil x hx).append (Bt.dropUntil x hx2))) ?_ ?_
          · simp only [Walk.length_cons, Walk.length_append]
            lia
          · simp only [Walk.length_cons, Walk.length_append] at *
            rw [Nat.odd_iff] at hodd ⊢
            rw [Nat.even_iff] at hev
            omega
        · -- The loop through `x` is itself odd.
          refine ih (Walk.cons hb (Bt.takeUntil x hx2)) ?_ hod
          simp only [Walk.length_cons]
          lia

/-- A closed walk of odd length yields a cycle of odd length. -/
theorem hasOddCycle_of_odd_length {u : V} (w : G.Walk u u) (hodd : Odd w.length) :
    G.HasOddCycle :=
  hasOddCycle_aux _ w le_rfl hodd

/-- **A graph is `2`-colorable iff it contains no odd cycle.** -/
theorem colorable_two_iff_not_hasOddCycle : G.Colorable 2 ↔ ¬G.HasOddCycle := by
  rw [two_colorable_iff_forall_loop_even]
  constructor
  · rintro h ⟨v, c, _, hodd⟩
    exact (Nat.not_odd_iff_even.2 (h v c)) hodd
  · intro h u w
    rw [← Nat.not_odd_iff_even]
    exact fun hodd => h (hasOddCycle_of_odd_length w hodd)

/-- **A graph is bipartite iff it contains no odd cycle.** -/
theorem isBipartite_iff_not_hasOddCycle : G.IsBipartite ↔ ¬G.HasOddCycle :=
  colorable_two_iff_not_hasOddCycle

end SimpleGraph

end

section

/-!
# Extra colouring lemmas used by Brooks

These lemmas are not yet in mathlib `master` (as of the pin used by this project). They support
Rabern's inductive proof: deleting a low-degree vertex, and the greedy `Δ+1` bound.
-/

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- If deleting a vertex `v` leaves an `n`-colorable graph and `v` has fewer than `n` neighbors,
then `G` itself is `n`-colorable: color `G` with `v` removed, then give `v` one of the colors that
does not appear on any neighbor of `v`. -/
theorem Colorable.of_induce_compl_singleton {v : V} [Fintype (G.neighborSet v)]
    (h : (G.induce {v}ᶜ).Colorable n) (hv : G.degree v < n) : G.Colorable n := by
  classical
  obtain ⟨C⟩ := h
  have : NeZero n := ⟨by lia⟩
  -- Extend `C` to all of `V`; the color it assigns to `v` itself is irrelevant.
  obtain ⟨f, hf⟩ : ∃ f : V → Fin n, ∀ (u : V) (hu : u ≠ v),
      f u = C ⟨u, Set.mem_compl_singleton_iff.2 hu⟩ :=
    ⟨fun u => if hu : u = v then 0 else C ⟨u, Set.mem_compl_singleton_iff.2 hu⟩,
      fun _ hu => dif_neg hu⟩
  -- As `v` has fewer than `n` neighbors, some color `a` is unused on them.
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (G.neighborFinset v).image f := by
    have hlt : ((G.neighborFinset v).image f).card < n := by
      refine lt_of_le_of_lt Finset.card_image_le ?_
      rwa [card_neighborFinset_eq_degree]
    obtain ⟨a, ha⟩ : (((G.neighborFinset v).image f)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      lia
    exact ⟨a, Finset.mem_compl.1 ha⟩
  have key : ∀ {q : V}, G.Adj v q → Function.update f v a v ≠ Function.update f v a q := by
    intro q hq
    rw [Function.update_self, Function.update_of_ne (G.ne_of_adj hq).symm]
    intro hc
    apply ha
    rw [hc]
    exact Finset.mem_image_of_mem f ((G.mem_neighborFinset v q).2 hq)
  have hvalid : ∀ {x y : V}, G.Adj x y →
      Function.update f v a x ≠ Function.update f v a y := by
    intro x y hxy
    rcases eq_or_ne x v with hx | hx
    · rw [hx] at hxy ⊢
      exact key hxy
    rcases eq_or_ne y v with hy | hy
    · rw [hy] at hxy ⊢
      exact (key hxy.symm).symm
    rw [Function.update_of_ne hx, Function.update_of_ne hy, hf x hx, hf y hy]
    exact C.valid hxy
  exact ⟨Coloring.mk (Function.update f v a) hvalid⟩

/-! ### Greedy coloring

A greedy coloring is built by coloring the vertices one at a time, giving each new vertex a color
that is missing from its already-colored neighbors. `Colorable.of_induce_insert` is the single
step of this process, and `colorable_maxDegree_succ` is the resulting bound.
-/

/-- The greedy step: if `G` restricted to `s` is `n`-colorable and `v` has fewer than `n` neighbors
*inside* `s`, then `G` restricted to `insert v s` is `n`-colorable. Note that only the neighbors of
`v` that are already colored are counted, so `v` may well have `n` or more neighbors in total. -/
theorem Colorable.of_induce_insert [DecidableEq V] {s : Finset V} {v : V}
    [Fintype (G.neighborSet v)] (h : (G.induce (↑s : Set V)).Colorable n)
    (hlt : (G.neighborFinset v ∩ s).card < n) :
    (G.induce (↑(insert v s) : Set V)).Colorable n := by
  classical
  obtain ⟨C⟩ := h
  have : NeZero n := ⟨by lia⟩
  -- Spread `C` out to a total function; its values outside `s` are irrelevant.
  obtain ⟨f, hf⟩ : ∃ f : V → Fin n, ∀ (u : V) (hu : u ∈ s), f u = C ⟨u, hu⟩ :=
    ⟨fun u => if hu : u ∈ s then C ⟨u, hu⟩ else 0, fun _ hu => dif_pos hu⟩
  -- As `v` has fewer than `n` neighbors in `s`, some color `a` is unused on them.
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (G.neighborFinset v ∩ s).image f := by
    have hcard : ((G.neighborFinset v ∩ s).image f).card < n :=
      lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨a, ha⟩ : (((G.neighborFinset v ∩ s).image f)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      lia
    exact ⟨a, Finset.mem_compl.1 ha⟩
  have hfree : ∀ w, G.Adj v w → w ∈ s → f w ≠ a := fun w hw hws hc =>
    ha (hc ▸ Finset.mem_image_of_mem f
      (Finset.mem_inter.2 ⟨(G.mem_neighborFinset v w).2 hw, hws⟩))
  refine ⟨Coloring.mk (fun u => if u.1 = v then a else f u.1) ?_⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
  have hadj : G.Adj x y := hxy
  rcases eq_or_ne x v with hxv | hxv
  · rcases eq_or_ne y v with hyv | hyv
    · exact absurd (hxv.trans hyv.symm) hadj.ne
    · rw [if_pos hxv, if_neg hyv]
      exact (hfree y (hxv ▸ hadj) (hy.resolve_left hyv)).symm
  · rcases eq_or_ne y v with hyv | hyv
    · rw [if_neg hxv, if_pos hyv]
      exact hfree x (hyv ▸ hadj.symm) (hx.resolve_left hxv)
    · rw [if_neg hxv, if_neg hyv, hf x (hx.resolve_left hxv), hf y (hy.resolve_left hyv)]
      exact C.valid hadj

/-- Every finite induced subgraph of `G` is `(G.maxDegree + 1)`-colorable, by greedily adding one
vertex at a time. -/
theorem colorable_induce_maxDegree_succ [Fintype V] [DecidableRel G.Adj] (s : Finset V) :
    (G.induce (↑s : Set V)).Colorable (G.maxDegree + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    exact .of_isEmpty _
  | insert a s _ ih =>
    refine ih.of_induce_insert ?_
    calc (G.neighborFinset a ∩ s).card
        ≤ (G.neighborFinset a).card := Finset.card_le_card Finset.inter_subset_left
      _ = G.degree a := card_neighborFinset_eq_degree ..
      _ < G.maxDegree + 1 := Nat.lt_succ_of_le (G.degree_le_maxDegree a)

variable (G) in
/-- **Greedy coloring bound**: a finite graph is `(G.maxDegree + 1)`-colorable, since when a vertex
is colored it has at most `G.maxDegree` neighbors, so some color is still available for it. -/
theorem colorable_maxDegree_succ [Fintype V] [DecidableRel G.Adj] :
    G.Colorable (G.maxDegree + 1) := by
  have h := colorable_induce_maxDegree_succ (G := G) Finset.univ
  rw [Finset.coe_univ] at h
  exact (colorable_congr G.induceUnivIso).1 h

variable (G) in
/-- **Greedy coloring bound**, stated for the chromatic number. -/
theorem chromaticNumber_le_maxDegree_succ [Fintype V] [DecidableRel G.Adj] :
    G.chromaticNumber ≤ G.maxDegree + 1 := by
  simpa using G.colorable_maxDegree_succ.chromaticNumber_le


end SimpleGraph

end

/-
Copyright (c) 2026 Brian Rabern. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brian Rabern and Opus 5
-/


/-!
# Brooks' theorem

This file develops Rabern's inductive proof of Brooks' theorem (maximal independent set deletion
and clique / odd-cycle surgery with path-extension colouring).

## The statement being proved

Following Rabern, the theorem is stated in the form

> if `χ(G) = Δ(G) + 1` then either `G` contains `K_{Δ(G)+1}`, or `Δ(G) = 2` and `G` contains an
> odd cycle.

## References

* L. Rabern, *Yet another proof of Brooks' theorem*, Discrete Math. **346** (2023), 113261.
  https://doi.org/10.1016/j.disc.2022.113261
  (primary source for the inductive argument formalized here)
* D. W. Cranston and L. Rabern, *Brooks' theorem and beyond*, J. Graph Theory **80** (2015),
  no. 3, 199–225. https://doi.org/10.1002/jgt.21847 · arXiv:1403.0479
  (survey; a referee of this paper asked that the short proof be made public)
* R. L. Brooks, *On colouring the nodes of a network*, Proc. Cambridge Philos. Soc. **37** (1941),
  194–197.

## Status

The inductive argument is complete: STEPs 1–11, low-degree deletion, the independent-set branch,
clique surgery (including the odd-cycle triangle `C_3`), longer-odd-cycle surgery (`C_5`, `C_7`, …)
via `Colorable.of_rabern_path_extension`, and the main theorem `brooks` are fully proved.
-/


section

universe u

namespace SimpleGraph

variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-! ### Auxiliary notions -/

/-- `K⁻ₙ₊₂`: the complete graph on `Fin (n + 2)` with the single edge `{0, 1}` removed.

So `K⁻_{k+1}` is `cliqueMinusEdge (k - 1)` for `k ≥ 3`. -/
def cliqueMinusEdge (n : ℕ) : SimpleGraph (Fin (n + 2)) :=
  (⊤ : SimpleGraph (Fin (n + 2))).deleteEdges {s(0, 1)}

lemma cliqueMinusEdge_le_top (n : ℕ) :
    cliqueMinusEdge n ≤ (⊤ : SimpleGraph (Fin (n + 2))) :=
  deleteEdges_le _

theorem cliqueFree_of_cliqueMinusEdge_free {k : ℕ}
    (h : ¬ cliqueMinusEdge k ⊑ G) : G.CliqueFree (k + 2) := by
  intro s hs
  exact h <| (IsContained.of_le (cliqueMinusEdge_le_top k)).trans <|
    not_cliqueFree_iff_top_isContained (k + 2) |>.1 fun hcf => hcf s hs

/-- An equivalence with `σ 0 = a` and `σ 1 = b`, assuming `a ≠ b`. -/
def finPlaceTwo {n : ℕ} (a b : Fin (n + 2)) (_hne : a ≠ b) : Fin (n + 2) ≃ Fin (n + 2) :=
  (Equiv.swap 0 a).trans (Equiv.swap (Equiv.swap 0 a 1) b)

lemma finPlaceTwo_zero {n : ℕ} (a b : Fin (n + 2)) (hne : a ≠ b) :
    finPlaceTwo a b hne 0 = a := by
  simp only [finPlaceTwo, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_def]
  split_ifs <;> simp_all

lemma finPlaceTwo_one {n : ℕ} (a b : Fin (n + 2)) (hne : a ≠ b) :
    finPlaceTwo a b hne 1 = b := by
  simp [finPlaceTwo, Equiv.swap_apply_left]

/-! ### Ingredient lemmas -/

/-- STEP 1: the case `Δ(G) ≤ 2`. -/
theorem colorable_maxDegree_of_maxDegree_le_two [Fintype V] [DecidableRel G.Adj]
    (_h2 : G.maxDegree ≤ 2) (hcf : G.CliqueFree (G.maxDegree + 1))
    (hodd : G.maxDegree = 2 → ¬G.HasOddCycle) :
    G.Colorable G.maxDegree := by
  match hΔ : G.maxDegree with
  | 0 =>
    rw [hΔ] at hcf
    refine colorable_zero_iff.2 ?_
    by_contra hne
    rw [not_isEmpty_iff] at hne
    obtain ⟨v⟩ := hne
    exact hcf {v} ⟨by simp [isClique_iff], by simp⟩
  | 1 =>
    rw [hΔ, cliqueFree_two] at hcf
    exact colorable_one_iff.2 hcf
  | 2 =>
    exact colorable_two_iff_not_hasOddCycle.2 (hodd hΔ)
  | k + 3 =>
    lia

/-- STEP 3a: every finite graph has a maximal independent set. -/
theorem exists_maximal_isIndepSet (G : SimpleGraph V) [Finite V] :
    ∃ I : Set V, Maximal G.IsIndepSet I := by
  obtain ⟨s, hs⟩ := G.maximumIndepSet_exists
  exact ⟨↑s, hs.isMaximalIndepSet s⟩

/-- STEP 3b: a maximal independent set is dominating. -/
theorem Maximal.exists_adj_of_notMem {I : Set V} (hI : Maximal G.IsIndepSet I) {v : V}
    (hv : v ∉ I) : ∃ w ∈ I, G.Adj v w := by
  by_contra hcon
  push Not at hcon
  have hindep : G.IsIndepSet (insert v I) := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact hcon y hy
    · rcases hy with rfl | hy
      · exact fun hadj => hcon x hx hadj.symm
      · exact hI.1 hx hy hxy
  exact hv (hI.2 hindep (Set.subset_insert v I) (Set.mem_insert v I))

/-- STEP 3c: deleting a maximal independent set drops the maximum degree. -/
theorem maxDegree_induce_compl_lt_of_maximal [Fintype V] [DecidableRel G.Adj]
    {I : Set V} [DecidablePred (· ∈ I)] [Nonempty ↥(Iᶜ : Set V)]
    (hI : Maximal G.IsIndepSet I) :
    (G.induce (Iᶜ : Set V)).maxDegree < G.maxDegree := by
  classical
  obtain ⟨⟨v0, hv0⟩⟩ := ‹Nonempty ↥(Iᶜ : Set V)›
  obtain ⟨w0, _, hw0⟩ := Maximal.exists_adj_of_notMem hI (v := v0)
    (Set.notMem_of_mem_compl hv0)
  have hdeg0 : 0 < G.degree v0 := by
    rw [← card_neighborFinset_eq_degree, Finset.card_pos]
    exact ⟨w0, (G.mem_neighborFinset v0 w0).2 hw0⟩
  have hpos : 0 < G.maxDegree := lt_of_lt_of_le hdeg0 (G.degree_le_maxDegree v0)
  refine (maxDegree_le_of_forall_degree_le (G.induce (Iᶜ : Set V)) (G.maxDegree - 1)
    fun v => ?_).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)
  obtain ⟨w, hwI, hwadj⟩ := Maximal.exists_adj_of_notMem hI (v := ↑v)
    (Set.notMem_of_mem_compl v.property)
  have hsubset :
      ((G.induce (Iᶜ : Set V)).neighborFinset v).map (.subtype (· ∈ (Iᶜ : Set V))) ⊆
        (G.neighborFinset ↑v).erase w := by
    intro x hx
    rcases Finset.mem_map.1 hx with ⟨a, ha, rfl⟩
    have ha' : G.Adj ↑v ↑a := by simpa [mem_neighborFinset, comap_adj] using ha
    have hne : ↑a ≠ w := fun h =>
      Set.notMem_of_mem_compl (h ▸ a.property : w ∈ Iᶜ) hwI
    exact Finset.mem_erase.2 ⟨hne, (G.mem_neighborFinset _ _).2 ha'⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_map, card_neighborFinset_eq_degree] at hcard
  have herase :
      ((G.neighborFinset ↑v).erase w).card + 1 = G.degree ↑v := by
    rw [Finset.card_erase_add_one ((G.mem_neighborFinset _ _).2 hwadj),
      card_neighborFinset_eq_degree]
  have := G.degree_le_maxDegree (↑v)
  omega

/-- STEP 4: deleting an independent set costs at most one color. -/
theorem Colorable.of_induce_compl_isIndepSet {I : Set V} (hI : G.IsIndepSet I)
    (h : (G.induce (Iᶜ : Set V)).Colorable n) :
    G.Colorable (n + 1) := by
  obtain ⟨C⟩ := h
  classical
  let color : V → Fin (n + 1) := fun v =>
    if hv : v ∈ I then Fin.last n
    else Fin.castSucc (C ⟨v, Set.mem_compl hv⟩)
  refine ⟨Coloring.mk color fun {x y} hxy => ?_⟩
  dsimp [color]
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I
  · exact absurd hxy (hI hx hy hxy.ne)
  · simp [hx, hy, Fin.ne_of_gt (Fin.castSucc_lt_last _)]
  · simp [hx, hy, Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  · have hxy' : (G.induce (Iᶜ : Set V)).Adj ⟨x, Set.mem_compl hx⟩ ⟨y, Set.mem_compl hy⟩ := hxy
    simp only [hx, hy, ↓reduceDIte]
    exact Fin.castSucc_inj.ne.mpr (C.valid hxy')

/-- STEP 5: if no vertex has degree below `Δ`, the graph is `Δ`-regular. -/
theorem isRegularOfDegree_maxDegree_of_forall_le [Fintype V] [DecidableRel G.Adj]
    (h : ∀ v, G.maxDegree ≤ G.degree v) :
    G.IsRegularOfDegree G.maxDegree :=
  fun v => le_antisymm (G.degree_le_maxDegree v) (h v)

/-- STEP 6: in a `k`-regular `G` with `1 ≤ k`, a vertex of a `(k-1)`-regular induced subgraph
`Q ⊆ Iᶜ` has exactly one neighbor in `I`. -/
theorem existsUnique_adj_mem_of_isRegular [Fintype V] [DecidableRel G.Adj] {k : ℕ}
    (hk : 1 ≤ k) (hG : G.IsRegularOfDegree k) {I Q : Set V} (hI : Maximal G.IsIndepSet I)
    (hQI : Q ⊆ Iᶜ) [DecidablePred (· ∈ Q)]
    (hQ : (G.induce Q).IsRegularOfDegree (k - 1)) (v : V) (hv : v ∈ Q) :
    ∃! w, w ∈ I ∧ G.Adj v w := by
  classical
  have hdegQ : (G.induce Q).degree ⟨v, hv⟩ = k - 1 := hQ _
  have hinter : (G.neighborFinset v ∩ Q.toFinset).card = k - 1 := by
    have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := Q) ⟨v, hv⟩)
    simpa [card_neighborFinset_eq_degree, hdegQ] using hmap.symm
  have hsum :
      (G.neighborFinset v ∩ Q.toFinset).card + (G.neighborFinset v \ Q.toFinset).card =
        G.degree v := by
    rw [← card_neighborFinset_eq_degree, add_comm, Finset.card_sdiff_add_card_inter]
  have hout : (G.neighborFinset v \ Q.toFinset).card = 1 := by
    have hdeg := hG v
    omega
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hout
  have hwmem : w ∈ G.neighborFinset v \ Q.toFinset := by simp [hw]
  have hwAdj : G.Adj v w := (G.mem_neighborFinset _ _).1 (Finset.mem_sdiff.1 hwmem).1
  have hwI : w ∈ I := by
    obtain ⟨w', hw'I, hw'Adj⟩ := Maximal.exists_adj_of_notMem hI (v := v)
      (Set.notMem_of_mem_compl (hQI hv))
    have hw'out : w' ∈ G.neighborFinset v \ Q.toFinset := by
      refine Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hw'Adj, ?_⟩
      simp only [Set.mem_toFinset]
      exact fun hq => absurd hw'I (Set.notMem_of_mem_compl (hQI hq))
    have : w' = w := by rw [hw] at hw'out; simpa using hw'out
    rwa [← this]
  refine ⟨w, ⟨hwI, hwAdj⟩, ?_⟩
  intro w' ⟨hw'I, hw'Adj⟩
  have hw'out : w' ∈ G.neighborFinset v \ Q.toFinset := by
    refine Finset.mem_sdiff.2 ⟨(G.mem_neighborFinset _ _).2 hw'Adj, ?_⟩
    simp only [Set.mem_toFinset]
    exact fun hq => absurd hw'I (Set.notMem_of_mem_compl (hQI hq))
  rw [hw] at hw'out
  simpa using hw'out

/-- STEP 7: on a connected graph, a non-constant labelling has an edge with distinct labels. -/
theorem Connected.exists_adj_ne_of_ne {β : Type*} (hG : G.Connected) (f : V → β) {a b : V}
    (hab : f a ≠ f b) :
    ∃ u v, G.Adj u v ∧ f u ≠ f v := by
  obtain ⟨p⟩ := hG a b
  induction p with
  | nil => exact (hab rfl).elim
  | @cons u v w h q ih =>
    by_cases hf : f u = f v
    · exact ih (hf ▸ hab)
    · exact ⟨u, v, h, hf⟩

/-- STEP 8a: a complete graph has a Hamiltonian path between any two distinct vertices. -/
theorem exists_isHamiltonian_walk_top [Finite V] [DecidableEq V] {y z : V} (hyz : y ≠ z) :
    ∃ p : (⊤ : SimpleGraph V).Walk y z, p.IsHamiltonian := by
  classical
  let := Fintype.ofFinite V
  have key : ∀ (s : Finset V) (a b : V), a ≠ b → a ∉ s → b ∉ s →
      ∃ p : (⊤ : SimpleGraph V).Walk a b,
        p.IsPath ∧ p.support.toFinset = insert a (insert b s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro a b hab _ _
      refine ⟨Walk.cons ((top_adj a b).2 hab) Walk.nil, ?_, ?_⟩
      · exact (Walk.cons_isPath_iff _ _).2 ⟨Walk.IsPath.nil, by simp [hab]⟩
      · simp
    | insert x s hx ih =>
      intro a b hab ha hb
      have hxa : x ≠ a := fun h => ha (h ▸ Finset.mem_insert_self _ _)
      have hxb : x ≠ b := fun h => hb (h ▸ Finset.mem_insert_self _ _)
      have has : a ∉ s := fun h => ha (Finset.mem_insert_of_mem h)
      have hbs : b ∉ s := fun h => hb (Finset.mem_insert_of_mem h)
      obtain ⟨p, hp, hsup⟩ := ih x b hxb (by simp [hx]) hbs
      have hadj : (⊤ : SimpleGraph V).Adj a x := (top_adj a x).2 hxa.symm
      refine ⟨Walk.cons hadj p, (Walk.cons_isPath_iff _ _).2 ⟨hp, ?_⟩, ?_⟩
      · intro hmem
        have : a ∈ p.support.toFinset := List.mem_toFinset.2 hmem
        rw [hsup] at this
        simp only [Finset.mem_insert] at this
        rcases this with rfl | h
        · exact hxa rfl
        · rcases h with rfl | hin
          · exact hab rfl
          · exact has hin
      · simp only [Walk.support_cons, List.toFinset_cons, hsup]
        ext; simp; tauto
  obtain ⟨p, hp, hsup⟩ := key ((Finset.univ.erase y).erase z) y z hyz (by simp) (by simp)
  refine ⟨p, hp.isHamiltonian_of_mem fun w => List.mem_toFinset.1 ?_⟩
  rw [hsup]
  simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_univ]
  tauto

theorem exists_isHamiltonian_walk_of_isCycle_snd [DecidableEq V] {y : V} {c : G.Walk y y}
    (hc : c.IsCycle) (hspan : ∀ t, t ∈ c.support) :
    ∃ p : G.Walk y c.snd, p.IsHamiltonian := by
  have hnil : ¬c.Nil := hc.not_nil
  have hadj := c.adj_snd hnil
  have hsupp : c.support = y :: c.tail.support := by
    conv_lhs => rw [← c.cons_tail_eq hnil]
    simp [Walk.support_cons]
  have hc' : (Walk.cons hadj c.tail).IsCycle := by rwa [c.cons_tail_eq hnil]
  obtain ⟨hp, _⟩ := (Walk.cons_isCycle_iff c.tail hadj).1 hc'
  refine ⟨c.tail.reverse, Walk.IsPath.isHamiltonian_of_mem
    ((Walk.isPath_reverse_iff _).2 hp) fun t => ?_⟩
  have ht := hspan t
  rw [hsupp, List.mem_cons] at ht
  simp only [Walk.support_reverse, List.mem_reverse]
  exact ht.elim (fun h => h ▸ c.tail.end_mem_support) id

/-- STEP 8b: a spanning cycle yields a Hamiltonian path between the endpoints of any cycle edge. -/
theorem exists_isHamiltonian_walk_of_isCycle [DecidableEq V] {y : V} {c : G.Walk y y}
    (hc : c.IsCycle) (hspan : ∀ t, t ∈ c.support) {z : V}
    (hz_edge : s(y, z) ∈ c.edges) :
    ∃ p : G.Walk y z, p.IsHamiltonian := by
  have hnil : ¬c.Nil := hc.not_nil
  have hadj := c.adj_snd hnil
  have hedges : c.edges = s(y, c.snd) :: c.tail.edges := by
    conv_lhs => rw [← c.cons_tail_eq hnil]
    simp [Walk.edges_cons]
  by_cases hz : z = c.snd
  · exact hz ▸ exists_isHamiltonian_walk_of_isCycle_snd hc hspan
  · have hmem : s(y, z) ∈ c.tail.edges := by
      rw [hedges, List.mem_cons] at hz_edge
      exact hz_edge.resolve_left fun hEq => by
        cases Sym2.eq_iff.mp hEq with
        | inl h => exact hz h.2
        | inr h => exact hadj.ne h.1
    have hc' : (Walk.cons hadj c.tail).IsCycle := by rwa [c.cons_tail_eq hnil]
    have hp : c.tail.IsPath := ((Walk.cons_isCycle_iff c.tail hadj).1 hc').1
    have hzpen : z = c.penultimate := by
      have h := hp.eq_penultimate_of_mem_edges hmem
      cases c with
      | nil => exact (hnil Walk.nil_nil).elim
      | cons hadj' p =>
        have hc'' : (Walk.cons hadj' p).IsCycle := hc
        have hpnnil : ¬p.Nil := Walk.not_nil_of_isCycle_cons hc''
        have h' : z = p.penultimate := by simpa using h
        exact h'.trans (Walk.penultimate_cons_of_not_nil hadj' p hpnnil).symm
    have hzR : z = c.reverse.snd := hzpen.trans (Walk.snd_reverse c).symm
    have hspanR : ∀ t, t ∈ c.reverse.support := fun t => by simp [hspan t]
    exact hzR ▸ exists_isHamiltonian_walk_of_isCycle_snd hc.reverse hspanR

/-- STEP 9: adding one edge raises the maximum degree by at most one. -/
theorem degree_sup_edge_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (u w v : V) :
    (G ⊔ edge u w).degree v ≤ G.degree v + 1 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, neighborFinset_sup]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  have ha' : (edge u w).Adj v a := (mem_neighborFinset _ _ _).1 ha
  have hb' : (edge u w).Adj v b := (mem_neighborFinset _ _ _).1 hb
  simp only [edge_adj] at ha' hb'
  aesop

theorem maxDegree_sup_edge_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u w : V) :
    (G ⊔ edge u w).maxDegree ≤ G.maxDegree + 1 := by
  classical
  exact maxDegree_le_of_forall_degree_le _ _ fun v =>
    (degree_sup_edge_le (G := G) u w v).trans (Nat.succ_le_succ (G.degree_le_maxDegree v))

/-- STEP 10: if `G` has no `K⁻_{k+2}`, then adding one edge cannot create a `K_{k+2}`. -/
theorem cliqueFree_sup_edge_of_cliqueMinusEdge_free {k : ℕ} (u w : V)
    (h : ¬ cliqueMinusEdge k ⊑ G) :
    (G ⊔ edge u w).CliqueFree (k + 2) := by
  classical
  have hcf : G.CliqueFree (k + 2) := cliqueFree_of_cliqueMinusEdge_free h
  by_cases hne : u = w
  · subst hne; simpa [sup_edge_self] using hcf
  by_cases hadj : G.Adj u w
  · simpa [sup_edge_of_adj G hadj] using hcf
  intro s hs
  have hu : u ∈ s := hcf.mem_of_sup_edge_isNClique hs
  have hw : w ∈ s := by
    have hs' : (G ⊔ edge w u).IsNClique (k + 2) s := by rwa [edge_comm]
    exact hcf.mem_of_sup_edge_isNClique hs'
  let e : Fin (k + 2) ≃ ↥s := (Finset.equivFinOfCardEq (s := s) hs.card_eq).symm
  let a : Fin (k + 2) := e.symm ⟨u, hu⟩
  let b : Fin (k + 2) := e.symm ⟨w, hw⟩
  have hab : a ≠ b := fun hEq => hne (by
    have := congrArg (fun i => (e i : V)) hEq
    simpa [a, b] using this)
  let σ := finPlaceTwo a b hab
  have hσ0 : σ 0 = a := finPlaceTwo_zero a b hab
  have hσ1 : σ 1 = b := finPlaceTwo_one a b hab
  let f : Fin (k + 2) → V := fun i => ↑(e (σ i))
  have hinj : Function.Injective f := by
    intro x y hxy
    exact σ.injective (e.injective (Subtype.ext hxy))
  have hf0 : f 0 = u := by simp [f, hσ0, a]
  have hf1 : f 1 = w := by simp [f, hσ1, b]
  have hhom : ∀ {x y : Fin (k + 2)}, (cliqueMinusEdge k).Adj x y → G.Adj (f x) (f y) := by
    intro x y hxy
    have hxy' : x ≠ y ∧ s(x, y) ≠ s(0, 1) := by
      simpa [cliqueMinusEdge, deleteEdges_adj, top_adj] using hxy
    have hadjSup : (G ⊔ edge u w).Adj (f x) (f y) := by
      refine hs.isClique (e (σ x)).property (e (σ y)).property ?_
      exact fun hEq => hxy'.1 (hinj hEq)
    rw [sup_adj, edge_adj] at hadjSup
    rcases hadjSup with hG | ⟨hpair, _⟩
    · exact hG
    · have : s(f x, f y) = s(u, w) := by
        rcases hpair with ⟨hxu, hyw⟩ | ⟨hxw, hyu⟩
        · simp [hxu, hyw]
        · rw [hxw, hyu, Sym2.eq_swap]
      have hmap : Sym2.map f s(x, y) = Sym2.map f s(0, 1) := by
        simpa [Sym2.map_mk, hf0, hf1] using this
      have hinj2 : Function.Injective (Sym2.map f) := Sym2.map.injective hinj
      exact absurd (hinj2 hmap) hxy'.2
  exact absurd ⟨Hom.toCopy ⟨f, fun {_ _} => hhom⟩ hinj⟩ h

private theorem neighborFinset_inter_subset_inter_union
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) (s t : Finset V) :
    G.neighborFinset v ∩ s ⊆ G.neighborFinset v ∩ (s ∪ t) := by
  intro x hx
  exact Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1,
    Finset.mem_union_left _ (Finset.mem_inter.1 hx).2⟩

/-- STEP 11: extend a coloring greedily along a path. -/
theorem Colorable.of_induce_union_support [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {s : Finset V} {y z : V} (p : G.Walk y z) (hp : p.IsPath)
    (hcol : (G.induce (↑s : Set V)).Colorable n)
    (hfree : ∀ v ∈ p.support, (G.neighborFinset v ∩ (s ∪ p.support.toFinset)).card < n) :
    (G.induce (↑(s ∪ p.support.toFinset) : Set V)).Colorable n := by
  classical
  induction p generalizing s with
  | @nil u =>
    have hsets : s ∪ (Walk.nil : G.Walk u u).support.toFinset = insert u s := by
      ext x; simp [Walk.support_nil]
    have hgoal : (G.induce (↑(insert u s) : Set V)).Colorable n := by
      by_cases hu : u ∈ s
      · have : insert u s = s := Finset.insert_eq_of_mem hu
        rwa [this]
      · refine Colorable.of_induce_insert hcol ?_
        have hfu : (G.neighborFinset u ∩ (s ∪ {u})).card < n := by
          simpa [Walk.support_nil] using hfree u (by simp [Walk.support_nil])
        exact lt_of_le_of_lt
          (Finset.card_le_card (neighborFinset_inter_subset_inter_union u s {u})) hfu
    exact hsets ▸ hgoal
  | @cons u v w h q ih =>
    have hpq : q.IsPath := ((Walk.cons_isPath_iff h q).1 hp).1
    have hcol_u : (G.induce (↑(insert u s) : Set V)).Colorable n := by
      by_cases hu : u ∈ s
      · have : insert u s = s := Finset.insert_eq_of_mem hu
        rwa [this]
      · refine Colorable.of_induce_insert hcol ?_
        have hfu := hfree u (by simp [Walk.support_cons])
        exact lt_of_le_of_lt
          (Finset.card_le_card
            (neighborFinset_inter_subset_inter_union u s (Walk.cons h q).support.toFinset)) hfu
    have hfree_q : ∀ x ∈ q.support,
        (G.neighborFinset x ∩ (insert u s ∪ q.support.toFinset)).card < n := by
      intro x hx
      have hx' : x ∈ (Walk.cons h q).support := by simp [Walk.support_cons, hx]
      have := hfree x hx'
      refine lt_of_le_of_lt (Finset.card_le_card ?_) this
      intro y hy
      have hy1 := (Finset.mem_inter.1 hy).1
      have hy2 := (Finset.mem_inter.1 hy).2
      refine Finset.mem_inter.2 ⟨hy1, ?_⟩
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, Walk.support_cons,
        List.mem_cons] at hy2 ⊢
      tauto
    have hsets : s ∪ (Walk.cons h q).support.toFinset = insert u s ∪ q.support.toFinset := by
      ext x
      simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_union, Finset.mem_insert,
        List.mem_toFinset]
      tauto
    exact hsets ▸ ih (s := insert u s) hpq hcol_u hfree_q

/-- Same as `of_induce_insert_color`, but returns the colouring and records that old colours on
`s` are preserved and the new vertex gets colour `a`. Assumes `v ∉ s`. -/
theorem exists_coloring_induce_insert_color [DecidableEq V] {s : Finset V} {v : V} {a : Fin n}
    (hv : v ∉ s)
    (C : (G.induce (↑s : Set V)).Coloring (Fin n))
    (ha : ∀ (w : V) (hw : w ∈ s), G.Adj v w → C ⟨w, hw⟩ ≠ a) :
    ∃ C' : (G.induce (↑(insert v s) : Set V)).Coloring (Fin n),
      C' ⟨v, Finset.mem_insert_self v s⟩ = a ∧
        ∀ (u : V) (hu : u ∈ s),
          C' ⟨u, Finset.mem_insert_of_mem hu⟩ = C ⟨u, hu⟩ := by
  classical
  let f : V → Fin n := fun u => if hu : u ∈ s then C ⟨u, hu⟩ else a
  have hf : ∀ (u : V) (hu : u ∈ s), f u = C ⟨u, hu⟩ := fun _ hu => dif_pos hu
  have hfree : ∀ w, G.Adj v w → w ∈ s → f w ≠ a := fun w hw hws hc =>
    ha w hws hw (hf w hws ▸ hc)
  let C' : (G.induce (↑(insert v s) : Set V)).Coloring (Fin n) :=
    Coloring.mk (fun u => if u.1 = v then a else f u.1) <| by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      have hadj : G.Adj x y := hxy
      rcases eq_or_ne x v with hxv | hxv
      · rcases eq_or_ne y v with hyv | hyv
        · exact absurd (hxv.trans hyv.symm) hadj.ne
        · rw [if_pos hxv, if_neg hyv]
          exact (hfree y (hxv ▸ hadj) (hy.resolve_left hyv)).symm
      · rcases eq_or_ne y v with hyv | hyv
        · rw [if_neg hxv, if_pos hyv]
          exact hfree x (hyv ▸ hadj.symm) (hx.resolve_left hxv)
        · rw [if_neg hxv, if_neg hyv, hf x (hx.resolve_left hxv), hf y (hy.resolve_left hyv)]
          exact C.valid hadj
  refine ⟨C', ?_, fun u hu => ?_⟩
  · change (if (v : V) = v then a else f v) = a
    simp
  · have hne : u ≠ v := fun h => hv (h ▸ hu)
    change (if (u : V) = v then a else f u) = C ⟨u, hu⟩
    rw [if_neg hne, hf u hu]

/-- Greedy step with a prescribed free colour (needed when two neighbours share a colour). -/
theorem Colorable.of_induce_insert_color [DecidableEq V] {s : Finset V} {v : V} {a : Fin n}
    (C : (G.induce (↑s : Set V)).Coloring (Fin n))
    (ha : ∀ (w : V) (hw : w ∈ s), G.Adj v w → C ⟨w, hw⟩ ≠ a) :
    (G.induce (↑(insert v s) : Set V)).Colorable n := by
  classical
  by_cases hv : v ∈ s
  · rw [Finset.insert_eq_of_mem hv]
    exact ⟨C⟩
  · obtain ⟨C', _, _⟩ := exists_coloring_induce_insert_color hv C ha
    exact ⟨C'⟩

/-- Same as `of_induce_insert`, returning the colouring with old colours preserved.
Assumes `v ∉ s`. -/
theorem exists_coloring_induce_insert [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {s : Finset V} {v : V} [NeZero n]
    (hv : v ∉ s)
    (C : (G.induce (↑s : Set V)).Coloring (Fin n))
    (hlt : (G.neighborFinset v ∩ s).card < n) :
    ∃ C' : (G.induce (↑(insert v s) : Set V)).Coloring (Fin n),
      ∀ (u : V) (hu : u ∈ s),
        C' ⟨u, Finset.mem_insert_of_mem hu⟩ = C ⟨u, hu⟩ := by
  classical
  let f : V → Fin n := fun u => if hu : u ∈ s then C ⟨u, hu⟩ else 0
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (G.neighborFinset v ∩ s).image f := by
    have hcard : ((G.neighborFinset v ∩ s).image f).card < n :=
      lt_of_le_of_lt Finset.card_image_le hlt
    obtain ⟨a, ha⟩ : (((G.neighborFinset v ∩ s).image f)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; lia
    exact ⟨a, Finset.mem_compl.1 ha⟩
  have hfree : ∀ (w : V) (hw : w ∈ s), G.Adj v w → C ⟨w, hw⟩ ≠ a := fun w hw hadj hEq => by
    have hf : f w = C ⟨w, hw⟩ := dif_pos hw
    have him : f w ∈ (G.neighborFinset v ∩ s).image f :=
      Finset.mem_image_of_mem f (Finset.mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 hadj, hw⟩)
    exact ha (by rwa [hf, hEq] at him)
  obtain ⟨C', _, hpres⟩ := exists_coloring_induce_insert_color hv C hfree
  exact ⟨C', hpres⟩

/-- Greedy step when the already-coloured neighbours use fewer than `n` colours. -/
theorem Colorable.of_induce_insert_image [Fintype V] [DecidableRel G.Adj]
    [DecidableEq V] {s : Finset V} {v : V} [NeZero n]
    (C : (G.induce (↑s : Set V)).Coloring (Fin n))
    (hlt : (((G.neighborFinset v ∩ s).image fun w =>
        if hw : w ∈ s then (C ⟨w, hw⟩ : Fin n) else 0) : Finset (Fin n)).card < n) :
    (G.induce (↑(insert v s) : Set V)).Colorable n := by
  classical
  let f : V → Fin n := fun w => if hw : w ∈ s then C ⟨w, hw⟩ else 0
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a ∉ (G.neighborFinset v ∩ s).image f := by
    have hcard : ((G.neighborFinset v ∩ s).image f).card < n := by simpa [f] using hlt
    obtain ⟨a, ha⟩ : (((G.neighborFinset v ∩ s).image f)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; lia
    exact ⟨a, Finset.mem_compl.1 ha⟩
  exact Colorable.of_induce_insert_color (C := C) (a := a) fun w hw hadj hEq => by
    have hf : f w = C ⟨w, hw⟩ := dif_pos hw
    have : f w ∈ (G.neighborFinset v ∩ s).image f :=
      Finset.mem_image_of_mem f (Finset.mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 hadj, hw⟩)
    exact ha (by rwa [hf, hEq] at this)

/-! ### The `K⁻` extension (STEP 2) -/

section CliqueMinusEdgeColorable

open Classical in
lemma neighborFinset_cliqueMinusEdge_zero (n : ℕ) :
    (cliqueMinusEdge n).neighborFinset (0 : Fin (n + 2)) = (Finset.univ.erase 0).erase 1 := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hadj : (cliqueMinusEdge n).Adj 0 i := (mem_neighborFinset _ _ _).1 hi
    have h := deleteEdges_adj.1 hadj
    have hine : i ≠ 0 := h.1.ne'
    have hine01 : s((0 : Fin (n + 2)), i) ≠ s(0, 1) := by
      simpa [Set.mem_singleton_iff] using h.2
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨hine, Finset.mem_univ _⟩⟩
    intro h1; exact hine01 (h1 ▸ rfl)
  · intro hi
    have hi1 : i ≠ 1 := (Finset.mem_erase.1 hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    apply (mem_neighborFinset _ _ _).2
    refine deleteEdges_adj.2 ⟨(top_adj 0 i).2 hi0.symm, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h01, _⟩
    · exact hi1 rfl
    · exact Fin.zero_ne_one h01

open Classical in
lemma degree_cliqueMinusEdge_zero (n : ℕ) :
    (cliqueMinusEdge n).degree (0 : Fin (n + 2)) = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cliqueMinusEdge_zero,
    Finset.card_erase_of_mem (by simp [Fin.zero_ne_one.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

open Classical in
lemma neighborFinset_cliqueMinusEdge_one (n : ℕ) :
    (cliqueMinusEdge n).neighborFinset (1 : Fin (n + 2)) = (Finset.univ.erase 0).erase 1 := by
  apply Finset.ext
  intro i
  constructor
  · intro hi
    have hadj : (cliqueMinusEdge n).Adj 1 i := (mem_neighborFinset _ _ _).1 hi
    have h := deleteEdges_adj.1 hadj
    have hine : i ≠ 1 := h.1.ne'
    have hine01 : s((1 : Fin (n + 2)), i) ≠ s(0, 1) := by
      simpa [Set.mem_singleton_iff] using h.2
    refine Finset.mem_erase.2 ⟨hine, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    intro h0; subst h0; exact hine01 (by rw [Sym2.eq_swap])
  · intro hi
    have hi1 : i ≠ 1 := (Finset.mem_erase.1 hi).1
    have hi0 : i ≠ 0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    apply (mem_neighborFinset _ _ _).2
    refine deleteEdges_adj.2 ⟨(top_adj 1 i).2 hi1.symm, ?_⟩
    simp only [Set.mem_singleton_iff]
    intro hEq
    rcases Sym2.eq_iff.mp hEq with ⟨h10, _⟩ | ⟨_, hi0'⟩
    · exact Fin.zero_ne_one h10.symm
    · exact hi0 hi0'

open Classical in
lemma degree_cliqueMinusEdge_one (n : ℕ) :
    (cliqueMinusEdge n).degree (1 : Fin (n + 2)) = n := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_cliqueMinusEdge_one,
    Finset.card_erase_of_mem (by simp [Fin.zero_ne_one.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

open Classical in
lemma degree_cliqueMinusEdge_of_ne_zero_one {n : ℕ} {i : Fin (n + 2)}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
    (cliqueMinusEdge n).degree i = n + 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (cliqueMinusEdge n).neighborFinset i = Finset.univ.erase i := by
    apply Finset.ext
    intro j
    constructor
    · intro hj
      exact Finset.mem_erase.2 ⟨((mem_neighborFinset _ _ _).1 hj).ne', Finset.mem_univ _⟩
    · intro hj
      have hji : j ≠ i := (Finset.mem_erase.1 hj).1
      apply (mem_neighborFinset _ _ _).2
      refine deleteEdges_adj.2 ⟨(top_adj i j).2 hji.symm, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hi0 rfl
      · exact hi1 rfl
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

open Classical in
lemma map_neighborFinset_cliqueMinusEdge_subset
    {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {n : ℕ}
    (φ : Copy (cliqueMinusEdge n) G) (a : Fin (n + 2)) :
    ((cliqueMinusEdge n).neighborFinset a).map φ.toEmbedding ⊆
      G.neighborFinset (φ a) ∩ (Set.range φ).toFinset := by
  intro x hx
  rcases Finset.mem_map.1 hx with ⟨i, hi, rfl⟩
  refine Finset.mem_inter.2 ⟨?_, ?_⟩
  · exact (mem_neighborFinset _ _ _).2 (φ.toHom.map_adj ((mem_neighborFinset _ _ _).1 hi))
  · exact Set.mem_toFinset.2 ⟨i, rfl⟩

open Classical in
lemma card_neighborFinset_sdiff_range_cliqueMinusEdge_le
    {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (hΔ : G.maxDegree ≤ n + 1) (φ : Copy (cliqueMinusEdge n) G)
    (a : Fin (n + 2)) (hdegH : (cliqueMinusEdge n).degree a = n) :
    (G.neighborFinset (φ a) \ (Set.range φ).toFinset).card ≤ 1 := by
  have hge : n ≤ (G.neighborFinset (φ a) ∩ (Set.range φ).toFinset).card := by
    have := Finset.card_le_card (map_neighborFinset_cliqueMinusEdge_subset φ a)
    rwa [Finset.card_map, card_neighborFinset_eq_degree, hdegH] at this
  have hsum :
      (G.neighborFinset (φ a) ∩ (Set.range φ).toFinset).card +
        (G.neighborFinset (φ a) \ (Set.range φ).toFinset).card =
        G.degree (φ a) := by
    rw [← card_neighborFinset_eq_degree, add_comm, Finset.card_sdiff_add_card_inter]
  have hdegG := (G.degree_le_maxDegree (φ a)).trans hΔ
  omega

open Classical in
lemma neighborFinset_subset_range_of_degree_cliqueMinusEdge
    {V : Type u} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (hΔ : G.maxDegree ≤ n + 1) (φ : Copy (cliqueMinusEdge n) G)
    {i : Fin (n + 2)} (hdegH : (cliqueMinusEdge n).degree i = n + 1) :
    G.neighborFinset (φ i) ⊆ (Set.range φ).toFinset := by
  intro w hw
  by_contra hwn
  have hge : n + 1 ≤ (G.neighborFinset (φ i) ∩ (Set.range φ).toFinset).card := by
    have := Finset.card_le_card (map_neighborFinset_cliqueMinusEdge_subset φ i)
    rwa [Finset.card_map, card_neighborFinset_eq_degree, hdegH] at this
  have hsum :
      (G.neighborFinset (φ i) ∩ (Set.range φ).toFinset).card +
        (G.neighborFinset (φ i) \ (Set.range φ).toFinset).card =
        G.degree (φ i) := by
    rw [← card_neighborFinset_eq_degree, add_comm, Finset.card_sdiff_add_card_inter]
  have hdegG := (G.degree_le_maxDegree (φ i)).trans hΔ
  have hpos : (G.neighborFinset (φ i) \ (Set.range φ).toFinset).card ≥ 1 :=
    Finset.one_le_card.2 ⟨w, Finset.mem_sdiff.2 ⟨hw, hwn⟩⟩
  omega

private lemma not_adj_ends_of_cliqueMinusEdge_copy
    {V : Type u} {G : SimpleGraph V} {n : ℕ} (hcf : G.CliqueFree (n + 1))
    (hn : 1 ≤ n) (φ : Copy (cliqueMinusEdge (n - 1)) G) :
    ¬ G.Adj (φ 0) (φ 1) := by
  intro hadj
  have hsz : n - 1 + 2 = n + 1 := by omega
  have htop : (⊤ : SimpleGraph (Fin (n - 1 + 2))) ⊑ G := by
    refine ⟨Hom.toCopy ⟨φ, fun {a b} hab => ?_⟩ φ.injective⟩
    by_cases hab01 : s(a, b) = s((0 : Fin (n - 1 + 2)), 1)
    · have hφ : s(φ a, φ b) = s(φ 0, φ 1) := by
        rcases Sym2.eq_iff.mp hab01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [ha, hb]
        · simp [ha, hb, Sym2.eq_swap]
      rcases Sym2.eq_iff.mp hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1 ▸ h2 ▸ hadj
      · exact h1 ▸ h2 ▸ hadj.symm
    · exact φ.toHom.map_adj <| by
        simp only [cliqueMinusEdge, deleteEdges_adj, top_adj, Set.mem_singleton_iff]
        exact ⟨hab.ne, hab01⟩
  exact (not_cliqueFree_iff_top_isContained (n + 1)).2 (by rwa [← hsz]) hcf

/-- If `G` contains a copy of `K⁻_{n+1}` and the complement of its image is `n`-colourable, then
`G` is `n`-colourable (Rabern STEP 2). -/
theorem Colorable.of_cliqueMinusEdge_copy {V : Type u} {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj]
    {n : ℕ} (hn : 3 ≤ n) (hΔ : G.maxDegree ≤ n) (hcf : G.CliqueFree (n + 1))
    (φ : Copy (cliqueMinusEdge (n - 1)) G)
    (hcol : (G.induce ((Set.range φ)ᶜ : Set V)).Colorable n) :
    G.Colorable n := by
  classical
  have : NeZero n := ⟨by lia⟩
  obtain ⟨C⟩ := hcol
  let S : Set V := Set.range φ
  let x : V := φ 0
  let y : V := φ 1
  have hnotAdj : ¬ G.Adj x y := not_adj_ends_of_cliqueMinusEdge_copy hcf (by lia) φ
  have hx_out : (G.neighborFinset x \ S.toFinset).card ≤ 1 := by
    simpa [x, S] using card_neighborFinset_sdiff_range_cliqueMinusEdge_le
      (n := n - 1) (by omega) φ 0 (degree_cliqueMinusEdge_zero _)
  have hy_out : (G.neighborFinset y \ S.toFinset).card ≤ 1 := by
    simpa [y, S] using card_neighborFinset_sdiff_range_cliqueMinusEdge_le
      (n := n - 1) (by omega) φ 1 (degree_cliqueMinusEdge_one _)
  let fOut : V → Fin n := fun v => if hv : v ∈ Sᶜ then C ⟨v, hv⟩ else 0
  let Nx : Finset V := G.neighborFinset x \ S.toFinset
  let Ny : Finset V := G.neighborFinset y \ S.toFinset
  have hNx : Nx.card ≤ 1 := hx_out
  have hNy : Ny.card ≤ 1 := hy_out
  obtain ⟨α, hα⟩ : ∃ α : Fin n, α ∉ (Nx ∪ Ny).image fOut := by
    have hcard : ((Nx ∪ Ny).image fOut).card ≤ 2 :=
      (Finset.card_image_le).trans ((Finset.card_union_le _ _).trans (by omega))
    obtain ⟨α, hα⟩ : (((Nx ∪ Ny).image fOut)ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      omega
    exact ⟨α, Finset.mem_compl.1 hα⟩
  have hαx : ∀ v ∈ Nx, fOut v ≠ α := fun v hv hEq =>
    hα (hEq ▸ Finset.mem_image_of_mem fOut (Finset.mem_union_left _ hv))
  have hαy : ∀ v ∈ Ny, fOut v ≠ α := fun v hv hEq =>
    hα (hEq ▸ Finset.mem_image_of_mem fOut (Finset.mem_union_right _ hv))
  let ψ : Fin (n - 1 + 2) ≃ ↥S := Equiv.ofInjective (↑φ) φ.injective
  let rest : Finset (Fin (n - 1 + 2)) := (Finset.univ.erase 0).erase 1
  have hrest_card : rest.card = n - 1 := by
    simp [rest, Finset.card_erase_of_mem, Finset.mem_univ, Fin.zero_ne_one.symm,
      Finset.card_univ, Fintype.card_fin]
  let colors : Finset (Fin n) := Finset.univ.erase α
  have hcolors_card : colors.card = n - 1 := by
    simp [colors, Finset.card_erase_of_mem, Finset.mem_univ, Fintype.card_fin]
  let e : ↥rest ≃ ↥colors := Finset.equivOfCardEq (hrest_card.trans hcolors_card.symm)
  let colorH : Fin (n - 1 + 2) → Fin n := fun i =>
    if h : i ∈ rest then (e ⟨i, h⟩).1 else α
  have colorH_end {i : Fin (n - 1 + 2)} (hi : i ∉ rest) : colorH i = α := by
    simp [colorH, hi]
  have colorH_rest {i : Fin (n - 1 + 2)} (hi : i ∈ rest) : colorH i = (e ⟨i, hi⟩).1 := by
    simp [colorH, hi]
  have mem_rest_iff {i : Fin (n - 1 + 2)} : i ∈ rest ↔ i ≠ 0 ∧ i ≠ 1 := by
    simp [rest, Finset.mem_erase, Finset.mem_univ, and_comm]
  have φ_symm (v : V) (hv : v ∈ S) : φ (ψ.symm ⟨v, hv⟩) = v :=
    congrArg Subtype.val (ψ.apply_symm_apply ⟨v, hv⟩)
  let color : V → Fin n := fun v =>
    if hv : v ∈ S then colorH (ψ.symm ⟨v, hv⟩) else C ⟨v, hv⟩
  refine ⟨Coloring.mk color ?_⟩
  intro u v huv
  dsimp [color]
  by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
  · -- both in the copy
    simp only [huS, hvS, ↓reduceDIte]
    set i := ψ.symm ⟨u, huS⟩
    set j := ψ.symm ⟨v, hvS⟩
    have hui : φ i = u := φ_symm u huS
    have hvj : φ j = v := φ_symm v hvS
    have hij : i ≠ j := fun hEq => huv.ne (by rw [← hui, ← hvj, hEq])
    by_cases hi : i ∈ rest <;> by_cases hj : j ∈ rest
    · rw [colorH_rest hi, colorH_rest hj]
      exact Subtype.coe_injective.ne (e.injective.ne (Subtype.ext_iff.not.mpr hij))
    · rw [colorH_rest hi, colorH_end hj]
      exact Finset.ne_of_mem_erase (e ⟨i, hi⟩).property
    · rw [colorH_end hi, colorH_rest hj]
      exact (Finset.ne_of_mem_erase (e ⟨j, hj⟩).property).symm
    · -- both ends: must be `{0,1}`, which are non-adjacent
      have hi01 : i = 0 ∨ i = 1 := by
        have := (mem_rest_iff (i := i)).not.1 hi
        push Not at this; tauto
      have hj01 : j = 0 ∨ j = 1 := by
        have := (mem_rest_iff (i := j)).not.1 hj
        push Not at this; tauto
      have : ¬ G.Adj (φ i) (φ j) := by
        rcases hi01 with hi0 | hi0 <;> rcases hj01 with hj0 | hj0
        · exact absurd (hi0.trans hj0.symm) hij
        · simpa [x, y, hui, hvj, hi0, hj0] using hnotAdj
        · simpa [x, y, hui, hvj, hi0, hj0, adj_comm] using hnotAdj
        · exact absurd (hi0.trans hj0.symm) hij
      exact absurd (by simpa [hui, hvj] using huv) this
  · -- `u` in copy, `v` outside
    simp only [huS, hvS, ↓reduceDIte]
    set i := ψ.symm ⟨u, huS⟩
    have hui : φ i = u := φ_symm u huS
    by_cases hi : i ∈ rest
    · -- rest vertices have no outside neighbours
      have hi01 : i ≠ 0 ∧ i ≠ 1 := (mem_rest_iff (i := i)).1 hi
      have hdeg : (cliqueMinusEdge (n - 1)).degree i = (n - 1) + 1 :=
        degree_cliqueMinusEdge_of_ne_zero_one (n := n - 1) hi01.1 hi01.2
      have hN : G.neighborFinset (φ i) ⊆ S.toFinset := by
        simpa [S] using neighborFinset_subset_range_of_degree_cliqueMinusEdge
          (n := n - 1) (by omega) φ hdeg
      exact absurd (Set.mem_toFinset.1 (hN (by simpa [hui] using (mem_neighborFinset _ _ _).2 huv)))
        (mt Set.mem_toFinset.2 (by simpa [Set.mem_toFinset] using hvS))
    · rw [colorH_end hi]
      have hi01 : i = 0 ∨ i = 1 := by
        have := (mem_rest_iff (i := i)).not.1 hi
        push Not at this; tauto
      have huxy : u = x ∨ u = y :=
        hi01.imp (fun h => hui.symm.trans (congrArg φ h)) (fun h => hui.symm.trans (congrArg φ h))
      have hfOut : fOut v = C ⟨v, hvS⟩ := dif_pos hvS
      rcases huxy with rfl | rfl
      · exact (hfOut ▸ hαx v (Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 huv,
          fun h => hvS (Set.mem_toFinset.1 h)⟩)).symm
      · exact (hfOut ▸ hαy v (Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 huv,
          fun h => hvS (Set.mem_toFinset.1 h)⟩)).symm
  · -- `u` outside, `v` in copy (symmetric)
    simp only [huS, hvS, ↓reduceDIte]
    set j := ψ.symm ⟨v, hvS⟩
    have hvj : φ j = v := φ_symm v hvS
    by_cases hj : j ∈ rest
    · have hj01 : j ≠ 0 ∧ j ≠ 1 := (mem_rest_iff (i := j)).1 hj
      have hdeg : (cliqueMinusEdge (n - 1)).degree j = (n - 1) + 1 :=
        degree_cliqueMinusEdge_of_ne_zero_one (n := n - 1) hj01.1 hj01.2
      have hN : G.neighborFinset (φ j) ⊆ S.toFinset := by
        simpa [S] using neighborFinset_subset_range_of_degree_cliqueMinusEdge
          (n := n - 1) (by omega) φ hdeg
      exact absurd (Set.mem_toFinset.1
        (hN (by simpa [hvj] using (mem_neighborFinset _ _ _).2 huv.symm)))
        (mt Set.mem_toFinset.2 (by simpa [Set.mem_toFinset] using huS))
    · rw [colorH_end hj]
      have hj01 : j = 0 ∨ j = 1 := by
        have := (mem_rest_iff (i := j)).not.1 hj
        push Not at this; tauto
      have hvxy : v = x ∨ v = y :=
        hj01.imp (fun h => hvj.symm.trans (congrArg φ h)) (fun h => hvj.symm.trans (congrArg φ h))
      have hfOut : fOut u = C ⟨u, huS⟩ := dif_pos huS
      rcases hvxy with rfl | rfl
      · exact hfOut ▸ hαx u (Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 huv.symm,
          fun h => huS (Set.mem_toFinset.1 h)⟩)
      · exact hfOut ▸ hαy u (Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 huv.symm,
          fun h => huS (Set.mem_toFinset.1 h)⟩)
  · -- both outside
    simp only [huS, hvS, ↓reduceDIte]
    exact C.valid huv

end CliqueMinusEdgeColorable

/-! ### The induction -/

/-! ### Surgery helpers -/

/-- Image of a `K_Δ` copy in `G.induce Iᶜ`. -/
theorem exists_clique_set_of_copy {Δ : ℕ} {I : Set V}
    (ψ : Copy (⊤ : SimpleGraph (Fin Δ)) (G.induce (Iᶜ : Set V))) :
    ∃ Q : Set V, Q ⊆ (Iᶜ : Set V) ∧ Q.ncard = Δ ∧ G.IsClique Q := by
  let ι : Fin Δ → V := fun i => (ψ i : V)
  have hinj : Function.Injective ι := fun _ _ h => ψ.injective (Subtype.ext h)
  refine ⟨Set.range ι, fun _ ⟨i, hi⟩ => hi ▸ (ψ i).property, ?_, ?_⟩
  · rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]
  · intro a ha b hb hne
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact ψ.toHom.map_adj ((top_adj i j).2 fun h => hne (congrArg ι h))

/-- If a `Δ`-set `Q` is a clique of neighbours of `w`, then `Q ∪ {w}` is a `(Δ+1)`-clique. -/
theorem isNClique_union_singleton_of_neighbors [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Δ : ℕ} {Q : Finset V} {w : V}
    (hQcard : Q.card = Δ)
    (hQclique : G.IsClique (Q : Set V))
    (hwQ : w ∉ Q)
    (hN : G.neighborFinset w = Q) :
    G.IsNClique (Δ + 1) (Q ∪ {w}) := by
  refine ⟨?clique, ?card⟩
  case card =>
    rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 hwQ),
      Finset.card_singleton, hQcard]
  case clique =>
    intro a ha b hb hne
    have ha' : a ∈ Q ∨ a = w := by
      have := Finset.mem_union.1 (show a ∈ Q ∪ {w} from ha)
      exact this.imp_right Finset.mem_singleton.1
    have hb' : b ∈ Q ∨ b = w := by
      have := Finset.mem_union.1 (show b ∈ Q ∪ {w} from hb)
      exact this.imp_right Finset.mem_singleton.1
    match ha', hb' with
    | Or.inl haQ, Or.inl hbQ =>
      exact hQclique (show a ∈ (Q : Set V) from haQ) (show b ∈ (Q : Set V) from hbQ) hne
    | Or.inl haQ, Or.inr hbw =>
      have : a ∈ G.neighborFinset w := by rw [hN]; exact haQ
      exact hbw ▸ ((mem_neighborFinset _ _ _).1 this).symm
    | Or.inr haw, Or.inl hbQ =>
      have : b ∈ G.neighborFinset w := by rw [hN]; exact hbQ
      exact haw ▸ (mem_neighborFinset _ _ _).1 this
    | Or.inr haw, Or.inr hbw =>
      exact (hne (haw.trans hbw.symm)).elim

/-- Neighbour set of `w` equals `Q` when `Q ⊆ N(w)` and both have cardinality `Δ`. -/
theorem neighborFinset_eq_of_subset_of_card [Fintype V] [DecidableRel G.Adj]
    {Q : Finset V} {w : V} {Δ : ℕ}
    (hsub : Q ⊆ G.neighborFinset w)
    (hQcard : Q.card = Δ)
    (hdeg : G.degree w = Δ) :
    G.neighborFinset w = Q :=
  (Finset.eq_of_subset_of_card_le hsub
    (by rw [card_neighborFinset_eq_degree, hdeg, hQcard])).symm

/-- From the inductive hypothesis on graphs of size `≤ k`, every such graph is `n`-colorable
when `3 ≤ n`, `Δ ≤ n`, and there is no `K_{n+1}`. -/
private theorem colorable_of_card_le_of_maxDegree_le
    {k n : ℕ}
    (ih : ∀ {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ k → G.CliqueFree (G.maxDegree + 1) →
        (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree)
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ k) (hn : 3 ≤ n) (hΔ : G.maxDegree ≤ n)
    (hcf : G.CliqueFree (n + 1)) : G.Colorable n := by
  by_cases hc : G.Colorable G.maxDegree
  · exact Colorable.mono hΔ hc
  · by_cases hcf' : G.CliqueFree (G.maxDegree + 1)
    · by_cases hodd : G.maxDegree = 2 → ¬G.HasOddCycle
      · exact absurd (ih G hcard hcf' hodd) hc
      · -- `Δ = 2` and an odd cycle: greedy gives a 3-colouring.
        exact Colorable.mono (by lia) G.colorable_maxDegree_succ
    · -- Has a `K_{Δ+1}`. If `Δ = n` this contradicts `hcf`; otherwise greedy
      -- gives a `(Δ+1)`-colouring with `Δ+1 ≤ n`.
      by_cases hEq : G.maxDegree = n
      · rw [hEq] at hcf'
        exact absurd hcf hcf'
      · exact Colorable.mono (by lia) G.colorable_maxDegree_succ

/-- A complete graph on `n` vertices admits an `n`-colouring avoiding one forbidden colour
per vertex, provided the forbidden colours are not all equal. -/
theorem exists_coloring_avoiding_of_isClique [Finite V]
    {n : ℕ} {s : Finset V} (_hs : G.IsClique (s : Set V)) (hcard : s.card = n)
    (f : V → Fin n) (hne : ∃ a ∈ s, ∃ b ∈ s, f a ≠ f b) :
    ∃ c : V → Fin n, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a ≠ c b) ∧ ∀ a ∈ s, c a ≠ f a := by
  classical
  have hnpos : 0 < n := by
    obtain ⟨a, ha, b, hb, hab⟩ := hne
    have hab_ne : a ≠ b := fun h => hab (h ▸ rfl)
    have hle : ({a, b} : Finset V).card ≤ n := by
      rw [← hcard]
      exact Finset.card_le_card (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
    have h2 : ({a, b} : Finset V).card = 2 := by simp [Finset.card_insert_of_notMem, hab_ne]
    omega
  let ι := ↥s
  have hιcard : Fintype.card ι = n := by simp [ι, ← hcard]
  let t : ι → Finset (Fin n) := fun x => Finset.univ.erase (f x.1)
  have hcompl_mem (u : Finset ι) (c : Fin n) :
      c ∈ (u.biUnion t)ᶜ ↔ ∀ x ∈ u, f x.1 = c := by
    constructor
    · intro hc x hx
      have : c ∉ t x := fun htx =>
        (Finset.mem_compl.1 hc) (Finset.mem_biUnion.2 ⟨x, hx, htx⟩)
      exact (by simpa [t, Finset.mem_erase] using this : c = f x.1).symm
    · intro hc
      refine Finset.mem_compl.2 ?_
      intro hbi
      rcases Finset.mem_biUnion.1 hbi with ⟨x, hx, htx⟩
      have : c ≠ f x.1 := by simpa [t, Finset.mem_erase] using htx
      exact this (hc x hx).symm
  have hhall : ∀ (u : Finset ι), u.card ≤ (u.biUnion t).card := by
    intro u
    have hcard_b : (u.biUnion t).card = n - (u.biUnion t)ᶜ.card := by
      have := Finset.card_add_card_compl (u.biUnion t)
      simp only [Fintype.card_fin] at this
      omega
    by_cases he : u = ∅
    · subst he; simp
    · by_cases hcst : ∃ c : Fin n, ∀ x ∈ u, f x.1 = c
      · obtain ⟨c, hc⟩ := hcst
        have hcompl_eq : (u.biUnion t)ᶜ = {c} := by
          ext d
          rw [hcompl_mem, Finset.mem_singleton]
          constructor
          · intro hd
            obtain ⟨x, hx⟩ := Finset.nonempty_of_ne_empty he
            exact (hd x hx).symm.trans (hc x hx)
          · intro hd x hx; exact hd ▸ hc x hx
        have hu_le : u.card ≤ n - 1 := by
          have hle_univ : u.card ≤ n := by simpa [hιcard] using Finset.card_le_univ u
          by_contra hgt
          have hu_eq : u.card = n := by omega
          have hu_univ : u = Finset.univ :=
            Finset.eq_univ_of_card u (by simp [hu_eq, hιcard])
          obtain ⟨a, ha, b, hb, hab⟩ := hne
          have : f a = f b := by
            have ha' : (⟨a, ha⟩ : ι) ∈ u := by simp [hu_univ]
            have hb' : (⟨b, hb⟩ : ι) ∈ u := by simp [hu_univ]
            exact (hc _ ha').trans (hc _ hb').symm
          exact hab this
        rw [hcard_b, hcompl_eq, Finset.card_singleton]
        omega
      · push Not at hcst
        have hcompl_empty : (u.biUnion t)ᶜ = ∅ := by
          ext c
          simp only [Finset.notMem_empty, hcompl_mem, iff_false]
          intro hc
          obtain ⟨x, hx, hne⟩ := hcst c
          exact hne (hc x hx)
        rw [hcard_b, hcompl_empty, Finset.card_empty, tsub_zero]
        simpa [hιcard] using Finset.card_le_univ u
  obtain ⟨g, hg_inj, hg_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' t).1 hhall
  refine ⟨fun v => if hv : v ∈ s then g ⟨v, hv⟩ else ⟨0, hnpos⟩, ?_, ?_⟩
  · intro a ha b hb hne'
    simp only [ha, hb, ↓reduceDIte]
    exact fun h => hne' (Subtype.ext_iff.1 (hg_inj h))
  · intro a ha
    simp only [ha, ↓reduceDIte]
    have := hg_mem ⟨a, ha⟩
    simpa [t, Finset.mem_erase] using this

/-- The unique neighbour of `v ∈ Q` outside `Q` is its star in `I`. -/
theorem eq_star_of_adj_mem_compl [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} {I Q : Set V} [DecidablePred (· ∈ Q)]
    (hreg : G.IsRegularOfDegree Δ) (hk : 1 ≤ Δ)
    (hQI : Q ⊆ Iᶜ)
    (hQreg : (G.induce Q).IsRegularOfDegree (Δ - 1))
    {v : V} (hv : v ∈ Q) {w : V} (hw : w ∈ (Qᶜ : Set V)) (hadj : G.Adj v w)
    {ystar : V} (hystar : ystar ∈ I ∧ G.Adj v ystar) :
    w = ystar := by
  classical
  have hinter : (G.neighborFinset v ∩ Q.toFinset).card = Δ - 1 := by
    have hdegQ : (G.induce Q).degree ⟨v, hv⟩ = Δ - 1 := hQreg _
    have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := Q) ⟨v, hv⟩)
    simpa [card_neighborFinset_eq_degree, hdegQ] using hmap.symm
  have hsum :
      (G.neighborFinset v ∩ Q.toFinset).card + (G.neighborFinset v \ Q.toFinset).card =
        G.degree v := by
    rw [← card_neighborFinset_eq_degree, add_comm, Finset.card_sdiff_add_card_inter]
  have hout : (G.neighborFinset v \ Q.toFinset).card = 1 := by
    have hdeg := hreg v
    have h : (Δ - 1) + (G.neighborFinset v \ Q.toFinset).card = Δ := by
      rw [← hinter, ← hdeg]; exact hsum
    omega
  obtain ⟨w0, hw0⟩ := Finset.card_eq_one.1 hout
  have hwout : w ∈ G.neighborFinset v \ Q.toFinset :=
    Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hadj, by
      simp only [Set.mem_toFinset]; exact hw⟩
  have hstar_out : ystar ∈ G.neighborFinset v \ Q.toFinset := by
    refine Finset.mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 hystar.2, ?_⟩
    simp only [Set.mem_toFinset]
    exact fun hQ => absurd hystar.1 (Set.notMem_of_mem_compl (hQI hQ))
  have hw_eq : w = w0 := by rw [hw0] at hwout; simpa using hwout
  have hs_eq : ystar = w0 := by rw [hw0] at hstar_out; simpa using hstar_out
  exact hw_eq.trans hs_eq.symm

/-- If every vertex of a `Δ`-clique `Q ⊆ Iᶜ` stars at the same `w ∈ I`, we get a `K_{Δ+1}`. -/
theorem isNClique_of_const_star [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Δ : ℕ} {I : Set V} {Q : Finset V} {w : V}
    (hQcard : Q.card = Δ) (hQclique : G.IsClique (Q : Set V))
    (hQI : ↑Q ⊆ (Iᶜ : Set V)) (hwI : w ∈ I)
    (hadj : ∀ v ∈ Q, G.Adj v w) (hreg : G.degree w = Δ) :
    G.IsNClique (Δ + 1) (Q ∪ {w}) := by
  have hwQ : w ∉ Q := fun h => absurd hwI (Set.notMem_of_mem_compl (hQI h))
  have hsub : Q ⊆ G.neighborFinset w := fun v hv =>
    (mem_neighborFinset _ _ _).2 (hadj v hv).symm
  exact isNClique_union_singleton_of_neighbors hQcard hQclique hwQ
    (neighborFinset_eq_of_subset_of_card hsub hQcard hreg)

/-- Combine a colouring of `Qᶜ` with a Hall colouring of the clique `Q` that avoids star colours. -/
theorem Colorable.of_clique_block_with_stars [Finite V]
    {n : ℕ} {Q : Set V} {I : Set V}
    (hQclique : G.IsClique Q) (hQcard : Q.ncard = n)
    (hQI : Q ⊆ (Iᶜ : Set V))
    (C : (G.induce (Qᶜ : Set V)).Coloring (Fin n))
    (star : V → V)
    (hstar : ∀ v ∈ Q, star v ∈ I ∧ G.Adj v (star v))
    (honly : ∀ v ∈ Q, ∀ w, w ∈ (Qᶜ : Set V) → G.Adj v w → w = star v)
    {a b : V} (ha : a ∈ Q) (hb : b ∈ Q)
    (hneC : C ⟨star a, fun h => absurd (hstar a ha).1 (Set.notMem_of_mem_compl (hQI h))⟩ ≠
            C ⟨star b, fun h => absurd (hstar b hb).1 (Set.notMem_of_mem_compl (hQI h))⟩) :
    G.Colorable n := by
  classical
  let := Fintype.ofFinite V
  let Qf : Finset V := Q.toFinset
  have hQf_coe : (Qf : Set V) = Q := Set.coe_toFinset _
  have hQf_card : Qf.card = n := by rw [← Set.ncard_eq_toFinset_card' Q, hQcard]
  have hstar_Qc (v : V) (hv : v ∈ Q) : star v ∈ (Qᶜ : Set V) := fun h =>
    absurd (hstar v hv).1 (Set.notMem_of_mem_compl (hQI h))
  have hnpos : 0 < n := by
    have hab_ne : a ≠ b := fun heq => by
      subst heq
      exact hneC rfl
    have h2 : ({a, b} : Finset V).card = 2 := by
      simp [Finset.card_insert_of_notMem, hab_ne]
    have hle : ({a, b} : Finset V).card ≤ n := by
      rw [← hQf_card]
      exact Finset.card_le_card
        (Finset.insert_subset (by simpa [← Set.mem_toFinset] using ha)
          (Finset.singleton_subset_iff.2 (by simpa [← Set.mem_toFinset] using hb)))
    omega
  let f : V → Fin n := fun v =>
    if hv : v ∈ Q then C ⟨star v, hstar_Qc v hv⟩ else ⟨0, hnpos⟩
  have hne_f : ∃ x ∈ Qf, ∃ y ∈ Qf, f x ≠ f y :=
    ⟨a, by simpa [← Set.mem_toFinset] using ha, b, by simpa [← Set.mem_toFinset] using hb,
      by simpa [f, ha, hb] using hneC⟩
  obtain ⟨cQ, hcQ_proper, hcQ_avoid⟩ :=
    exists_coloring_avoiding_of_isClique (by simpa [hQf_coe] using hQclique) hQf_card f hne_f
  let color : V → Fin n := fun v => if hv : v ∈ Q then cQ v else C ⟨v, Set.mem_compl hv⟩
  refine ⟨Coloring.mk color fun {x y} hxy => ?_⟩
  dsimp [color]
  by_cases hxQ : x ∈ Q <;> by_cases hyQ : y ∈ Q
  · have hxQf : x ∈ Qf := by simpa [← Set.mem_toFinset] using hxQ
    have hyQf : y ∈ Qf := by simpa [← Set.mem_toFinset] using hyQ
    simpa [hxQ, hyQ] using hcQ_proper x hxQf y hyQf hxy.ne
  · have hyQc : y ∈ (Qᶜ : Set V) := Set.mem_compl hyQ
    have hy_eq : y = star x := honly x hxQ y hyQc hxy
    have hxQf : x ∈ Qf := by simpa [← Set.mem_toFinset] using hxQ
    have havoid := hcQ_avoid x hxQf
    simp only [f, hxQ, ↓reduceDIte] at havoid
    rw [hy_eq]
    simp only [hxQ, show star x ∉ Q from hy_eq ▸ hyQ, ↓reduceDIte]
    exact havoid
  · have hxQc : x ∈ (Qᶜ : Set V) := Set.mem_compl hxQ
    have hx_eq : x = star y := honly y hyQ x hxQc hxy.symm
    have hyQf : y ∈ Qf := by simpa [← Set.mem_toFinset] using hyQ
    have havoid := hcQ_avoid y hyQf
    simp only [f, hyQ, ↓reduceDIte] at havoid
    rw [hx_eq]
    simp only [hyQ, show star y ∉ Q from hx_eq ▸ hxQ, ↓reduceDIte]
    exact havoid.symm
  · have hxQc : x ∈ (Qᶜ : Set V) := Set.mem_compl hxQ
    have hyQc : y ∈ (Qᶜ : Set V) := Set.mem_compl hyQ
    have hxy' : (G.induce (Qᶜ : Set V)).Adj ⟨x, hxQc⟩ ⟨y, hyQc⟩ := hxy
    simp only [hxQ, hyQ, ↓reduceDIte]
    exact C.valid hxy'

/-- `G* = (G.induce Qᶜ) ⊔ edge ystar zstar` is `Δ`-colourable by the inductive hypothesis. -/
private theorem colorable_surgery_graph
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hH : ¬ cliqueMinusEdge (Δ - 1) ⊑ G)
    (hreg' : G.IsRegularOfDegree Δ)
    {Q : Set V} [DecidablePred (· ∈ Q)]
    {k : ℕ} (hcardQc : Fintype.card ↥(Qᶜ : Set V) ≤ k)
    (ih : ∀ {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ k → G.CliqueFree (G.maxDegree + 1) →
        (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree)
    {ystar zstar : V}
    (hystar_Qc : ystar ∈ (Qᶜ : Set V)) (hzstar_Qc : zstar ∈ (Qᶜ : Set V))
    (_hne : ystar ≠ zstar)
    {y z : V} (hyQ : y ∈ Q) (hzQ : z ∈ Q)
    (hyAdj : G.Adj y ystar) (hzAdj : G.Adj z zstar) :
    (G.induce (Qᶜ : Set V) ⊔
      edge (⟨ystar, hystar_Qc⟩ : ↥(Qᶜ : Set V)) ⟨zstar, hzstar_Qc⟩).Colorable Δ := by
  classical
  set yS : ↥(Qᶜ : Set V) := ⟨ystar, hystar_Qc⟩
  set zS : ↥(Qᶜ : Set V) := ⟨zstar, hzstar_Qc⟩
  set Gstar := G.induce (Qᶜ : Set V) ⊔ edge yS zS
  have hΔstar : Gstar.maxDegree ≤ Δ := by
    refine maxDegree_le_of_forall_degree_le _ _ fun v => ?_
    have hdeg_le : (G.induce (Qᶜ : Set V)).degree v ≤ Δ := by
      have hsub :
          ((G.induce (Qᶜ : Set V)).neighborFinset v).map
            (Function.Embedding.subtype (· ∈ (Qᶜ : Set V))) ⊆ G.neighborFinset ↑v := by
        intro x hx
        rcases Finset.mem_map.1 hx with ⟨a, ha, rfl⟩
        exact (mem_neighborFinset _ _ _).2 ((mem_neighborFinset (G.induce (Qᶜ : Set V)) _ _).1 ha)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
      exact hle.trans_eq (hreg' _)
    by_cases hv : (v : V) = ystar ∨ (v : V) = zstar
    · have hdrop : (G.induce (Qᶜ : Set V)).degree v ≤ Δ - 1 := by
        have hmem : ∃ x ∈ Q, G.Adj ↑v x := by
          rcases hv with h | h
          · exact ⟨y, hyQ, by simpa [h] using hyAdj.symm⟩
          · exact ⟨z, hzQ, by simpa [h] using hzAdj.symm⟩
        obtain ⟨x, hxQ, hxAdj⟩ := hmem
        have hxN : x ∈ G.neighborFinset ↑v := (mem_neighborFinset _ _ _).2 hxAdj
        have hsub :
            ((G.induce (Qᶜ : Set V)).neighborFinset v).map
              (Function.Embedding.subtype (· ∈ (Qᶜ : Set V))) ⊆
                (G.neighborFinset ↑v).erase x := by
          intro a ha
          rcases Finset.mem_map.1 ha with ⟨b, hb, rfl⟩
          have hb' : G.Adj ↑v ↑b := (mem_neighborFinset (G.induce (Qᶜ : Set V)) _ _).1 hb
          have hne_xb : (b : V) ≠ x := fun heq =>
            (Set.notMem_compl_iff.mpr hxQ) (heq ▸ b.property)
          exact Finset.mem_erase.2 ⟨hne_xb, (mem_neighborFinset _ _ _).2 hb'⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_map, card_neighborFinset_eq_degree,
          Finset.card_erase_of_mem hxN, card_neighborFinset_eq_degree, hreg'] at hle
        exact hle
      exact (degree_sup_edge_le (G := G.induce (Qᶜ : Set V)) yS zS v).trans (by omega)
    · have hEq : Gstar.degree v = (G.induce (Qᶜ : Set V)).degree v := by
        rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp only [mem_neighborFinset, Gstar, sup_adj, edge_adj]
        constructor
        · intro h
          exact h.resolve_right (by
            intro hpair
            rcases hpair.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hv (Or.inl (Subtype.ext_iff.mp h1))
            · exact hv (Or.inr (Subtype.ext_iff.mp h1)))
        · exact Or.inl
      exact hEq ▸ hdeg_le
  have hcfstar : Gstar.CliqueFree (Δ + 1) := by
    have hH' : ¬ cliqueMinusEdge (Δ - 1) ⊑ G.induce (Qᶜ : Set V) := fun h =>
      hH (h.trans (Copy.induce G (Qᶜ : Set V)).isContained)
    have := cliqueFree_sup_edge_of_cliqueMinusEdge_free (G := G.induce (Qᶜ : Set V))
      (k := Δ - 1) yS zS hH'
    convert this using 1; omega
  exact colorable_of_card_le_of_maxDegree_le (fun G => ih G) Gstar hcardQc hΔ3 hΔstar hcfstar

/-- An induced clique of size `n` is `(n-1)`-regular. -/
theorem isRegularOfDegree_induce_of_isClique [Fintype V] [DecidableRel G.Adj]
    {Q : Set V} [DecidablePred (· ∈ Q)] {n : ℕ}
    (hQclique : G.IsClique Q) (hQcard : Fintype.card ↥Q = n) :
    (G.induce Q).IsRegularOfDegree (n - 1) := by
  classical
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hset : (G.induce Q).neighborFinset v = Finset.univ.erase v := by
    ext x
    constructor
    · intro hx
      exact Finset.mem_erase.2 ⟨((mem_neighborFinset _ _ _).1 hx).ne', Finset.mem_univ _⟩
    · intro hx
      have hne : (x : V) ≠ (v : V) :=
        Subtype.coe_injective.ne (Finset.mem_erase.1 hx).1
      exact (mem_neighborFinset _ _ _).2 (hQclique v.property x.property hne.symm)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hQcard]

/-- An induced clique on a nonempty set is connected. -/
theorem connected_induce_of_isClique
    {Q : Set V} [Nonempty ↥Q] (hQclique : G.IsClique Q) :
    (G.induce Q).Connected := by
  classical
  refine (connected_iff _).2 ⟨fun a b => ?_, ‹Nonempty ↥Q›⟩
  by_cases h : a = b
  · subst h; exact ⟨Walk.nil⟩
  · exact ⟨Walk.cons (hQclique a.property b.property (Subtype.coe_injective.ne h)) Walk.nil⟩

/-- The vertex set of a cycle has cardinality equal to its length. -/
theorem Walk.IsCycle.support_toFinset_card [DecidableEq V] {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : c.support.toFinset.card = c.length := by
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hne : c.support ≠ [] := c.support_ne_nil
  have hlen : c.support.tail.length = c.length := by
    have hsup := Walk.length_support c
    match hlist : c.support with
    | [] => exact (hne hlist).elim
    | _ :: t =>
      simp only [hlist, List.tail_cons, List.length_cons] at hsup ⊢
      omega
  have heq : c.support.toFinset = c.support.tail.toFinset := by
    ext x
    simp only [List.mem_toFinset]
    constructor
    · intro hx
      have hx' : x = c.support.head hne ∨ x ∈ c.support.tail :=
        List.mem_cons.1 ((List.cons_head_tail hne).symm ▸ hx)
      rcases hx' with rfl | hx'
      · -- `head = start = end ∈ tail`
        have hhead : c.support.head hne = v := by
          match c with
          | .nil => simp
          | .cons _ _ => simp [Walk.support_cons]
        rw [hhead]
        exact c.end_mem_tail_support hc.not_nil
      · exact hx'
    · exact List.mem_of_mem_tail
  rw [heq, List.toFinset_card_of_nodup hnodup, hlen]

/-- Combine a colouring of `Qᶜ` with a path-extension across a spanning `y,z`-path in `Q`,
following Rabern: colour `y` with the colour of `z*`, then greedily along the path
(internal vertices have an uncoloured neighbour; `z` sees `y` and `z*` the same colour). -/
theorem Colorable.of_rabern_path_extension [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] {Q : Finset V} {y z : V}
    (p : G.Walk y z) (hp : p.IsPath)
    (hspan : p.support.toFinset = Q)
    (C : (G.induce ((↑Q : Set V)ᶜ)).Coloring (Fin n))
    (star : V → V)
    (hstarQc : ∀ v ∈ Q, star v ∈ ((↑Q : Set V)ᶜ))
    (hstarAdj : ∀ v ∈ Q, G.Adj v (star v))
    (honly : ∀ v ∈ Q, ∀ w ∈ ((↑Q : Set V)ᶜ), G.Adj v w → w = star v)
    (hyzAdj : G.Adj y z)
    (hne : C ⟨star y, by
        have : y ∈ Q := by rw [← hspan]; exact List.mem_toFinset.2 p.start_mem_support
        exact hstarQc y this⟩ ≠
      C ⟨star z, by
        have : z ∈ Q := by rw [← hspan]; exact List.mem_toFinset.2 p.end_mem_support
        exact hstarQc z this⟩)
    (hdeg : ∀ v ∈ Q, (G.neighborFinset v).card ≤ n) :
    G.Colorable n := by
  classical
  have hyQ : y ∈ Q := by rw [← hspan]; exact List.mem_toFinset.2 p.start_mem_support
  have hzQ : z ∈ Q := by rw [← hspan]; exact List.mem_toFinset.2 p.end_mem_support
  set a : Fin n := C ⟨star z, hstarQc z hzQ⟩
  have hy_not : y ∉ (Qᶜ : Finset V) := Finset.notMem_compl.2 hyQ
  -- Build the colouring of `insert y Qᶜ` directly from `C`.
  set sY : Finset V := insert y (Qᶜ : Finset V)
  let colorY : ↥(↑sY : Set V) → Fin n := fun u =>
    if h : u.1 = y then a
    else C ⟨u.1, by
      have hu : u.1 ∈ sY := u.property
      have hu' : u.1 ∈ (Qᶜ : Finset V) := (Finset.mem_insert.1 hu).resolve_left h
      simpa using hu'⟩
  have hCy_valid : ∀ {x y' : ↥(↑sY : Set V)},
      (G.induce (↑sY : Set V)).Adj x y' → colorY x ≠ colorY y' := by
    intro x y' hxy
    have hadj : G.Adj x.1 y'.1 := hxy
    dsimp [colorY]
    by_cases hx : x.1 = y <;> by_cases hy' : y'.1 = y
    · exact absurd (hx.trans hy'.symm) hadj.ne
    · simp only [hx, hy', ↓reduceDIte]
      have hyQc : y'.1 ∈ ((↑Q : Set V)ᶜ) := by
        have : y'.1 ∈ (Qᶜ : Finset V) :=
          (Finset.mem_insert.1 y'.property).resolve_left hy'
        simpa using this
      have : y'.1 = star y := honly y hyQ y'.1 hyQc (hx ▸ hadj)
      simpa [this, a] using Ne.symm hne
    · simp only [hx, hy', ↓reduceDIte]
      have hxQc : x.1 ∈ ((↑Q : Set V)ᶜ) := by
        have : x.1 ∈ (Qᶜ : Finset V) :=
          (Finset.mem_insert.1 x.property).resolve_left hx
        simpa using this
      have : x.1 = star y := honly y hyQ x.1 hxQc (hy' ▸ hadj.symm)
      simpa [this, a] using hne
    · simp only [hx, hy', ↓reduceDIte]
      exact C.valid hadj
  let Cy : (G.induce (↑sY : Set V)).Coloring (Fin n) :=
    Coloring.mk colorY hCy_valid
  have hCy_y : Cy ⟨y, by simp [sY]⟩ = a := by
    change colorY _ = a; simp [colorY]
  have hzstar_Qc : star z ∈ (Qᶜ : Finset V) := by simpa using hstarQc z hzQ
  have hzstar_mem : star z ∈ sY := by simp [sY, hzstar_Qc]
  have hCy_zstar : Cy ⟨star z, hzstar_mem⟩ = a := by
    change colorY _ = a
    have hne_zy : (star z : V) ≠ y := fun h => hy_not (h ▸ hzstar_Qc)
    simp [colorY, hne_zy]
    rfl
  -- Length induction keeps the path endpoint `z` fixed (Walk induction would generalize it).
  -- Here `q` is the *uncoloured* suffix of the spanning path: colour its vertices in order,
  -- using a free colour at internal vertices and the `y`/`star z` collision at `z`.
  have along :
      ∀ (k : ℕ) {u : V} (q : G.Walk u z), q.length = k → q.IsPath →
        ∀ (s : Finset V) (Cs : (G.induce (↑s : Set V)).Coloring (Fin n))
          (hyS : y ∈ s) (hzS : star z ∈ s),
          Cs ⟨y, hyS⟩ = a → Cs ⟨star z, hzS⟩ = a →
          (∀ x ∈ q.support, x ∈ Q) →
          (∀ x ∈ q.support, x ∉ s) →
          (G.induce (↑(s ∪ q.support.toFinset) : Set V)).Colorable n := by
    intro k
    induction k with
    | zero =>
      intro u q hk hq s Cs hyS hzS hyC hzC hQin hfresh
      have hnil : q.Nil := Walk.length_eq_zero_iff.1 hk
      have huz : u = z := hnil.eq
      have hu_not : u ∉ s := hfresh u (by
        rw [(Walk.nil_iff_support_eq (p := q)).1 hnil]; simp)
      let f : V → Fin n := fun t => if ht : t ∈ s then Cs ⟨t, ht⟩ else 0
      have himg : ((G.neighborFinset u ∩ s).image f).card < n := by
        have hyN : y ∈ G.neighborFinset u ∩ s :=
          Finset.mem_inter.2 ⟨(mem_neighborFinset _ _ _).2 (huz ▸ hyzAdj.symm), hyS⟩
        have hsN : star z ∈ G.neighborFinset u ∩ s :=
          Finset.mem_inter.2 ⟨(mem_neighborFinset _ _ _).2
            (huz ▸ hstarAdj z hzQ), hzS⟩
        have hyne : y ≠ star z := fun h =>
          (Set.notMem_of_mem_compl (hstarQc z hzQ)) (h ▸ hyQ)
        have hfy : f y = a := by simp [f, hyS, hyC]
        have hfs : f (star z) = a := by simp [f, hzS, hzC]
        have hcoll : f y = f (star z) := hfy.trans hfs.symm
        by_cases hlt : (G.neighborFinset u ∩ s).card < n
        · exact Finset.card_image_le.trans_lt hlt
        · have hcardNs : (G.neighborFinset u ∩ s).card = n := by
            have : (G.neighborFinset u ∩ s).card ≤ n :=
              (Finset.card_le_card Finset.inter_subset_left).trans
                (huz ▸ hdeg z hzQ)
            omega
          have hnotInj : ¬ Set.InjOn f ↑(G.neighborFinset u ∩ s) := fun hInj =>
            hyne (hInj hyN hsN hcoll)
          refine Nat.lt_of_le_of_ne
            (Finset.card_image_le.trans (le_of_eq hcardNs)) fun heq => hnotInj ?_
          exact Finset.card_image_iff.1 (heq.trans hcardNs.symm)
      have hcolz := Colorable.of_induce_insert_image (C := Cs) (v := u)
        (by simpa [f] using himg)
      have hsets : s ∪ q.support.toFinset = insert u s := by
        rw [(Walk.nil_iff_support_eq (p := q)).1 hnil]
        change s ∪ {u} = insert u s
        rw [Finset.union_comm, ← Finset.insert_eq]
      exact hsets ▸ hcolz
    | succ k ih =>
      intro u q hk hq s Cs hyS hzS hyC hzC hQin hfresh
      have hnnil : ¬ q.Nil := by
        rw [Walk.not_nil_iff_lt_length]; omega
      obtain ⟨v, hadj, q', rfl⟩ := Walk.not_nil_iff.1 hnnil
      have hq' : q'.IsPath := ((Walk.cons_isPath_iff hadj q').1 hq).1
      have hu_not_q' : u ∉ q'.support := ((Walk.cons_isPath_iff hadj q').1 hq).2
      have huQ : u ∈ Q := hQin u (by simp [Walk.support_cons])
      have hu_not : u ∉ s := hfresh u (by simp [Walk.support_cons])
      have hlen' : q'.length = k := by simp [Walk.length_cons] at hk; omega
      -- Colour `u`; the next path vertex `v` is still uncoloured.
      have hv_fresh : v ∉ s := hfresh v (by simp [Walk.support_cons])
      have hlt : (G.neighborFinset u ∩ s).card < n := by
        have hvN : v ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).2 hadj
        have hsub : G.neighborFinset u ∩ s ⊆ (G.neighborFinset u).erase v := by
          intro t ht
          exact Finset.mem_erase.2 ⟨fun he => hv_fresh (he ▸ (Finset.mem_inter.1 ht).2),
            (Finset.mem_inter.1 ht).1⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hvN] at hle
        have := hdeg u huQ
        omega
      obtain ⟨Cs', hpres⟩ := exists_coloring_induce_insert hu_not Cs hlt
      have hyS' : y ∈ insert u s := Finset.mem_insert_of_mem hyS
      have hzS' : star z ∈ insert u s := Finset.mem_insert_of_mem hzS
      have hyC' : Cs' ⟨y, hyS'⟩ = a := (hpres y hyS).trans hyC
      have hzC' : Cs' ⟨star z, hzS'⟩ = a := (hpres (star z) hzS).trans hzC
      have hsets : s ∪ (Walk.cons hadj q').support.toFinset =
          insert u s ∪ q'.support.toFinset := by
        rw [Walk.support_cons, List.toFinset_cons, Finset.union_insert, Finset.insert_union]
      rw [hsets]
      exact ih q' hlen' hq' (insert u s) Cs' hyS' hzS' hyC' hzC'
        (fun x hx => hQin x (by simp [Walk.support_cons, hx]))
        (fun x hx => by
          simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hu_not_q' (h ▸ hx),
            hfresh x (by simp [Walk.support_cons, hx])⟩)
  cases p with
  | nil => exact (hyzAdj.ne rfl).elim
  | cons hadj q =>
    -- `p` starts at already-coloured `y`; colour the suffix `q`.
    have hq : q.IsPath := ((Walk.cons_isPath_iff hadj q).1 hp).1
    have hy_not_q : y ∉ q.support := ((Walk.cons_isPath_iff hadj q).1 hp).2
    have hfinal := along q.length q rfl hq sY Cy (by simp [sY]) hzstar_mem hCy_y hCy_zstar
      (fun v hv => by
        have : v ∈ (Walk.cons hadj q).support.toFinset := by
          simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_insert,
            List.mem_toFinset] at hv ⊢
          exact Or.inr hv
        simpa [← hspan] using this)
      (fun v hv => by
        simp only [sY, Finset.mem_insert, not_or]
        exact ⟨fun hvy => hy_not_q (hvy ▸ hv), by
          have hvQ : v ∈ Q := by
            have : v ∈ (Walk.cons hadj q).support.toFinset := by
              simp only [Walk.support_cons, List.toFinset_cons, Finset.mem_insert,
                List.mem_toFinset] at hv ⊢
              exact Or.inr hv
            simpa [← hspan] using this
          exact Finset.notMem_compl.2 hvQ⟩)
    have hsets : sY ∪ q.support.toFinset = Finset.univ := by
      ext x
      constructor
      · intro; exact Finset.mem_univ _
      · intro _
        by_cases hxQ : x ∈ Q
        · -- `x` lies on the spanning path `y :: q.support`.
          have hxsup : x ∈ (Walk.cons hadj q).support.toFinset := by
            rwa [hspan]
          refine Finset.mem_union.2 ?_
          have hxmem : x = y ∨ x ∈ q.support.toFinset := by
            simpa [Walk.support_cons, List.toFinset_cons, Finset.mem_insert] using hxsup
          rcases hxmem with rfl | hxmem
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr hxmem
        · exact Finset.mem_union.2 (Or.inl (Finset.mem_insert_of_mem (Finset.mem_compl.2 hxQ)))
    rw [hsets, Finset.coe_univ] at hfinal
    exact (colorable_congr G.induceUnivIso).1 hfinal

/-- Clique-block assembly of Rabern surgery. -/
private theorem brooksSurgery_clique
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ3 : 3 ≤ Δ) (hcf : G.CliqueFree (Δ + 1))
    (hH : ¬ cliqueMinusEdge (Δ - 1) ⊑ G) (hreg' : G.IsRegularOfDegree Δ)
    {I : Set V} (hI : Maximal G.IsIndepSet I)
    {k : ℕ} (hcardV : Fintype.card V ≤ k + 1)
    (ih : ∀ {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ k → G.CliqueFree (G.maxDegree + 1) →
        (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree)
    (Q : Set V)
    (hQI : Q ⊆ (Iᶜ : Set V)) (hQcard : Q.ncard = Δ) (hQclique : G.IsClique Q) :
    G.Colorable Δ := by
  classical
  let Qf : Finset V := Q.toFinset
  have hQf_coe : (Qf : Set V) = Q := Set.coe_toFinset _
  have hQf_card : Qf.card = Δ := by
    rw [← Set.ncard_eq_toFinset_card' Q, hQcard]
  have hQcard_f : Fintype.card ↥Q = Δ := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hQcard]
  have hQreg : (G.induce Q).IsRegularOfDegree (Δ - 1) :=
    isRegularOfDegree_induce_of_isClique hQclique hQcard_f
  have hQne : Nonempty ↥Q :=
    Set.Nonempty.to_subtype ((Set.ncard_pos).1 (by omega : 0 < Q.ncard))
  have hQconn : (G.induce Q).Connected := connected_induce_of_isClique (Q := Q) hQclique
  have hstarU : ∀ v ∈ Q, ∃! w, w ∈ I ∧ G.Adj v w := fun v hv =>
    existsUnique_adj_mem_of_isRegular (by omega) hreg' hI hQI hQreg v hv
  let star : V → V := fun v =>
    if hv : v ∈ Q then Classical.choose (hstarU v hv).exists else v
  have hstar : ∀ v ∈ Q, star v ∈ I ∧ G.Adj v (star v) := by
    intro v hv
    simpa [star, hv] using Classical.choose_spec (hstarU v hv).exists
  have hstar_ne : ∃ y ∈ Q, ∃ z ∈ Q, star y ≠ star z := by
    by_contra h
    push Not at h
    obtain ⟨y0⟩ := hQne
    have hwI : star ↑y0 ∈ I := (hstar y0 y0.property).1
    have hadj : ∀ v ∈ Qf, G.Adj v (star ↑y0) := fun v hv => by
      have hvQ : v ∈ Q := by simpa [← hQf_coe] using hv
      exact (h v hvQ ↑y0 y0.property) ▸ (hstar v hvQ).2
    have : G.IsNClique (Δ + 1) (Qf ∪ {star ↑y0}) :=
      isNClique_of_const_star hQf_card (by simpa [hQf_coe] using hQclique)
        (by simpa [hQf_coe] using hQI) hwI hadj (hreg' _)
    exact hcf _ this
  obtain ⟨y0, hy0, z0, hz0, hne0⟩ := hstar_ne
  obtain ⟨y, z, hyzAdj, hstars_ne⟩ :=
    Connected.exists_adj_ne_of_ne hQconn (fun v : ↥Q => star ↑v)
      (show star ↑(⟨y0, hy0⟩ : ↥Q) ≠ star ↑(⟨z0, hz0⟩ : ↥Q) from hne0)
  set ystar := star ↑y
  set zstar := star ↑z
  have hyAdj : G.Adj ↑y ystar := (hstar _ y.property).2
  have hzAdj : G.Adj ↑z zstar := (hstar _ z.property).2
  have hystar_Qc : ystar ∈ (Qᶜ : Set V) := fun h =>
    absurd (hstar _ y.property).1 (Set.notMem_of_mem_compl (hQI h))
  have hzstar_Qc : zstar ∈ (Qᶜ : Set V) := fun h =>
    absurd (hstar _ z.property).1 (Set.notMem_of_mem_compl (hQI h))
  have hcardQc : Fintype.card ↥(Qᶜ : Set V) ≤ k := by
    have := Fintype.card_compl_set Q
    omega
  obtain ⟨Cstar⟩ := colorable_surgery_graph (G := G) hΔ3 hH hreg' hcardQc ih
    hystar_Qc hzstar_Qc hstars_ne y.property z.property hyAdj hzAdj
  let C : (G.induce (Qᶜ : Set V)).Coloring (Fin Δ) :=
    Cstar.comp (.ofLE le_sup_left)
  have hneC :
      C ⟨ystar, hystar_Qc⟩ ≠ C ⟨zstar, hzstar_Qc⟩ := by
    have hadj :
        (G.induce (Qᶜ : Set V) ⊔
          edge (⟨ystar, hystar_Qc⟩ : ↥(Qᶜ : Set V)) ⟨zstar, hzstar_Qc⟩).Adj
          ⟨ystar, hystar_Qc⟩ ⟨zstar, hzstar_Qc⟩ := by
      refine Or.inr ?_
      rw [edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, fun h => hstars_ne (congrArg Subtype.val h)⟩
    simpa [C] using Cstar.valid hadj
  exact Colorable.of_clique_block_with_stars hQclique hQcard hQI C star hstar
    (fun v hv w hw hadj =>
      eq_star_of_adj_mem_compl hreg' (by omega) hQI hQreg hv hw hadj (hstar v hv))
    y.property z.property (by simpa [ystar, zstar] using hneC)

/-- Longer odd-cycle assembly of Rabern surgery (`C₅`, `C₇`, …). -/
private theorem brooksSurgery_longOddCycle
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔeq : Δ = 3) (hΔ3 : 3 ≤ Δ) (_hcf : G.CliqueFree (Δ + 1))
    (hH : ¬ cliqueMinusEdge (Δ - 1) ⊑ G) (hreg' : G.IsRegularOfDegree Δ)
    {I : Set V} (hI : Maximal G.IsIndepSet I) [DecidablePred (· ∈ I)]
    {k : ℕ} (hcardV : Fintype.card V ≤ k + 1)
    (ih : ∀ {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ k → G.CliqueFree (G.maxDegree + 1) →
        (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree)
    (hΔ2 : (G.induce (Iᶜ : Set V)).maxDegree = 2)
    {v0 : ↥(Iᶜ : Set V)} {c : (G.induce (Iᶜ : Set V)).Walk v0 v0}
    (hc : c.IsCycle) (hlen : Odd c.length) (htri : c.length ≠ 3) :
    G.Colorable Δ := by
  classical
  have hlen_ge : 5 ≤ c.length := by
    have h3le := hc.three_le_length
    rcases hlen with ⟨t, ht⟩
    omega
  let φ : G.induce (Iᶜ : Set V) →g G := (Embedding.induce (G := G) (Iᶜ : Set V)).toHom
  let cG : G.Walk (φ v0) (φ v0) := c.map φ
  have hcG : cG.IsCycle :=
    (Walk.isCycle_map_iff_of_injective (G := G.induce (Iᶜ : Set V)) (G' := G)
      Subtype.val_injective).2 hc
  let Qf : Finset V := cG.support.toFinset
  let Q : Set V := ↑Qf
  have : DecidablePred (· ∈ Q) := Classical.decPred _
  have hQI : Q ⊆ (Iᶜ : Set V) := by
    intro x hx
    have hx' : x ∈ cG.support := List.mem_toFinset.1 (by simpa [Q, Qf] using hx)
    have hx'' : x ∈ c.support.map φ := by simpa [cG, Walk.support_map] using hx'
    rcases List.mem_map.1 hx'' with ⟨y, _, rfl⟩
    exact y.property
  have hQcard_len : Q.ncard = c.length := by
    rw [Set.ncard_coe_finset]
    change cG.support.toFinset.card = c.length
    rw [hcG.support_toFinset_card]
    simp [cG, Walk.length_map]
  have hQne : Nonempty ↥Q :=
    Set.Nonempty.to_subtype ((Set.ncard_pos).1 (by omega : 0 < Q.ncard))
  have mem_support_of_mem_Q {x : V} (hx : x ∈ Q) : x ∈ cG.support :=
    List.mem_toFinset.1 (by simpa [Q, Qf] using hx)
  have mem_Q_of_mem_support {x : V} (hx : x ∈ cG.support) : x ∈ Q := by
    simpa [Q, Qf] using List.mem_toFinset.2 hx
  -- 2-regularity under maxDegree 2.
  have hQreg : (G.induce Q).IsRegularOfDegree (Δ - 1) := by
    rw [show Δ - 1 = 2 by omega]
    intro v
    refine le_antisymm ?_ ?_
    · have hvI : (v : V) ∈ (Iᶜ : Set V) := hQI v.property
      let vI : ↥(Iᶜ : Set V) := ⟨↑v, hvI⟩
      have hsub :
          ((G.induce Q).neighborFinset v).map (Function.Embedding.subtype (· ∈ Q)) ⊆
            ((G.induce (Iᶜ : Set V)).neighborFinset vI).map
              (Function.Embedding.subtype (· ∈ (Iᶜ : Set V))) := by
        intro x hx
        rcases Finset.mem_map.1 hx with ⟨a, ha, rfl⟩
        have hadj : G.Adj ↑v ↑a := (mem_neighborFinset (G.induce Q) _ _).1 ha
        refine Finset.mem_map.2 ⟨⟨↑a, hQI a.property⟩, ?_, rfl⟩
        exact (mem_neighborFinset (G.induce (Iᶜ : Set V)) _ _).2 hadj
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hle
      exact hle.trans ((G.induce (Iᶜ : Set V)).degree_le_maxDegree vI |>.trans_eq hΔ2)
    · have hvsupp : (v : V) ∈ cG.support := mem_support_of_mem_Q v.property
      have hn : (cG.toSubgraph.neighborSet ↑v).ncard = 2 :=
        hcG.ncard_neighborSet_toSubgraph_eq_two hvsupp
      let N := (cG.toSubgraph.neighborSet ↑v).toFinset
      have hNcard : N.card = 2 := by simpa [N, ← Set.ncard_eq_toFinset_card'] using hn
      have hsub : N ⊆ ((G.induce Q).neighborFinset v).map
          (Function.Embedding.subtype (· ∈ Q)) := by
        intro w hw
        have hadj : cG.toSubgraph.Adj ↑v w := by simpa [N, Set.mem_toFinset] using hw
        have hwsupp : w ∈ cG.support :=
          cG.mem_verts_toSubgraph.1 (cG.toSubgraph.edge_vert hadj.symm)
        refine Finset.mem_map.2 ⟨⟨w, mem_Q_of_mem_support hwsupp⟩, ?_, rfl⟩
        exact (mem_neighborFinset (G.induce Q) _ _).2 (cG.toSubgraph.adj_sub hadj)
      have hle := Finset.card_le_card hsub
      rwa [hNcard, Finset.card_map, card_neighborFinset_eq_degree] at hle
  have hQconn : (G.induce Q).Connected := by
    refine (connected_iff _).2 ⟨?_, hQne⟩
    intro a b
    have ha : ↑a ∈ cG.support := mem_support_of_mem_Q a.property
    have hb : ↑b ∈ cG.support := mem_support_of_mem_Q b.property
    let cRot := cG.rotate ↑a ha
    have hb' : ↑b ∈ cRot.support := (Walk.mem_support_rotate_iff _ _ _).2 hb
    let pG := cRot.takeUntil ↑b hb'
    have hpsupp : ∀ x ∈ pG.support, x ∈ Q := fun x hx =>
      mem_Q_of_mem_support ((Walk.mem_support_rotate_iff _ _ _).1
        (Walk.support_takeUntil_subset_support cRot hb' hx))
    exact ⟨pG.induce Q hpsupp⟩
  have hΔ1 : 1 ≤ Δ := by simp [hΔeq]
  have hstarU : ∀ v ∈ Q, ∃! w, w ∈ I ∧ G.Adj v w := fun v hv =>
    existsUnique_adj_mem_of_isRegular hΔ1 hreg' hI hQI (by convert hQreg) v hv
  let star : V → V := fun v =>
    if hv : v ∈ Q then Classical.choose (hstarU v hv).exists else v
  have hstar : ∀ v ∈ Q, star v ∈ I ∧ G.Adj v (star v) := by
    intro v hv
    simpa [star, hv] using Classical.choose_spec (hstarU v hv).exists
  have hstar_ne : ∃ y ∈ Q, ∃ z ∈ Q, star y ≠ star z := by
    by_contra h
    push Not at h
    obtain ⟨y0⟩ := hQne
    have hadjAll : ∀ v ∈ Qf, G.Adj v (star ↑y0) := fun v hv => by
      have hvQ : v ∈ Q := by simpa [Q] using hv
      exact (h v hvQ ↑y0 y0.property) ▸ (hstar v hvQ).2
    have hcard_le : Qf.card ≤ G.degree (star ↑y0) := by
      have hsub : Qf ⊆ G.neighborFinset (star ↑y0) := fun v hv =>
        (mem_neighborFinset _ _ _).2 (hadjAll v hv).symm
      exact (Finset.card_le_card hsub).trans_eq (by rw [card_neighborFinset_eq_degree])
    have : Q.ncard ≤ Δ := by
      simpa [Set.ncard_coe_finset, Q, hreg' (star ↑y0)] using hcard_le
    omega
  obtain ⟨y0, hy0, z0, hz0, hne0⟩ := hstar_ne
  obtain ⟨y, z, hyzAdjQ, hstars_ne⟩ :=
    Connected.exists_adj_ne_of_ne hQconn (fun v : ↥Q => star ↑v)
      (show star ↑(⟨y0, hy0⟩ : ↥Q) ≠ star ↑(⟨z0, hz0⟩ : ↥Q) from hne0)
  set ystar := star ↑y
  set zstar := star ↑z
  have hyAdj : G.Adj ↑y ystar := (hstar _ y.property).2
  have hzAdj : G.Adj ↑z zstar := (hstar _ z.property).2
  have hystar_Qc : ystar ∈ (Qᶜ : Set V) := fun h =>
    absurd (hstar _ y.property).1 (Set.notMem_of_mem_compl (hQI h))
  have hzstar_Qc : zstar ∈ (Qᶜ : Set V) := fun h =>
    absurd (hstar _ z.property).1 (Set.notMem_of_mem_compl (hQI h))
  have hcardQc : Fintype.card ↥(Qᶜ : Set V) ≤ k := by
    have hsplit := Fintype.card_compl_set Q
    have hQcardF : Fintype.card ↥Q = Q.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have : 1 ≤ Fintype.card ↥Q := by rw [hQcardF]; omega
    omega
  obtain ⟨Cstar⟩ := colorable_surgery_graph (G := G) hΔ3 hH hreg' hcardQc ih
    hystar_Qc hzstar_Qc hstars_ne y.property z.property hyAdj hzAdj
  let C : (G.induce (Qᶜ : Set V)).Coloring (Fin Δ) :=
    Cstar.comp (.ofLE le_sup_left)
  have hneC :
      C ⟨ystar, hystar_Qc⟩ ≠ C ⟨zstar, hzstar_Qc⟩ := by
    have hadj :
        (G.induce (Qᶜ : Set V) ⊔
          edge (⟨ystar, hystar_Qc⟩ : ↥(Qᶜ : Set V)) ⟨zstar, hzstar_Qc⟩).Adj
          ⟨ystar, hystar_Qc⟩ ⟨zstar, hzstar_Qc⟩ := by
      refine Or.inr ?_
      rw [edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, fun h => hstars_ne (congrArg Subtype.val h)⟩
    simpa [C] using Cstar.valid hadj
  -- Spanning cycle in `induce Q` based at `y`.
  have hy_supp : ↑y ∈ cG.support := mem_support_of_mem_Q y.property
  let cGy : G.Walk ↑y ↑y := cG.rotate ↑y hy_supp
  have hcGy : cGy.IsCycle := hcG.rotate hy_supp
  have hsuppGy : ∀ x ∈ cGy.support, x ∈ Q := fun x hx =>
    mem_Q_of_mem_support ((Walk.mem_support_rotate_iff _ _ _).1 hx)
  let cQ : (G.induce Q).Walk y y := cGy.induce Q hsuppGy
  have hcQ : cQ.IsCycle := by
    have hmap : cQ.map (Embedding.induce (G := G) Q).toHom = cGy := by
      exact Walk.map_induce cGy hsuppGy
    exact (Walk.isCycle_map_iff_of_injective (G := G.induce Q) (G' := G)
      Subtype.val_injective).1 (hmap.symm ▸ hcGy)
  have hspanQ : ∀ t : ↥Q, t ∈ cQ.support := by
    intro t
    have ht : ↑t ∈ cGy.support :=
      (Walk.mem_support_rotate_iff _ _ _).2 (mem_support_of_mem_Q t.property)
    simpa [cQ, Walk.support_induce, List.mem_attachWith] using ht
  have hyzAdjG : G.Adj ↑y ↑z := hyzAdjQ
  -- Cycle subgraph neighbours at `y` coincide with `induce Q` neighbours.
  have hadj_cycleG : cGy.toSubgraph.Adj ↑y ↑z := by
    have hnY : (cGy.toSubgraph.neighborSet ↑y).ncard = 2 :=
      hcGy.ncard_neighborSet_toSubgraph_eq_two cGy.start_mem_support
    have himage :
        cGy.toSubgraph.neighborSet ↑y ⊆
          Subtype.val '' ((G.induce Q).neighborSet y) := by
      intro w hw
      have hadj : cGy.toSubgraph.Adj ↑y w := hw
      have hwsupp : w ∈ cGy.support :=
        cGy.mem_verts_toSubgraph.1 (cGy.toSubgraph.edge_vert hadj.symm)
      refine ⟨⟨w, hsuppGy w hwsupp⟩, ?_, rfl⟩
      exact (mem_neighborSet (G.induce Q) _ _).2 (cGy.toSubgraph.adj_sub hadj)
    have hcard_image :
        (Subtype.val '' ((G.induce Q).neighborSet y)).ncard = 2 := by
      have hdeg : (G.induce Q).degree y = 2 := by
        simpa [show Δ - 1 = 2 by omega] using hQreg y
      rw [Set.ncard_image_of_injective _ Subtype.val_injective]
      have : ((G.induce Q).neighborSet y).ncard = (G.induce Q).degree y := by
        rw [Set.ncard_eq_toFinset_card', ← card_neighborFinset_eq_degree]
        rfl
      rw [this, hdeg]
    have heq : cGy.toSubgraph.neighborSet ↑y =
        Subtype.val '' ((G.induce Q).neighborSet y) :=
      Set.eq_of_subset_of_ncard_le himage (by rw [hcard_image, hnY]) (Set.toFinite _)
    exact (heq ▸ ⟨z, (mem_neighborSet _ _ _).2 hyzAdjQ, rfl⟩ :
      ↑z ∈ cGy.toSubgraph.neighborSet ↑y)
  have hadj_cycleQ : cQ.toSubgraph.Adj y z := by
    have hmap : cQ.map (Embedding.induce (G := G) Q).toHom = cGy := by
      exact Walk.map_induce cGy hsuppGy
    have heq : cGy.toSubgraph =
        cQ.toSubgraph.map (Embedding.induce (G := G) Q).toHom := by
      rw [← hmap]
      exact Walk.toSubgraph_map (Embedding.induce (G := G) Q).toHom cQ
    have h := hadj_cycleG
    rw [heq, Subgraph.map_adj] at h
    obtain ⟨y', z', hadj, hy', hz'⟩ := h
    obtain rfl := Subtype.ext hy'
    obtain rfl := Subtype.ext hz'
    exact hadj
  obtain ⟨cQ', hcQ', hsnd, hverts⟩ := hcQ.exists_isCycle_snd_verts_eq hadj_cycleQ
  have hspanQ' : ∀ t : ↥Q, t ∈ cQ'.support := fun t => by
    rw [← Walk.mem_verts_toSubgraph, hverts, Walk.mem_verts_toSubgraph]
    exact hspanQ t
  obtain ⟨pQ0, hpQ0⟩ :=
    exists_isHamiltonian_walk_of_isCycle_snd (c := cQ') hcQ' hspanQ'
  let pQ : (G.induce Q).Walk y z := by
    rw [← hsnd]; exact pQ0
  have hpQ : pQ.IsHamiltonian := by
    subst hsnd; exact hpQ0
  let p : G.Walk ↑y ↑z := pQ.map (Embedding.induce (G := G) Q).toHom
  have hp : p.IsPath :=
    (Walk.isPath_map_iff_of_injective Subtype.val_injective).2 hpQ.isPath
  have hspan : p.support.toFinset = Qf := by
    ext x
    constructor
    · intro hx
      have hxsup : x ∈ (pQ.map (Embedding.induce (G := G) Q).toHom).support := by
        exact List.mem_toFinset.1 hx
      rw [Walk.support_map] at hxsup
      rcases List.mem_map.1 hxsup with ⟨x', _, rfl⟩
      exact x'.property
    · intro hx
      have hxQ : x ∈ Q := by simpa [Q] using hx
      have hxmem : (⟨x, hxQ⟩ : ↥Q) ∈ pQ.support := hpQ.mem_support _
      refine List.mem_toFinset.2 ?_
      change x ∈ (pQ.map (Embedding.induce (G := G) Q).toHom).support
      rw [Walk.support_map]
      exact List.mem_map.2 ⟨⟨x, hxQ⟩, hxmem, rfl⟩
  have : NeZero Δ := ⟨by omega⟩
  have hstarQc : ∀ v ∈ Qf, star v ∈ ((↑Qf : Set V)ᶜ) := fun v hv => by
    have hvQ : v ∈ Q := by simpa [Q] using hv
    exact fun h => absurd (hstar v hvQ).1 (Set.notMem_of_mem_compl (hQI h))
  have hstarAdj' : ∀ v ∈ Qf, G.Adj v (star v) := fun v hv =>
    (hstar v (by simpa [Q] using hv)).2
  have honly : ∀ v ∈ Qf, ∀ w ∈ ((↑Qf : Set V)ᶜ), G.Adj v w → w = star v :=
    fun v hv w hw hadj =>
      eq_star_of_adj_mem_compl hreg' hΔ1 hQI (by convert hQreg)
        (by simpa [Q] using hv) (by simpa [Q] using hw) hadj
        (hstar v (by simpa [Q] using hv))
  have hdeg : ∀ v ∈ Qf, (G.neighborFinset v).card ≤ Δ := fun v _ => by
    rw [card_neighborFinset_eq_degree, hreg' v]
  let C' : (G.induce ((↑Qf : Set V)ᶜ)).Coloring (Fin Δ) := by convert C
  have hne' :
      C' ⟨star ↑y, hstarQc ↑y y.property⟩ ≠
        C' ⟨star ↑z, hstarQc ↑z z.property⟩ := by
    change C ⟨ystar, hystar_Qc⟩ ≠ C ⟨zstar, hzstar_Qc⟩
    exact hneC
  exact Colorable.of_rabern_path_extension (n := Δ) (Q := Qf) p hp hspan C' star
    hstarQc hstarAdj' honly hyzAdjG hne' hdeg

/-- Core of Rabern's surgery: given a maximal independent set whose deletion yields a Brooks
counterexample containing `K_Δ` or an odd cycle, colour `G` with `Δ` colours. -/
private theorem brooksSurgery
    {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {Δ : ℕ} (hΔdef : Δ = G.maxDegree) (hΔ3 : 3 ≤ Δ)
    (hcf : G.CliqueFree (Δ + 1)) (hH : ¬ cliqueMinusEdge (Δ - 1) ⊑ G)
    (hreg' : G.IsRegularOfDegree Δ)
    {I : Set V} (hI : Maximal G.IsIndepSet I)
    [DecidablePred (· ∈ I)] [Nonempty ↥(Iᶜ : Set V)]
    (hΔ'eq : (G.induce (Iᶜ : Set V)).maxDegree = Δ - 1)
    {k : ℕ} (hcardV : Fintype.card V ≤ k + 1)
    (_hcard' : Fintype.card ↥(Iᶜ : Set V) ≤ k)
    (hQcase : ¬ (G.induce (Iᶜ : Set V)).CliqueFree Δ ∨
      ((G.induce (Iᶜ : Set V)).maxDegree = 2 ∧ (G.induce (Iᶜ : Set V)).HasOddCycle))
    (ih : ∀ {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ k → G.CliqueFree (G.maxDegree + 1) →
        (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree) :
    G.Colorable Δ := by
  classical
  rcases hQcase with hNotCF | ⟨hΔ2, hoddQ⟩
  · obtain ⟨ψ⟩ := (not_cliqueFree_iff_top_isContained Δ).1 hNotCF
    obtain ⟨Q, hQI, hQcard, hQclique⟩ := exists_clique_set_of_copy (I := I) ψ
    exact brooksSurgery_clique (G := G) hΔ3 hcf hH hreg' hI hcardV ih Q hQI hQcard hQclique
  · -- Odd-cycle case: necessarily `Δ = 3`.
    have hΔeq : Δ = 3 := by omega
    obtain ⟨v0, c, hc, hlen⟩ := hoddQ
    by_cases htri : c.length = 3
    · -- Triangle in `G'`: lift to a `K_3` in `G` and use the clique block.
      obtain ⟨s, hs⟩ :=
        (is3Clique_iff_exists_cycle_length_three
          (G := G.induce (Iᶜ : Set V))).2 ⟨v0, c, hc, htri⟩
      let Q : Set V := ↑(Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s)
      have : DecidablePred (· ∈ Q) := Classical.decPred _
      have hQI : Q ⊆ (Iᶜ : Set V) := by
        intro x hx
        have hx' : x ∈ Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s := by
          simpa [Q] using hx
        rcases Finset.mem_map.1 hx' with ⟨⟨_, hxI⟩, _, rfl⟩
        exact hxI
      have hQcard : Q.ncard = Δ := by
        rw [Set.ncard_coe_finset, Finset.card_map, hs.card_eq, hΔeq]
      have hQclique : G.IsClique Q := by
        intro a ha b hb hne
        have ha' : a ∈ Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s := by
          simpa [Q] using ha
        have hb' : b ∈ Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s := by
          simpa [Q] using hb
        rcases Finset.mem_map.1 ha' with ⟨a', haS, rfl⟩
        rcases Finset.mem_map.1 hb' with ⟨b', hbS, rfl⟩
        have hne' : a' ≠ b' := fun h => hne (congrArg Subtype.val h)
        exact hs.isClique haS hbS hne'
      exact brooksSurgery_clique (G := G) hΔ3 hcf hH hreg' hI hcardV ih Q hQI hQcard hQclique
    · -- Longer odd cycle: Rabern path endgame.
      exact brooksSurgery_longOddCycle (G := G) hΔeq hΔ3 hcf hH hreg' hI hcardV ih hΔ2 hc hlen htri



private theorem brooksAux :
    ∀ (m : ℕ) {V : Type u} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V ≤ m → G.CliqueFree (G.maxDegree + 1) →
      (G.maxDegree = 2 → ¬G.HasOddCycle) → G.Colorable G.maxDegree := by
  intro m
  induction m with
  | zero =>
    intro V G _ _ hcard _ _
    have : IsEmpty V := Fintype.card_eq_zero_iff.1 (by lia)
    exact .of_isEmpty _
  | succ k ih =>
    intro V G _ _ hcard hcf hodd
    classical
    rcases le_or_gt G.maxDegree 2 with h2 | h3
    · exact colorable_maxDegree_of_maxDegree_le_two h2 hcf hodd
    have hΔ3 : 3 ≤ G.maxDegree := h3
    set Δ := G.maxDegree with hΔdef
    rcases em (cliqueMinusEdge (Δ - 1) ⊑ G) with hH | hH
    · -- STEP 2: colouring when `G` contains `K⁻_{Δ+1}`.
      obtain ⟨φ⟩ := hH
      let S : Set V := Set.range φ
      have hcard' : Fintype.card ↥(Sᶜ : Set V) ≤ k := by
        have := Fintype.card_compl_set S
        have hS : Fintype.card ↥S = Δ + 1 := by
          dsimp [S]
          rw [Set.card_range_of_injective (f := (φ : Fin (Δ - 1 + 2) → V)) φ.injective,
            Fintype.card_fin]
          omega
        omega
      have hΔ' : (G.induce (Sᶜ : Set V)).maxDegree ≤ Δ := by
        simpa [Δ] using Copy.maxDegree_mono (Embedding.induce (Sᶜ : Set V)).toCopy
      have hcf' : (G.induce (Sᶜ : Set V)).CliqueFree (Δ + 1) := by
        intro t ht
        exact hcf _ ((isNClique_induce_iff _ t _).1 ht)
      have hcol' : (G.induce (Sᶜ : Set V)).Colorable Δ :=
        colorable_of_card_le_of_maxDegree_le (fun G => ih G) (G.induce (Sᶜ : Set V))
          hcard' hΔ3 hΔ' hcf'
      simpa [Δ] using
        Colorable.of_cliqueMinusEdge_copy (G := G) hΔ3 (le_of_eq hΔdef.symm) hcf φ hcol'
    rcases em (∃ v, G.degree v < Δ) with ⟨v, hv⟩ | hreg
    · have hcard' : Fintype.card ↥({v}ᶜ : Set V) ≤ k := by
        have := Fintype.card_compl_set ({v} : Set V)
        simp only [Set.card_singleton] at this
        omega
      have hΔ' : (G.induce ({v}ᶜ : Set V)).maxDegree ≤ Δ := by
        simpa [Δ] using Copy.maxDegree_mono (Embedding.induce ({v}ᶜ : Set V)).toCopy
      have hcf' : (G.induce ({v}ᶜ : Set V)).CliqueFree (Δ + 1) := by
        intro t ht
        exact hcf _ ((isNClique_induce_iff _ t _).1 ht)
      have hcol' : (G.induce ({v}ᶜ : Set V)).Colorable Δ :=
        colorable_of_card_le_of_maxDegree_le (fun G => ih G) (G.induce ({v}ᶜ))
          hcard' hΔ3 hΔ' hcf'
      simpa [Δ] using Colorable.of_induce_compl_singleton hcol' hv
    push Not at hreg
    have hreg' : G.IsRegularOfDegree Δ :=
      isRegularOfDegree_maxDegree_of_forall_le (by simpa [Δ] using hreg)
    obtain ⟨I, hI⟩ := exists_maximal_isIndepSet G
    -- Surgery endgame (Rabern).
    have hVne : Nonempty V := by
      by_contra hEmpty
      rw [not_nonempty_iff] at hEmpty
      have h0 : G.maxDegree = 0 := by simp [maxDegree]
      omega
    have hI_nonempty : I.Nonempty := by
      by_contra hIempty
      rw [Set.not_nonempty_iff_eq_empty] at hIempty
      rw [hIempty] at hI
      obtain ⟨v⟩ := hVne
      have hindep : G.IsIndepSet ({v} : Set V) := by
        simp [IsIndepSet, Set.pairwise_singleton]
      exact absurd (hI.2 hindep (Set.empty_subset _) (Set.mem_singleton v)) (by simp)
    have hIc_nonempty : (Iᶜ : Set V).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
      obtain ⟨v⟩ := hVne
      have hdeg0 : G.degree v = 0 := by
        rw [← card_neighborFinset_eq_degree]
        apply Finset.card_eq_zero.2
        ext w
        simp only [Finset.notMem_empty, mem_neighborFinset, iff_false]
        intro hadj
        exact hI.1 (by rw [h]; trivial) (by rw [h]; trivial) hadj.ne hadj
      have hdegΔ : G.degree v = Δ := hreg' v
      omega
    let G' : SimpleGraph ↥(Iᶜ : Set V) := G.induce (Iᶜ : Set V)
    have : Nonempty ↥(Iᶜ : Set V) := hIc_nonempty.to_subtype
    have hΔ'lt : G'.maxDegree < Δ := by
      simpa [G', Δ] using maxDegree_induce_compl_lt_of_maximal (G := G) hI
    by_cases hEasy : G'.Colorable (Δ - 1)
    · have hcol := Colorable.of_induce_compl_isIndepSet hI.1 hEasy
      have : Δ - 1 + 1 = Δ := by omega
      exact this ▸ hcol
    · have hΔ'eq : G'.maxDegree = Δ - 1 := by
        have hle : G'.maxDegree ≤ Δ - 1 := Nat.le_sub_one_of_lt hΔ'lt
        refine le_antisymm hle ?_
        by_contra hlt
        push Not at hlt
        exact hEasy (Colorable.mono (by omega) G'.colorable_maxDegree_succ)
      have hcard' : Fintype.card ↥(Iᶜ : Set V) ≤ k := by
        have hsplit := Fintype.card_compl_set I
        have hIpos : 0 < Fintype.card ↥I := by
          rw [Fintype.card_pos_iff]; exact hI_nonempty.to_subtype
        omega
      have hnot : ¬ G'.Colorable G'.maxDegree := by simpa [hΔ'eq] using hEasy
      have hQcase :
          (¬ G'.CliqueFree Δ) ∨ (G'.maxDegree = 2 ∧ G'.HasOddCycle) := by
        by_cases hcf' : G'.CliqueFree (G'.maxDegree + 1)
        · by_cases hodd' : G'.maxDegree = 2 → ¬ G'.HasOddCycle
          · exact absurd (ih G' hcard' hcf' hodd') hnot
          · push Not at hodd'
            exact Or.inr hodd'
        · left
          have : G'.maxDegree + 1 = Δ := by omega
          simpa [this] using hcf'
      exact brooksSurgery (G := G) hΔdef hΔ3 hcf hH hreg' hI hΔ'eq hcard hcard' hQcase
        (fun {V} G => @ih V G)

/-- **Brooks' theorem** (Rabern's form). -/
theorem brooks (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (h : ¬ G.Colorable G.maxDegree) :
    ¬ G.CliqueFree (G.maxDegree + 1) ∨ (G.maxDegree = 2 ∧ G.HasOddCycle) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hcf, hodd⟩ := hcon
  exact h (brooksAux _ G le_rfl hcf fun h2 => (hodd h2).elim)

end SimpleGraph

end

namespace SimpleGraph

open Finset

/-- A maximum-degree-plus-one clique in a connected graph contains every vertex. -/
private theorem complete_of_connected_maximum_clique {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (C : Finset V) (hC : G.IsNClique (G.maxDegree + 1) C) : G = ⊤ := by
  classical
  have hclosed (x : V) (hx : x ∈ C) (y : V) (hxy : G.Adj x y) : y ∈ C := by
    have hsub : C.erase x ⊆ G.neighborFinset x := by
      intro z hz
      obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
      exact (G.mem_neighborFinset x z).mpr (hC.isClique hx hzC hzx.symm)
    have hcard : (C.erase x).card = G.maxDegree := by
      rw [Finset.card_erase_of_mem hx, hC.card_eq]
      simp
    have heq : C.erase x = G.neighborFinset x :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard, G.card_neighborFinset_eq_degree]
        exact G.degree_le_maxDegree x)
    have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
    rw [← heq] at hy
    exact (Finset.mem_erase.mp hy).2
  have hnonempty : C.Nonempty := Finset.card_pos.mp (by
    rw [hC.card_eq]
    exact Nat.succ_pos _)
  obtain ⟨v, hv⟩ := hnonempty
  have hall (x : V) : x ∈ C := by
    by_contra hx
    obtain ⟨p⟩ := hc v x
    obtain ⟨d, _, hd, hnd⟩ := p.exists_boundary_dart (C : Set V) hv hx
    exact hnd (hclosed d.fst hd d.snd d.adj)
  ext x y
  change G.Adj x y ↔ x ≠ y
  exact ⟨fun h => h.ne, hC.isClique (hall x) (hall y)⟩


/-- A cycle in a connected graph of maximum degree at most two is the whole graph. -/
private theorem eq_cycle_spanningCoe_of_connected_degree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.maxDegree ≤ 2) {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    G = p.toSubgraph.spanningCoe ∧ ∀ x : V, x ∈ p.support := by
  classical
  have hdeg (x : V) : (G.neighborSet x).ncard ≤ 2 := by
    rw [Set.ncard_eq_toFinset_card', ← G.neighborFinset_def,
      G.card_neighborFinset_eq_degree]
    exact (G.degree_le_maxDegree x).trans hd
  have hneighbor (x : V) (hx : x ∈ p.toSubgraph.verts) :
      p.toSubgraph.neighborSet x = G.neighborSet x := by
    apply Set.eq_of_subset_of_ncard_le (p.toSubgraph.neighborSet_subset x)
    rw [hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)]
    exact hdeg x
  have hclosed (x : V) (hx : x ∈ p.toSubgraph.verts) (y : V)
      (hxy : G.Adj x y) : y ∈ p.toSubgraph.verts := by
    apply p.toSubgraph.neighborSet_subset_verts x
    rw [hneighbor x hx]
    exact hxy
  have hall (x : V) : x ∈ p.toSubgraph.verts := by
    by_contra hx
    obtain ⟨q⟩ := hc u x
    obtain ⟨d, _, hd, hnd⟩ := q.exists_boundary_dart p.toSubgraph.verts
      p.start_mem_verts_toSubgraph hx
    exact hnd (hclosed d.fst hd d.snd d.adj)
  refine ⟨?_, fun x => p.mem_verts_toSubgraph.mp (hall x)⟩
  ext x y
  change G.Adj x y ↔ p.toSubgraph.Adj x y
  constructor
  · intro h
    change y ∈ p.toSubgraph.neighborSet x
    rw [hneighbor x (hall x)]
    exact h
  · exact p.toSubgraph.adj_sub


/-- A cycle in a finite connected graph of maximum degree at most two gives an actual
isomorphism with the cycle graph of its length. -/
theorem cycle_iso_of_connected_degree_le_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hd : G.maxDegree ≤ 2) {u : V} (p : G.Walk u u) (hp : p.IsCycle) :
    Nonempty (cycleGraph p.length ≃g G) := by
  classical
  obtain ⟨heq, hspan⟩ := eq_cycle_spanningCoe_of_connected_degree_le_two G hc hd p hp
  have hcard : p.length = Fintype.card V := by
    have hs : p.support.toFinset = (univ : Finset V) := by
      ext x
      simp [hspan x]
    rw [← hp.support_toFinset_card, hs, card_univ]
  obtain ⟨f⟩ := (cycleGraph_isContained_iff hp.three_le_length).2 ⟨u, p, hp, rfl⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨f.injective, by simpa using hcard⟩
  let e : Fin p.length ≃ V := Equiv.ofBijective f hbij
  have hdeg (x : Fin p.length) : (cycleGraph p.length).degree x = 2 := by
    have hn : p.length = (p.length - 3) + 3 := by have := hp.three_le_length; omega
    generalize p.length = n at x hn ⊢
    match n with
    | 0 | 1 | 2 => omega
    | k + 3 => exact cycleGraph_degree_three_le
  have hneigh (x : Fin p.length) :
      ((cycleGraph p.length).neighborFinset x).image f = G.neighborFinset (f x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact (G.mem_neighborFinset _ _).2 (f.toHom.map_rel ((mem_neighborFinset _ _ _).1 hz))
    · rw [card_image_of_injective (f := (f : Fin p.length → V)) _ f.injective,
        G.card_neighborFinset_eq_degree,
        (cycleGraph p.length).card_neighborFinset_eq_degree, hdeg]
      exact (G.degree_le_maxDegree _).trans hd
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  change G.Adj (f x) (f y) ↔ (cycleGraph p.length).Adj x y
  refine ⟨?_, f.toHom.map_rel⟩
  intro h
  have hy : f y ∈ G.neighborFinset (f x) := (G.mem_neighborFinset _ _).2 h
  rw [← hneigh x] at hy
  obtain ⟨z, hz, hzy⟩ := mem_image.mp hy
  obtain rfl := f.injective hzy
  exact (mem_neighborFinset _ _ _).1 hz

/-- The complete connected Brooks alternative, with every noncomplete odd-cycle exception
represented by an actual cycle-graph isomorphism and length at least five. -/
theorem brooks_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) :
    G.Colorable G.maxDegree ∨ G = ⊤ ∨
      ∃ n : ℕ, Odd n ∧ 5 ≤ n ∧ Nonempty (cycleGraph n ≃g G) := by
  classical
  by_cases hcol : G.Colorable G.maxDegree
  · exact Or.inl hcol
  rcases G.brooks hcol with hclique | ⟨hd, u, p, hp, hodd⟩
  · obtain ⟨C, hC⟩ := not_forall.mp hclique
    have hC' : G.IsNClique (G.maxDegree + 1) C := by simpa using hC
    exact Or.inr (Or.inl (complete_of_connected_maximum_clique G hc C hC'))
  · by_cases hthree : p.length = 3
    · obtain ⟨C, hC⟩ := is3Clique_iff_exists_cycle_length_three.2 ⟨u, p, hp, hthree⟩
      exact Or.inr (Or.inl (complete_of_connected_maximum_clique G hc C (by simpa [hd] using hC)))
    · refine Or.inr (Or.inr ⟨p.length, hodd, ?_, ?_⟩)
      · have := hp.three_le_length
        obtain ⟨k, hk⟩ := hodd
        omega
      · exact cycle_iso_of_connected_degree_le_two G hc (by omega) p hp

theorem brooks_connected_degree_exception {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (hnocolor : ¬ G.Colorable G.maxDegree) : G = ⊤ ∨ G.maxDegree = 2 := by
  rcases G.brooks hnocolor with hclique | ⟨hd, hcycle⟩
  · obtain ⟨C, hC⟩ := not_forall.mp hclique
    have hC' : G.IsNClique (G.maxDegree + 1) C := by simpa using hC
    exact Or.inl (complete_of_connected_maximum_clique G hc C hC')
  · exact Or.inr hd

end SimpleGraph

end P62_Part_Brooks

section P62_Part_GallaiList


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma adjacent_lists_eq_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : G.Adj u v) : L u = L v := by
  apply Finset.Subset.antisymm
  · intro c hcu
    by_contra hcv
    exact hbad (edge_list_difference G S L hu hv huv.symm (hdelete u hu)
      hbound hcu hcv)
  · intro c hcv
    by_contra hcu
    exact hbad (edge_list_difference G S L hv hu huv (hdelete v hv)
      hbound hcv hcu)

lemma constant_lists_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ u ∈ S, ∀ v ∈ S, L u = L v := by
  intro u hu v hv
  by_contra hne
  obtain ⟨a, b, hab, hne'⟩ := hconn.exists_adj_ne_of_ne
    (fun w : (S : Set V) => L w.val) (a := ⟨u, hu⟩) (b := ⟨v, hv⟩) hne
  exact hne' (adjacent_lists_eq_of_bad G S L hdelete hbound hbad
    a.property b.property hab)

lemma degree_eq_list_card_of_bad (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ v ∈ S, localDegree G S v = (L v).card := by
  intro v hv
  apply Nat.le_antisymm (hbound v hv)
  by_contra hle
  exact hbad (connected_strict G S hconn L hv hbound (Nat.lt_of_not_ge hle))

lemma two_connected_bad_lists_gallai (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hconn : (G.induce (S : Set V)).Connected)
    (hdelete : ∀ u ∈ S, (G.induce ((S.erase u : Finset V) : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) : GallaiTreeOn G S := by
  classical
  let H := G.induce (S : Set V)
  letI : Nonempty (S : Set V) := hconn.nonempty
  obtain ⟨r, hr⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let C := L r
  have hconstant : ∀ v ∈ S, L v = C :=
    fun v hv => constant_lists_of_bad G S L hconn hdelete hbound hbad v hv r hr
  have hdegree : ∀ v ∈ S, localDegree G S v = C.card := by
    intro v hv
    rw [degree_eq_list_card_of_bad G S L hconn hbound hbad v hv, hconstant v hv]
  have hregular : H.IsRegularOfDegree C.card := by
    intro v
    exact (degree_induce_finset G S v).trans (hdegree v.val v.property)
  have hmax : H.maxDegree = C.card := hregular.maxDegree_eq
  have hnocolor : ¬ H.Colorable H.maxDegree := by
    intro hc
    rw [hmax] at hc
    let f : H.Coloring (C : Set (Fin 5)) := hc.toColoring (by simp)
    apply hbad
    apply HasListColoringOn.of_induce G S L
    refine ⟨fun v => (f v).val, ?_, ?_⟩
    · intro v _
      change (f v).val ∈ L v.val
      rw [hconstant v.val v.property]
      exact (f v).property
    · intro v _ w _ hvw he
      exact f.valid hvw (Subtype.ext he)
  rcases H.brooks_connected_degree_exception hconn hnocolor with htop | htwo
  · apply GallaiTreeOn.clique S hcard
    intro a ha b hb hab
    have hadj : H.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [htop]
      exact (SimpleGraph.top_adj _ _).mpr (fun he => hab (congrArg Subtype.val he))
    exact hadj
  · have hdegree2 : ∀ v ∈ S, localDegree G S v = 2 := by
      intro v hv
      rw [hdegree v hv, ← hmax, htwo]
    apply GallaiTreeOn.regular S _ hconn hdegree2
    have hsmall := H.degree_lt_card_verts (⟨r, hr⟩ : (S : Set V))
    rw [degree_induce_finset G S, hdegree2 r hr] at hsmall
    have hsize : 2 < S.card := by simpa using hsmall
    omega

theorem bad_lists_gallai_tree (S : Finset V) (L : V → Finset (Fin 5))
    (hconn : (G.induce (S : Set V)).Connected)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) : GallaiTreeOn G S := by
  classical
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    have hnonempty : S.Nonempty := by
      obtain ⟨v⟩ := hconn.nonempty
      exact ⟨v.val, v.property⟩
    by_cases hone : S.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      exact GallaiTreeOn.singleton v
    have hcard : 2 ≤ S.card := by
      have := Finset.card_pos.mpr hnonempty
      omega
    by_cases hcut : ∃ r ∈ S, ¬ (G.induce ((S.erase r : Finset V) : Set V)).Connected
    · obtain ⟨r, hr, hcut⟩ := hcut
      obtain ⟨A, B, hAB, hinter, hcardA, hcardB, hltA, hltB,
        hcross, hconnA, hconnB⟩ := cutvertex_split G S hcard hr hconn hcut
      have hboundAB : ∀ w ∈ A ∪ B, localDegree G (A ∪ B) w ≤ (L w).card := by
        simpa only [hAB] using hbound
      have hbadAB : ¬ HasListColoringOn G (A ∪ B) L := by simpa only [hAB] using hbad
      obtain ⟨hboundA, hbadA, hboundB, hbadB⟩ :=
        cutvertex_bad_lists G A B L hinter hcross hconnA hconnB hboundAB hbadAB
      have hAS : A ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hAB ▸ Finset.subset_union_left, fun he => by
          have hecard := congrArg Finset.card he
          omega⟩
      have hBS : B ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hAB ▸ Finset.subset_union_right, fun he => by
          have hecard := congrArg Finset.card he
          omega⟩
      have hA := ih A hAS (Function.update L r (badColors G A L r)) hconnA hboundA hbadA
      have hB := ih B hBS (Function.update L r (badColors G B L r)) hconnB hboundB hbadB
      rw [← hAB]
      exact GallaiTreeOn.glue A B r hA hB hcardA hcardB hinter hcross
    · apply two_connected_bad_lists_gallai G S L hcard hconn _ hbound hbad
      intro u hu
      by_contra h
      exact hcut ⟨u, hu, h⟩

end P62
end P62_Part_GallaiList

section P62_Part_CriticalGallai


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def availableColors (S : Finset V) (f : V → Fin 5) (v : V) : Finset (Fin 5) :=
  Finset.univ \ ((Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).image f)

lemma mem_availableColors (S : Finset V) (f : V → Fin 5) (v : V) (c : Fin 5) :
    c ∈ availableColors G S f v ↔ ∀ w, w ∉ S → G.Adj v w → f w ≠ c := by
  simp only [availableColors, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, not_exists, not_and]
  tauto

lemma degree_split (S : Finset V) (v : V) :
    localDegree G S v + (Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).card =
      G.degree v := by
  have heq : (S.filter (G.Adj v)) ∪
      (Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    tauto
  have hdisjoint : Disjoint (S.filter (G.Adj v))
      (Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w) := by
    apply Finset.disjoint_left.mpr
    intro w hw1 hw2
    exact (Finset.mem_filter.mp hw2).2.1 (Finset.mem_filter.mp hw1).1
  rw [localDegree, ← Finset.card_union_of_disjoint hdisjoint, heq,
    SimpleGraph.card_neighborFinset_eq_degree]

lemma degree_le_availableColors (S : Finset V) (f : V → Fin 5) {v : V}
    (hdegree : G.degree v ≤ 5) :
    localDegree G S v ≤ (availableColors G S f v).card := by
  have hsplit := degree_split G S v
  have himage : ((Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).image f).card ≤
      (Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).card := Finset.card_image_le
  have hcard : (availableColors G S f v).card =
      5 - ((Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).image f).card := by
    simp [availableColors, Finset.card_sdiff]
  omega

lemma colorable_of_availableColors (S : Finset V) (f : V → Fin 5)
    (hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v)
    (hinside : HasListColoringOn G S (availableColors G S f)) : G.Colorable 5 := by
  obtain ⟨g, hg, hvalid⟩ := hinside
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ S then g v else f v) ?_⟩
  intro u v huv
  by_cases hu : u ∈ S
  · by_cases hv : v ∈ S
    · simpa only [if_pos hu, if_pos hv] using hvalid u hu v hv huv
    · have h := (mem_availableColors G S f u (g u)).mp (hg u hu) v hv huv
      simpa only [if_pos hu, if_neg hv] using h.symm
  · by_cases hv : v ∈ S
    · have h := (mem_availableColors G S f v (g v)).mp (hg v hv) u hu huv.symm
      simpa only [if_neg hu, if_pos hv] using h
    · simpa only [if_neg hu, if_neg hv] using hout u hu v hv huv

lemma card_availableColors_of_injOn (S : Finset V) (f : V → Fin 5)
    (hinj : Set.InjOn f ((S : Set V)ᶜ)) {v : V} (hdegree : G.degree v = 5) :
    (availableColors G S f v).card = localDegree G S v := by
  have hsplit := degree_split G S v
  rw [hdegree] at hsplit
  have himage : ((Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).image f).card =
      (Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w).card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hinj (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hy).2.1 hxy
  simp only [availableColors, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin, himage]
  omega

lemma degree_lt_availableColors_of_collision (S : Finset V) (f : V → Fin 5)
    {v x y : V} (hdegree : G.degree v ≤ 5) (hx : x ∉ S) (hy : y ∉ S)
    (hvx : G.Adj v x) (hvy : G.Adj v y) (hxy : x ≠ y) (hfxy : f x = f y) :
    localDegree G S v < (availableColors G S f v).card := by
  let N := Finset.univ.filter fun w => w ∉ S ∧ G.Adj v w
  have hxN : x ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hvx⟩
  have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy, hvy⟩
  have heq : (N.erase x).image f = N.image f := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.erase_subset x N)
    · intro c hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
      by_cases hwx : w = x
      · subst w
        exact Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, hyN⟩, hfxy.symm⟩
      · exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hwx, hw⟩, rfl⟩
  have hlt : (N.image f).card < N.card := by
    rw [← heq]
    exact Finset.card_image_le.trans_lt
      (Finset.card_lt_card (Finset.erase_ssubset hxN))
  have hsplit := degree_split G S v
  change localDegree G S v + N.card = G.degree v at hsplit
  have hcard : (availableColors G S f v).card = 5 - (N.image f).card := by
    simp only [availableColors, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, N]
  omega

theorem critical_low_connected_gallai (S : Finset V)
    (hconn : (G.induce (S : Set V)).Connected)
    (hdegree : ∀ v ∈ S, G.degree v = 5)
    (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5) :
    GallaiTreeOn G S := by
  classical
  obtain ⟨r⟩ := hconn.nonempty
  obtain ⟨c⟩ := hcrit r.val
  let f : V → Fin 5 := fun v => if h : v = r.val then 0 else c ⟨v, h⟩
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    have hur : u ≠ r.val := fun e => hu (e.symm ▸ r.property)
    have hvr : v ≠ r.val := fun e => hv (e.symm ▸ r.property)
    simpa only [f, dif_neg hur, dif_neg hvr] using
      c.valid (show (G.induce {u : V | u ≠ r.val}).Adj ⟨u, hur⟩ ⟨v, hvr⟩ from huv)
  apply bad_lists_gallai_tree G S (availableColors G S f) hconn
  · intro v hv
    exact degree_le_availableColors G S f (by rw [hdegree v hv])
  · intro hinside
    exact hnc (colorable_of_availableColors G S f hout hinside)

end P62
end P62_Part_CriticalGallai

section P62_Part_Forest


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

lemma gallaiForestOn_of_connected_induces (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V)
    (h : ∀ T ⊆ S, (G.induce (T : Set V)).Connected → GallaiTreeOn G T) :
    GallaiForestOn G S := by
  classical
  revert h
  refine Finset.strongInductionOn S ?_
  intro S ih h
  by_cases hS : S = ∅
  · subst S
    exact GallaiForestOn.empty
  by_cases hconn : (G.induce (S : Set V)).Connected
  · exact GallaiForestOn.tree S (h S (Finset.Subset.refl S) hconn)
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let H := G.induce (S : Set V)
  let R : V → Prop := fun x => ∃ hx : x ∈ S, H.Reachable ⟨v, hv⟩ ⟨x, hx⟩
  let C := S.filter R
  have hCS : C ⊆ S := Finset.filter_subset _ _
  have hvC : v ∈ C := by
    exact Finset.mem_filter.mpr ⟨hv, hv, SimpleGraph.Reachable.rfl⟩
  have hCne : C ≠ S := by
    intro heq
    apply hconn
    apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
    refine ⟨⟨v, hv⟩, ?_⟩
    intro x
    have hxC : x.val ∈ C := by
      rw [heq]
      exact x.property
    obtain ⟨hx, hr⟩ := (Finset.mem_filter.mp hxC).2
    exact hr
  have hCstrict : C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hCS, hCne⟩
  have hDS : S \ C ⊆ S := Finset.sdiff_subset
  have hDne : S \ C ≠ S := by
    intro heq
    have hvD : v ∈ S \ C := by
      rw [heq]
      exact hv
    exact (Finset.mem_sdiff.mp hvD).2 hvC
  have hDstrict : S \ C ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hDS, hDne⟩
  have hCF : GallaiForestOn G C :=
    ih C hCstrict (fun T hTC hT => h T (hTC.trans hCS) hT)
  have hDF : GallaiForestOn G (S \ C) :=
    ih (S \ C) hDstrict (fun T hTD hT => h T (hTD.trans hDS) hT)
  have hcross : noCross G C (S \ C) := by
    intro x hx y hy hadj
    obtain ⟨hxS, hr⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyS, hyC⟩ := Finset.mem_sdiff.mp hy
    apply hyC
    refine Finset.mem_filter.mpr ⟨hyS, hyS, ?_⟩
    exact hr.trans (SimpleGraph.Adj.reachable
      (show H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from hadj))
  have hunion : C ∪ (S \ C) = S := Finset.union_sdiff_of_subset hCS
  simpa only [hunion] using
    (GallaiForestOn.union C (S \ C) hCF hDF Finset.disjoint_sdiff hcross)

end P62
end P62_Part_Forest

section P62_Part_Structural


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

def highVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => 5 < G.degree v)

def lowVertices (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v = 5)

lemma sum_degree_excess_eq_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hedges : G.edgeFinset.card = 29)
    (hmin : ∀ v, 5 ≤ G.degree v) :
    ∑ v, (G.degree v - 5) = 3 := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hedges] at hsum
  have hsplit : (∑ v, (G.degree v - 5)) + 5 * Fintype.card V = ∑ v, G.degree v := by
    calc
      _ = ∑ v, ((G.degree v - 5) + 5) := by simp [sum_add_distrib, mul_comm]
      _ = ∑ v, G.degree v := by
        apply sum_congr rfl
        intro v hv
        exact Nat.sub_add_cancel (hmin v)
  rw [hcard] at hsplit
  omega

lemma degree_le_eight_of_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) (v : V) : G.degree v ≤ 8 := by
  have hle : G.degree v - 5 ≤ ∑ w, (G.degree w - 5) :=
    single_le_sum (f := fun w => G.degree w - 5) (fun w _ => Nat.zero_le _) (mem_univ v)
  rw [hexcess] at hle
  omega

lemma highVertices_card_le_three (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) : (highVertices G).card ≤ 3 := by
  have hle : (highVertices G).card ≤ ∑ v ∈ highVertices G, (G.degree v - 5) := by
    calc
      _ = ∑ _v ∈ highVertices G, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        have hv' : 5 < G.degree v := (mem_filter.mp hv).2
        omega
  have hle' : (∑ v ∈ highVertices G, (G.degree v - 5)) ≤ ∑ v, (G.degree v - 5) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  omega

lemma highVertices_nonempty (G : SimpleGraph V) [DecidableRel G.Adj]
    (hexcess : ∑ v, (G.degree v - 5) = 3) : (highVertices G).Nonempty := by
  by_contra hn
  have hz : ∀ v, G.degree v - 5 = 0 := by
    intro v
    by_contra hne
    have hhigh : 5 < G.degree v := by omega
    exact hn ⟨v, mem_filter.mpr ⟨mem_univ v, hhigh⟩⟩
  simp only [hz, sum_const_zero] at hexcess
  omega

lemma low_high_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : ∀ v, 5 ≤ G.degree v) :
    Disjoint (lowVertices G) (highVertices G) ∧
      lowVertices G ∪ highVertices G = univ := by
  constructor
  · rw [Finset.disjoint_left]
    intro v hlow hhigh
    have hl : G.degree v = 5 := (mem_filter.mp hlow).2
    have hh : 5 < G.degree v := (mem_filter.mp hhigh).2
    omega
  · ext v
    simp only [lowVertices, highVertices, mem_union, mem_filter, mem_univ, true_and,
      iff_true]
    have hv := hmin v
    omega

lemma low_high_card_add (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 11) (hmin : ∀ v, 5 ≤ G.degree v) :
    (lowVertices G).card + (highVertices G).card = 11 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  rw [← card_union_of_disjoint hd, hu, card_univ, hcard]

end P62
end P62_Part_Structural

section P62_Part_AtomCover


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

def GallaiAtom (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) : Prop :=
  2 ≤ B.card ∧ (G.IsClique (B : Set V) ∨
    (3 ≤ B.card ∧ ∀ v ∈ B, localDegree G B v = 2))

def localTerm (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (B : Finset V) : ℕ :=
  if v ∈ B then localDegree G B v else 0

structure AtomCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) where
  blocks : List (Finset V)
  contained : ∀ B ∈ blocks, B ⊆ S
  atomic : ∀ B ∈ blocks, GallaiAtom G B
  cost_sum : (blocks.map (fun B => B.card - 1)).sum = S.card - 1
  local_sum : ∀ v ∈ S, (blocks.map (localTerm G v)).sum = localDegree G S v
  vertex_cover : 2 ≤ S.card → ∀ v ∈ S, ∃ B ∈ blocks, v ∈ B
  edge_cover : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ B ∈ blocks, u ∈ B ∧ v ∈ B

lemma mem_both_eq_of_inter_singleton {S T : Finset V} {r v : V}
    (hinter : S ∩ T = {r}) (hS : v ∈ S) (hT : v ∈ T) : v = r := by
  have hv : v ∈ S ∩ T := mem_inter.mpr ⟨hS, hT⟩
  simpa only [hinter, mem_singleton] using hv

lemma adj_same_piece {G : SimpleGraph V} {S T : Finset V} {r u v : V}
    (hinter : S ∩ T = {r}) (hcross : noCross G (S.erase r) (T.erase r))
    (hu : u ∈ S ∪ T) (hv : v ∈ S ∪ T) (hadj : G.Adj u v) :
    (u ∈ S ∧ v ∈ S) ∨ (u ∈ T ∧ v ∈ T) := by
  have hr : r ∈ S ∩ T := by rw [hinter]; exact mem_singleton_self r
  obtain ⟨hrS, hrT⟩ := mem_inter.mp hr
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · exact Or.inl ⟨huS, hvS⟩
    · have hvT : v ∈ T := (mem_union.mp hv).resolve_left hvS
      by_cases huT : u ∈ T
      · exact Or.inr ⟨huT, hvT⟩
      · have hur : u ≠ r := fun h => huT (h ▸ hrT)
        have hvr : v ≠ r := fun h => hvS (h ▸ hrS)
        exact False.elim (hcross u (mem_erase.mpr ⟨hur, huS⟩)
          v (mem_erase.mpr ⟨hvr, hvT⟩) hadj)
  · have huT : u ∈ T := (mem_union.mp hu).resolve_left huS
    by_cases hvT : v ∈ T
    · exact Or.inr ⟨huT, hvT⟩
    · have hvS : v ∈ S := (mem_union.mp hv).resolve_right hvT
      have hur : u ≠ r := fun h => huS (h ▸ hrS)
      have hvr : v ≠ r := fun h => hvT (h ▸ hrT)
      exact False.elim (hcross v (mem_erase.mpr ⟨hvr, hvS⟩)
        u (mem_erase.mpr ⟨hur, huT⟩) hadj.symm)

lemma localDegree_glue {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} {r v : V} (hinter : S ∩ T = {r})
    (hcross : noCross G (S.erase r) (T.erase r)) (hv : v ∈ S ∪ T) :
    localDegree G (S ∪ T) v =
      (if v ∈ S then localDegree G S v else 0) +
        (if v ∈ T then localDegree G T v else 0) := by
  let A := if v ∈ S then S.filter (G.Adj v) else ∅
  let B := if v ∈ T then T.filter (G.Adj v) else ∅
  have hA (w : V) : w ∈ A ↔ v ∈ S ∧ w ∈ S ∧ G.Adj v w := by
    by_cases hs : v ∈ S <;> simp [A, hs]
  have hB (w : V) : w ∈ B ↔ v ∈ T ∧ w ∈ T ∧ G.Adj v w := by
    by_cases ht : v ∈ T <;> simp [B, ht]
  have heq : (S ∪ T).filter (G.Adj v) = A ∪ B := by
    ext w
    constructor
    · intro hmem
      obtain ⟨hw, hadj⟩ := mem_filter.mp hmem
      rcases adj_same_piece hinter hcross hv hw hadj with h | h
      · exact mem_union.mpr (Or.inl ((hA w).mpr ⟨h.1, h.2, hadj⟩))
      · exact mem_union.mpr (Or.inr ((hB w).mpr ⟨h.1, h.2, hadj⟩))
    · intro hmem
      rcases mem_union.mp hmem with ha | hb
      · obtain ⟨hvS, hwS, hadj⟩ := (hA w).mp ha
        exact mem_filter.mpr ⟨mem_union_left T hwS, hadj⟩
      · obtain ⟨hvT, hwT, hadj⟩ := (hB w).mp hb
        exact mem_filter.mpr ⟨mem_union_right S hwT, hadj⟩
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    obtain ⟨hvS, hwS, hadj⟩ := (hA w).mp hwA
    obtain ⟨hvT, hwT, _⟩ := (hB w).mp hwB
    have hvr := mem_both_eq_of_inter_singleton hinter hvS hvT
    have hwr := mem_both_eq_of_inter_singleton hinter hwS hwT
    exact hadj.ne (hvr.trans hwr.symm)
  have hh : localDegree G (S ∪ T) v = A.card + B.card := by
    rw [localDegree, heq, card_union_of_disjoint hd]
  by_cases hs : v ∈ S <;> by_cases ht : v ∈ T <;>
    simpa only [A, B, hs, ht, if_true, if_false, localDegree, card_empty] using hh

lemma AtomCover.local_sum_if {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (v : V) :
    (h.blocks.map (localTerm G v)).sum = if v ∈ S then localDegree G S v else 0 := by
  by_cases hv : v ∈ S
  · simpa only [if_pos hv] using h.local_sum v hv
  · rw [if_neg hv]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
    have hvB : v ∉ B := fun hmem => hv (h.contained B hB hmem)
    exact if_neg hvB

lemma GallaiTreeOn.atomCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : Nonempty (AtomCover G S) := by
  induction h with
  | singleton v =>
      refine ⟨⟨[], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · simp
      · simp
      · simp
      · intro w hw
        have hwv : w = v := mem_singleton.mp hw
        subst w
        have hf : ({v} : Finset V).filter (G.Adj v) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro x hx
          have he : x = v := mem_singleton.mp hx
          subst x
          exact G.irrefl
        simp only [List.map_nil, List.sum_nil, localDegree, hf, card_empty]
      · intro hcard
        simp only [card_singleton] at hcard
        omega
      · intro u hu w hw hadj
        have huv := mem_singleton.mp hu
        have hwv := mem_singleton.mp hw
        exact False.elim (hadj.ne (huv.trans hwv.symm))
  | clique S hcard hclique =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact subset_rfl
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact ⟨hcard, Or.inl hclique⟩
      · simp
      · intro v hv
        simp [localTerm, hv]
      · intro hc v hv
        exact ⟨S, by simp, hv⟩
      · intro u hu v hv hadj
        exact ⟨S, by simp, hu, hv⟩
  | regular S hcard hconn hdegree =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact subset_rfl
      · intro B hB
        have hBS : B = S := by simpa using hB
        subst B
        exact ⟨by omega, Or.inr ⟨hcard, hdegree⟩⟩
      · simp
      · intro v hv
        simp [localTerm, hv]
      · intro hc v hv
        exact ⟨S, by simp, hv⟩
      · intro u hu v hv hadj
        exact ⟨S, by simp, hu, hv⟩
  | glue S T r hS hT hcardS hcardT hinter hcross ihS ihT =>
      obtain ⟨A⟩ := ihS
      obtain ⟨B⟩ := ihT
      refine ⟨⟨A.blocks ++ B.blocks, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        rcases List.mem_append.mp hC with ha | hb
        · exact (A.contained C ha).trans subset_union_left
        · exact (B.contained C hb).trans subset_union_right
      · intro C hC
        rcases List.mem_append.mp hC with ha | hb
        · exact A.atomic C ha
        · exact B.atomic C hb
      · rw [List.map_append, List.sum_append, A.cost_sum, B.cost_sum]
        have hc := card_union_add_card_inter S T
        rw [hinter, card_singleton] at hc
        omega
      · intro v hv
        rw [List.map_append, List.sum_append, A.local_sum_if, B.local_sum_if]
        exact (localDegree_glue hinter hcross hv).symm
      · intro hc v hv
        rcases mem_union.mp hv with hvS | hvT
        · obtain ⟨C, hC, hvC⟩ := A.vertex_cover hcardS v hvS
          exact ⟨C, List.mem_append.mpr (Or.inl hC), hvC⟩
        · obtain ⟨C, hC, hvC⟩ := B.vertex_cover hcardT v hvT
          exact ⟨C, List.mem_append.mpr (Or.inr hC), hvC⟩
      · intro u hu v hv hadj
        rcases adj_same_piece hinter hcross hu hv hadj with hh | hh
        · obtain ⟨C, hC, huC, hvC⟩ := A.edge_cover u hh.1 v hh.2 hadj
          exact ⟨C, List.mem_append.mpr (Or.inl hC), huC, hvC⟩
        · obtain ⟨C, hC, huC, hvC⟩ := B.edge_cover u hh.1 v hh.2 hadj
          exact ⟨C, List.mem_append.mpr (Or.inr hC), huC, hvC⟩

def degreeSum (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, localDegree G S v

lemma localDegree_le_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) : localDegree G S v ≤ S.card - 1 := by
  have hsub : S.filter (G.Adj v) ⊆ S.erase v := by
    intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hadj.ne.symm, hwS⟩
  exact (card_le_card hsub).trans_eq (card_erase_of_mem hv)

lemma localTerm_sum_subset {G : SimpleGraph V} [DecidableRel G.Adj]
    {B S : Finset V} (hBS : B ⊆ S) :
    (∑ v ∈ S, localTerm G v B) = degreeSum G B := by
  have hf : S.filter (fun v => v ∈ B) = B := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hBS h, h⟩⟩
  simp only [localTerm]
  rw [← sum_filter, hf]
  rfl

lemma AtomCover.degreeSum_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) :
    degreeSum G S = (h.blocks.map (degreeSum G)).sum := by
  have hcomm (bs : List (Finset V)) (hsub : ∀ B ∈ bs, B ⊆ S) :
      (∑ v ∈ S, (bs.map (localTerm G v)).sum) = (bs.map (degreeSum G)).sum := by
    induction bs with
    | nil => simp
    | cons B bs ih =>
        have hBS : B ⊆ S := hsub B (List.mem_cons_self)
        have hbs : ∀ C ∈ bs, C ⊆ S := fun C hC => hsub C (List.mem_cons_of_mem _ hC)
        simp only [List.map_cons, List.sum_cons, sum_add_distrib]
        rw [localTerm_sum_subset hBS, ih hbs]
  calc
    _ = ∑ v ∈ S, (h.blocks.map (localTerm G v)).sum := by
      apply sum_congr rfl
      intro v hv
      exact (h.local_sum v hv).symm
    _ = _ := hcomm h.blocks h.contained

lemma degreeSum_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hc : G.IsClique (B : Set V)) :
    degreeSum G B = B.card * (B.card - 1) := by
  unfold degreeSum
  calc
    _ = ∑ _v ∈ B, (B.card - 1) := by
      apply sum_congr rfl
      intro v hv
      exact localDegree_eq_card_sub_one_of_clique hc hv
    _ = _ := by simp [mul_comm]

lemma degreeSum_regular {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hd : ∀ v ∈ B, localDegree G B v = 2) :
    degreeSum G B = 2 * B.card := by
  unfold degreeSum
  calc
    _ = ∑ _v ∈ B, 2 := by
      apply sum_congr rfl
      exact hd
    _ = _ := by simp [mul_comm]

lemma clique_of_localDegree_eq_card_sub_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hd : ∀ v ∈ B, localDegree G B v = B.card - 1) :
    G.IsClique (B : Set V) := by
  intro v hv w hw hvw
  have hsub : B.filter (G.Adj v) ⊆ B.erase v := by
    intro x hx
    obtain ⟨hxB, hAdj⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hAdj.ne.symm, hxB⟩
  have hcard : (B.erase v).card ≤ (B.filter (G.Adj v)).card := by
    rw [card_erase_of_mem hv]
    exact (hd v hv).ge
  have heq : B.filter (G.Adj v) = B.erase v := eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ B.erase v := mem_erase.mpr ⟨hvw.symm, hw⟩
  rw [← heq] at hw'
  exact (mem_filter.mp hw').2

lemma clique_of_regular_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (hcard : B.card = 3)
    (hd : ∀ v ∈ B, localDegree G B v = 2) : G.IsClique (B : Set V) := by
  apply clique_of_localDegree_eq_card_sub_one
  intro v hv
  rw [hd v hv, hcard]

def AtomCover.reorder {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {bs : List (Finset V)}
    (hp : h.blocks.Perm bs) : AtomCover G S := by
  refine ⟨bs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B hB
    exact h.contained B (hp.mem_iff.mpr hB)
  · intro B hB
    exact h.atomic B (hp.mem_iff.mpr hB)
  · exact (hp.map _).sum_eq.symm.trans h.cost_sum
  · intro v hv
    exact (hp.map _).sum_eq.symm.trans (h.local_sum v hv)
  · intro hc v hv
    obtain ⟨B, hB, hvB⟩ := h.vertex_cover hc v hv
    exact ⟨B, hp.mem_iff.mp hB, hvB⟩
  · intro u hu v hv hadj
    obtain ⟨B, hB, huB, hvB⟩ := h.edge_cover u hu v hv hadj
    exact ⟨B, hp.mem_iff.mp hB, huB, hvB⟩

end P62
end P62_Part_AtomCover

section P62_Part_Bookkeeping


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma localDegree_add_of_disjoint (S T : Finset V) (hdisjoint : Disjoint S T) (v : V) :
    localDegree G S v + localDegree G T v = localDegree G (S ∪ T) v := by
  unfold localDegree
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact hdisjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma localDegree_add_of_partition (S T : Finset V) (hdisjoint : Disjoint S T)
    (hunion : S ∪ T = Finset.univ) (v : V) :
    localDegree G S v + localDegree G T v = G.degree v := by
  rw [localDegree_add_of_disjoint G S T hdisjoint, hunion, localDegree_univ]

lemma cross_degree_sum_comm (S T : Finset V) :
    (∑ v ∈ S, localDegree G T v) = ∑ w ∈ T, localDegree G S w := by
  simp only [localDegree, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro v hv
  simp only [G.adj_comm]

lemma sum_degrees_on_high (hcard : Fintype.card V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v) :
    (∑ v ∈ highVertices G, G.degree v) = 5 * (highVertices G).card + 3 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have hc := low_high_card_add G hcard hmin
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [hedges] at hsum
  have hlow : (∑ v ∈ lowVertices G, G.degree v) = 5 * (lowVertices G).card := by
    calc
      _ = ∑ _v ∈ lowVertices G, 5 := by
        apply Finset.sum_congr rfl
        intro v hv
        exact (Finset.mem_filter.mp hv).2
      _ = _ := by simp [mul_comm]
  have hsplit : (∑ v ∈ lowVertices G, G.degree v) +
      (∑ v ∈ highVertices G, G.degree v) = 58 := by
    rw [← Finset.sum_union hd, hu]
    exact hsum
  omega

lemma degree_high_add_card_le_nine (hcard : Fintype.card V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v)
    {v : V} (hv : v ∈ highVertices G) :
    G.degree v + (highVertices G).card ≤ 9 := by
  have hsum := sum_degrees_on_high G hcard hedges hmin
  have htail : 6 * ((highVertices G).card - 1) ≤
      ∑ w ∈ (highVertices G).erase v, G.degree w := by
    calc
      _ = ∑ _w ∈ (highVertices G).erase v, 6 := by
        simp [Finset.card_erase_of_mem hv, mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro w hw
        have hh : 5 < G.degree w :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hw)).2
        omega
  have heq := Finset.sum_erase_add (s := highVertices G) (f := fun w => G.degree w) hv
  have hpos := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma high_degree_eq_six_of_card_three (hcard : Fintype.card V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v)
    (hthree : (highVertices G).card = 3) :
    ∀ v ∈ highVertices G, G.degree v = 6 := by
  intro v hv
  have hle := degree_high_add_card_le_nine G hcard hedges hmin hv
  have hgt : 5 < G.degree v := (Finset.mem_filter.mp hv).2
  omega

lemma low_internal_degree_bounds (hmin : ∀ v, 5 ≤ G.degree v)
    {v : V} (hv : v ∈ lowVertices G) :
    5 - (highVertices G).card ≤ localDegree G (lowVertices G) v ∧
      localDegree G (lowVertices G) v ≤ 5 := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have heq := localDegree_add_of_partition G (lowVertices G) (highVertices G) hd hu v
  have hdeg : G.degree v = 5 := (Finset.mem_filter.mp hv).2
  have hcard : localDegree G (highVertices G) v ≤ (highVertices G).card :=
    Finset.card_filter_le _ _
  omega

lemma low_high_internal_degree_sum (hcard : Fintype.card V = 11)
    (hedges : G.edgeFinset.card = 29) (hmin : ∀ v, 5 ≤ G.degree v) :
    degreeSum G (lowVertices G) + 10 * (highVertices G).card =
      52 + degreeSum G (highVertices G) := by
  obtain ⟨hd, hu⟩ := low_high_partition G hmin
  have hc := low_high_card_add G hcard hmin
  have hhigh := sum_degrees_on_high G hcard hedges hmin
  have hlow : degreeSum G (lowVertices G) +
      (∑ v ∈ lowVertices G, localDegree G (highVertices G) v) =
        5 * (lowVertices G).card := by
    calc
      _ = ∑ v ∈ lowVertices G,
          (localDegree G (lowVertices G) v + localDegree G (highVertices G) v) := by
        rw [Finset.sum_add_distrib]
        rfl
      _ = ∑ _v ∈ lowVertices G, 5 := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [localDegree_add_of_partition G _ _ hd hu]
        exact (Finset.mem_filter.mp hv).2
      _ = _ := by simp [mul_comm]
  have hhigh' : degreeSum G (highVertices G) +
      (∑ v ∈ highVertices G, localDegree G (lowVertices G) v) =
        5 * (highVertices G).card + 3 := by
    calc
      _ = ∑ v ∈ highVertices G,
          (localDegree G (highVertices G) v + localDegree G (lowVertices G) v) := by
        rw [Finset.sum_add_distrib]
        rfl
      _ = ∑ v ∈ highVertices G, G.degree v := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [Nat.add_comm, localDegree_add_of_partition G _ _ hd hu]
      _ = _ := hhigh
  rw [cross_degree_sum_comm G] at hlow
  omega

end P62
end P62_Part_Bookkeeping

section P62_Part_CriticalSetup


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma critical_low_forest (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5) :
    GallaiForestOn G (lowVertices G) := by
  apply gallaiForestOn_of_connected_induces G (lowVertices G)
  intro T hT hconn
  apply critical_low_connected_gallai G T hconn _ hnc hcrit
  intro v hv
  exact (Finset.mem_filter.mp (hT hv)).2

lemma clique_card_le_five_of_deleted_colorable (B : Finset V) {r : V}
    (hr : r ∉ B) (hclique : G.IsClique (B : Set V))
    (hcolor : (G.induce {u : V | u ≠ r}).Colorable 5) : B.card ≤ 5 := by
  classical
  obtain ⟨c⟩ := hcolor
  have hne (v : (B : Set V)) : v.val ≠ r := fun he => hr (he ▸ v.property)
  let f : ↥(B : Set V) → Fin 5 := fun v => c ⟨v.val, hne v⟩
  have hinj : Function.Injective f := by
    intro v w hfw
    by_contra hvw
    have hvals : v.val ≠ w.val := fun he => hvw (Subtype.ext he)
    have hadj : (G.induce {u : V | u ≠ r}).Adj ⟨v.val, hne v⟩ ⟨w.val, hne w⟩ :=
      hclique v.property w.property hvals
    exact c.valid hadj hfw
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

lemma critical_low_clique_bound
    (hcrit : ∀ r : V, (G.induce {u : V | u ≠ r}).Colorable 5)
    (hhigh : (highVertices G).Nonempty) :
    ∀ B ⊆ lowVertices G, G.IsClique (B : Set V) → B.card ≤ 5 := by
  obtain ⟨r, hr⟩ := hhigh
  intro B hB hclique
  apply clique_card_le_five_of_deleted_colorable G B _ hclique (hcrit r)
  intro hrB
  have hlow : G.degree r = 5 := (Finset.mem_filter.mp (hB hrB)).2
  have hhigh' : 5 < G.degree r := (Finset.mem_filter.mp hr).2
  omega

lemma degreeSum_eq_zero_of_card_one {S : Finset V} (hcard : S.card = 1) :
    degreeSum G S = 0 := by
  obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard
  simp [degreeSum, localDegree, G.loopless]

lemma two_vertices_dichotomy (S : Finset V) (hcard : S.card = 2) :
    (G.IsIndepSet (S : Set V) ∧ degreeSum G S = 0) ∨
      (G.IsClique (S : Set V) ∧ degreeSum G S = 2) := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  by_cases hadj : G.Adj x y
  · right
    have hclique : G.IsClique (({x, y} : Finset V) : Set V) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    refine ⟨hclique, ?_⟩
    rw [degreeSum_clique hclique]
    simp [hxy]
  · left
    have hno : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), ¬ G.Adj a b := by
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact fun h => h.ne rfl
      · exact hadj
      · exact fun h => hadj h.symm
      · exact fun h => h.ne rfl
    refine ⟨?_, ?_⟩
    · apply (G.isIndepSet_iff).mpr
      intro a ha b hb hne
      exact hno a ha b hb
    · unfold degreeSum
      apply Finset.sum_eq_zero
      intro v hv
      unfold localDegree
      have hfilter : ({x, y} : Finset V).filter (G.Adj v) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro w hw
        exact hno v hv w hw
      rw [hfilter, Finset.card_empty]

end P62
end P62_Part_CriticalSetup

section P62_Part_ShapeDefs


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

def BridgeCliquesOn (G : SimpleGraph V) (S : Finset V) (a b : ℕ) : Prop :=
  ∃ A B : Finset V, ∃ x y : V,
    Disjoint A B ∧ A ∪ B = S ∧ A.card = a ∧ B.card = b ∧
      G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧ x ∈ A ∧ y ∈ B ∧
        ∀ u ∈ A, ∀ v ∈ B, (G.Adj u v ↔ u = x ∧ v = y)

def SeparateCliquesOn (G : SimpleGraph V) (S : Finset V) (a b : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.card = a ∧ B.card = b ∧
    G.IsClique (A : Set V) ∧ G.IsClique (B : Set V) ∧ noCross G A B

end P62
end P62_Part_ShapeDefs

section P62_Part_NumericAtoms



namespace P62

abbrev AtomCode := Fin 11

def atomCost (a : AtomCode) : ℕ :=
  if a.val < 4 then a.val + 1 else a.val - 1

def atomWeight (a : AtomCode) : ℕ :=
  if a.val < 4 then (a.val + 1) * (a.val + 2) else 2 * a.val

lemma atomCost_pos : ∀ a : AtomCode, 0 < atomCost a := by decide

lemma atomCost_le_nine : ∀ a : AtomCode, atomCost a ≤ 9 := by decide

lemma atomWeight_le_five_mul_cost :
    ∀ a : AtomCode, atomWeight a ≤ 5 * atomCost a := by decide

lemma length_le_atomCost_sum (xs : List AtomCode) :
    xs.length ≤ (xs.map atomCost).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have ha := atomCost_pos a
    omega

lemma atomWeight_sum_le_five_mul_cost_sum (xs : List AtomCode) :
    (xs.map atomWeight).sum ≤ 5 * (xs.map atomCost).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := atomWeight_le_five_mul_cost a
    omega

def packs : ℕ → ℕ → ℕ → List (List AtomCode)
  | 0, cost, weight => if cost = 0 ∧ weight = 0 then [[]] else []
  | fuel + 1, cost, weight =>
      (if cost = 0 ∧ weight = 0 then [[]] else []) ++
        (List.finRange 11).flatMap (fun a =>
          if atomCost a ≤ cost ∧ atomWeight a ≤ weight then
            (packs fuel (cost - atomCost a) (weight - atomWeight a)).map (List.cons a)
          else [])

lemma mem_packs_of_sums {fuel cost weight : ℕ} {xs : List AtomCode}
    (hlen : xs.length ≤ fuel) (hcost : (xs.map atomCost).sum = cost)
    (hweight : (xs.map atomWeight).sum = weight) :
    xs ∈ packs fuel cost weight := by
  induction fuel generalizing xs cost weight with
  | zero =>
    have hxs : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp only [List.map_nil, List.sum_nil] at hcost hweight
    subst cost
    subst weight
    simp [packs]
  | succ fuel ih =>
    cases xs with
    | nil =>
      simp only [List.map_nil, List.sum_nil] at hcost hweight
      subst cost
      subst weight
      simp [packs]
    | cons a xs =>
      simp only [List.length_cons] at hlen
      simp only [List.map_cons, List.sum_cons] at hcost hweight
      have hca : atomCost a ≤ cost := by omega
      have hwa : atomWeight a ≤ weight := by omega
      have hcm : (xs.map atomCost).sum = cost - atomCost a := by omega
      have hwm : (xs.map atomWeight).sum = weight - atomWeight a := by omega
      have hm := ih (xs := xs) (cost := cost - atomCost a)
        (weight := weight - atomWeight a) (by omega) hcm hwm
      apply List.mem_append_right _
      apply List.mem_flatMap.mpr
      refine ⟨a, List.mem_finRange a, ?_⟩
      simp only [if_pos (And.intro hca hwa)]
      exact List.mem_map.mpr ⟨xs, hm, rfl⟩

lemma atom_list_mem_packs (xs : List AtomCode) :
    xs ∈ packs (xs.map atomCost).sum (xs.map atomCost).sum (xs.map atomWeight).sum :=
  mem_packs_of_sums (length_le_atomCost_sum xs) rfl rfl

lemma packs_9_9_42 :
    packs 9 9 42 = [[0, 3, 3], [3, 0, 3], [3, 3, 0]] := by decide

lemma packs_8_8_34 :
    packs 8 8 34 = [[0, 2, 3], [0, 3, 2], [2, 0, 3],
      [2, 3, 0], [3, 0, 2], [3, 2, 0]] := by decide

lemma packs_8_8_32 :
    packs 8 8 32 = [[1, 1, 3], [1, 3, 1], [3, 1, 1]] := by decide

lemma packs_7_7_28 :
    packs 7 7 28 = [[0, 1, 3], [0, 3, 1], [1, 0, 3],
      [1, 3, 0], [3, 0, 1], [3, 1, 0], [3, 4], [4, 3]] := by decide

lemma packs_cost3_large :
    ∀ weight : Fin 51, 10 ≤ weight.val →
      ∀ xs ∈ packs 3 3 weight.val, xs = [2] := by decide

lemma packs_cost4_large :
    ∀ weight : Fin 51, 16 ≤ weight.val →
      ∀ xs ∈ packs 4 4 weight.val, xs = [3] := by decide

lemma packs_cost3_weight_bound :
    ∀ weight : Fin 51, ∀ xs ∈ packs 3 3 weight.val, weight.val ≤ 12 := by decide

lemma atomWeight_sum_le_twelve_of_cost3 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 3) : (xs.map atomWeight).sum ≤ 12 := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost3_weight_bound ⟨(xs.map atomWeight).sum, hwlt⟩ xs hm

lemma atom_profile_cost3 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 3) (hweight : 10 ≤ (xs.map atomWeight).sum) :
    xs = [2] := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost3_large ⟨(xs.map atomWeight).sum, hwlt⟩ hweight xs hm

lemma atom_profile_cost4 {xs : List AtomCode}
    (hcost : (xs.map atomCost).sum = 4) (hweight : 16 ≤ (xs.map atomWeight).sum) :
    xs = [3] := by
  have hwle := atomWeight_sum_le_five_mul_cost_sum xs
  have hwlt : (xs.map atomWeight).sum < 51 := by omega
  have hm := atom_list_mem_packs xs
  rw [hcost] at hm
  exact packs_cost4_large ⟨(xs.map atomWeight).sum, hwlt⟩ hweight xs hm

end P62
end P62_Part_NumericAtoms

section P62_Part_GraphAtoms


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

def CodeDescribes (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) (c : AtomCode) : Prop :=
  match c.val with
  | 0 => B.card = 2 ∧ G.IsClique (B : Set V)
  | 1 => B.card = 3 ∧ G.IsClique (B : Set V)
  | 2 => B.card = 4 ∧ G.IsClique (B : Set V)
  | 3 => B.card = 5 ∧ G.IsClique (B : Set V)
  | r => B.card = r ∧ ∀ v ∈ B, localDegree G B v = 2

noncomputable def blockCode (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : Finset V) : AtomCode := by
  classical
  exact ⟨(if G.IsClique (B : Set V) then B.card - 2 else B.card) % 11,
    Nat.mod_lt _ (by decide)⟩

lemma blockCode_describes {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} (h : GallaiAtom G B) (hcard : B.card ≤ 10)
    (hclique : G.IsClique (B : Set V) → B.card ≤ 5) :
    CodeDescribes G B (blockCode G B) := by
  classical
  by_cases hc : G.IsClique (B : Set V)
  · have hlo := h.1
    have hhi := hclique hc
    have hcases : B.card = 2 ∨ B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hcases with he | he | he | he <;>
      simp [CodeDescribes, blockCode, hc, he]
  · obtain ⟨hthree, hd⟩ := h.2.resolve_left hc
    have hfour : 4 ≤ B.card := by
      by_contra hn
      have he : B.card = 3 := by omega
      exact hc (clique_of_regular_three he hd)
    have hcases : B.card = 4 ∨ B.card = 5 ∨ B.card = 6 ∨ B.card = 7 ∨
        B.card = 8 ∨ B.card = 9 ∨ B.card = 10 := by omega
    rcases hcases with he | he | he | he | he | he | he <;>
      simp [CodeDescribes, blockCode, hc, he] <;> exact hd

lemma CodeDescribes.cost {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) :
    atomCost c = B.card - 1 := by
  fin_cases c <;> simp [CodeDescribes] at h <;> simp [atomCost, h.1]

lemma CodeDescribes.weight {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) :
    atomWeight c = degreeSum G B := by
  fin_cases c <;> simp [CodeDescribes] at h
  all_goals first
    | simpa [atomWeight, h.1] using (degreeSum_clique h.2).symm
    | simpa [atomWeight, h.1] using (degreeSum_regular h.2).symm

lemma CodeDescribes.clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {B : Finset V} {c : AtomCode} (h : CodeDescribes G B c) (hc : c.val < 4) :
    B.card = c.val + 2 ∧ G.IsClique (B : Set V) := by
  fin_cases c <;> simp_all [CodeDescribes]

lemma AtomCover.block_described {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card ≤ 10)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    {B : Finset V} (hB : B ∈ h.blocks) : CodeDescribes G B (blockCode G B) :=
  blockCode_describes (h.atomic B hB)
    ((card_le_card (h.contained B hB)).trans hcard) (hclique B (h.contained B hB))

lemma AtomCover.code_sums {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card ≤ 10)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5) :
    ((h.blocks.map (blockCode G)).map atomCost).sum = S.card - 1 ∧
      ((h.blocks.map (blockCode G)).map atomWeight).sum = degreeSum G S := by
  have hdesc (B : Finset V) (hB : B ∈ h.blocks) : CodeDescribes G B (blockCode G B) :=
    blockCode_describes (h.atomic B hB)
      ((card_le_card (h.contained B hB)).trans hcard) (hclique B (h.contained B hB))
  constructor
  · calc
      _ = (h.blocks.map (fun B => B.card - 1)).sum := by
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro B hB
        exact (hdesc B hB).cost
      _ = _ := h.cost_sum
  · calc
      _ = (h.blocks.map (degreeSum G)).sum := by
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro B hB
        exact (hdesc B hB).weight
      _ = _ := h.degreeSum_eq.symm

end P62
end P62_Part_GraphAtoms

section P62_Part_ForestAtoms


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

lemma noCross_symm {G : SimpleGraph V} {S T : Finset V} (h : noCross G S T) :
    noCross G T S := by
  intro v hv u hu hadj
  exact h u hu v hv hadj.symm

lemma localDegree_union_of_noCross_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : noCross G S T) {v : V} (hv : v ∈ S) :
    localDegree G (S ∪ T) v = localDegree G S v := by
  have ht : T.filter (G.Adj v) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro w hw
    exact h v hv w hw
  simp only [localDegree, filter_union, ht, union_empty]

lemma localDegree_union_of_noCross_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (h : noCross G S T) {v : V} (hv : v ∈ T) :
    localDegree G (S ∪ T) v = localDegree G T v := by
  rw [union_comm]
  exact localDegree_union_of_noCross_left (noCross_symm h) hv

lemma degreeSum_disjoint_union {G : SimpleGraph V} [DecidableRel G.Adj]
    {S T : Finset V} (hd : Disjoint S T) (hc : noCross G S T) :
    degreeSum G (S ∪ T) = degreeSum G S + degreeSum G T := by
  unfold degreeSum
  rw [sum_union hd]
  congr 1
  · apply sum_congr rfl
    intro v hv
    exact localDegree_union_of_noCross_left hc hv
  · apply sum_congr rfl
    intro v hv
    exact localDegree_union_of_noCross_right hc hv

lemma GallaiTreeOn.connected {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiTreeOn G S) : (G.induce (S : Set V)).Connected := by
  induction h with
  | singleton v =>
      letI : Nonempty (↑({v} : Finset V) : Set V) := ⟨⟨v, mem_singleton_self v⟩⟩
      letI : Subsingleton (↑({v} : Finset V) : Set V) :=
        ⟨fun x y => Subtype.ext ((mem_singleton.mp x.property).trans
          (mem_singleton.mp y.property).symm)⟩
      exact Connected.of_subsingleton
  | clique S hcard hclique =>
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
      letI : Nonempty (S : Set V) := ⟨⟨v, hv⟩⟩
      rw [(G.isClique_iff_induce_eq).mp hclique]
      exact connected_top
  | regular S hcard hconn hdegree => exact hconn
  | glue S T r hS hT hcardS hcardT hinter hcross ihS ihT =>
      have hr : r ∈ S ∩ T := by rw [hinter]; exact mem_singleton_self r
      obtain ⟨hrS, hrT⟩ := mem_inter.mp hr
      rw [connected_iff_exists_forall_reachable]
      refine ⟨⟨r, mem_union_left T hrS⟩, ?_⟩
      intro v
      rcases mem_union.mp v.property with hvS | hvT
      · let emb := G.induceHomOfLE
          (show (S : Set V) ⊆ (↑(S ∪ T) : Set V) from fun x hx => mem_union_left T hx)
        exact (ihS ⟨r, hrS⟩ ⟨v.val, hvS⟩).map emb.toHom
      · let emb := G.induceHomOfLE
          (show (T : Set V) ⊆ (↑(S ∪ T) : Set V) from fun x hx => mem_union_right S hx)
        exact (ihT ⟨r, hrT⟩ ⟨v.val, hvT⟩).map emb.toHom

structure ForestCover (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) where
  components : List (Finset V)
  contained : ∀ C ∈ components, C ⊆ S
  trees : ∀ C ∈ components, GallaiTreeOn G C
  separated : components.Pairwise (fun C D => Disjoint C D ∧ noCross G C D)
  card_sum : (components.map Finset.card).sum = S.card
  degree_sum : (components.map (degreeSum G)).sum = degreeSum G S
  local_eq : ∀ C ∈ components, ∀ v ∈ C, localDegree G C v = localDegree G S v
  vertex_cover : ∀ v ∈ S, ∃ C ∈ components, v ∈ C

lemma GallaiForestOn.forestCover {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : GallaiForestOn G S) : Nonempty (ForestCover G S) := by
  induction h with
  | empty =>
      refine ⟨⟨[], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> simp [degreeSum]
  | tree S htree =>
      refine ⟨⟨[S], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        have heq : C = S := by simpa using hC
        subst C
        exact subset_rfl
      · intro C hC
        have heq : C = S := by simpa using hC
        subst C
        exact htree
      · simp
      · simp
      · simp
      · intro C hC v hv
        have heq : C = S := by simpa using hC
        subst C
        rfl
      · intro v hv
        exact ⟨S, by simp, hv⟩
  | union S T hS hT hd hc ihS ihT =>
      obtain ⟨A⟩ := ihS
      obtain ⟨B⟩ := ihT
      refine ⟨⟨A.components ++ B.components, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro C hC
        rcases List.mem_append.mp hC with ha | hb
        · exact (A.contained C ha).trans subset_union_left
        · exact (B.contained C hb).trans subset_union_right
      · intro C hC
        rcases List.mem_append.mp hC with ha | hb
        · exact A.trees C ha
        · exact B.trees C hb
      · rw [List.pairwise_append]
        refine ⟨A.separated, B.separated, ?_⟩
        intro C hC D hD
        have hCS := A.contained C hC
        have hDT := B.contained D hD
        refine ⟨Disjoint.mono hCS hDT hd, ?_⟩
        intro u hu v hv hadj
        exact hc u (hCS hu) v (hDT hv) hadj
      · rw [List.map_append, List.sum_append, A.card_sum, B.card_sum,
          card_union_of_disjoint hd]
      · rw [List.map_append, List.sum_append, A.degree_sum, B.degree_sum,
          degreeSum_disjoint_union hd hc]
      · intro C hC v hv
        rcases List.mem_append.mp hC with ha | hb
        · exact (A.local_eq C ha v hv).trans
            (localDegree_union_of_noCross_left hc (A.contained C ha hv)).symm
        · exact (B.local_eq C hb v hv).trans
            (localDegree_union_of_noCross_right hc (B.contained C hb hv)).symm
      · intro v hv
        rcases mem_union.mp hv with hvS | hvT
        · obtain ⟨C, hC, hvC⟩ := A.vertex_cover v hvS
          exact ⟨C, List.mem_append.mpr (Or.inl hC), hvC⟩
        · obtain ⟨C, hC, hvC⟩ := B.vertex_cover v hvT
          exact ⟨C, List.mem_append.mpr (Or.inr hC), hvC⟩

lemma ForestCover.component_card_lower {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : ForestCover G S) {d : ℕ}
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) {C : Finset V}
    (hC : C ∈ h.components) : d + 1 ≤ C.card := by
  obtain ⟨v, hv⟩ := (h.trees C hC).nonempty
  have hlo := hmin v (h.contained C hC hv)
  rw [← h.local_eq C hC v hv] at hlo
  have hhi := localDegree_le_card_sub_one (G := G) hv
  have hpos : 0 < C.card := card_pos.mpr ⟨v, hv⟩
  omega

lemma ForestCover.component_card_sum_lower {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : ForestCover G S) {d : ℕ}
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) :
    h.components.length * (d + 1) ≤ S.card := by
  rw [← h.card_sum]
  have haux (cs : List (Finset V)) (hc : ∀ C ∈ cs, d + 1 ≤ C.card) :
      cs.length * (d + 1) ≤ (cs.map Finset.card).sum := by
    induction cs with
    | nil => simp
    | cons C cs ih =>
        have hC := hc C (List.mem_cons_self)
        have hcs : ∀ D ∈ cs, d + 1 ≤ D.card := fun D hD => hc D (List.mem_cons_of_mem _ hD)
        have hit := ih hcs
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.add_mul]
        omega
  exact haux h.components (fun C hC => h.component_card_lower hmin hC)

end P62
end P62_Part_ForestAtoms

section P62_Part_Shapes


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

lemma exists_cross_edge_of_connected {G : SimpleGraph V}
    {S A B : Finset V} (hconn : (G.induce (S : Set V)).Connected)
    (hu : A ∪ B = S) (hd : Disjoint A B) (ha : A.Nonempty) (hb : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, G.Adj x y := by
  classical
  by_contra hn
  have hc : noCross G A B := by
    intro x hx y hy hadj
    exact hn ⟨x, hx, y, hy, hadj⟩
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have haS : a ∈ S := hu ▸ mem_union_left B ha
  have hbS : b ∈ S := hu ▸ mem_union_right A hb
  have stay : ∀ {u v : (S : Set V)}, (G.induce (S : Set V)).Walk u v →
      u.val ∈ A → v.val ∈ A := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v hadj p ih =>
        intro huA
        apply ih
        by_cases hwA : w.val ∈ A
        · exact hwA
        · have hwU : w.val ∈ A ∪ B := hu.symm ▸ w.property
          have hwB : w.val ∈ B := (mem_union.mp hwU).resolve_left hwA
          exact False.elim (hc u.val huA w.val hwB hadj)
  obtain ⟨p⟩ := hconn ⟨a, haS⟩ ⟨b, hbS⟩
  exact Finset.disjoint_left.mp hd (stay p ha) hb

lemma AtomCover.local_sum_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B C : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B, C])
    {v : V} (hv : v ∈ S) :
    localDegree G S v = localTerm G v A + localTerm G v B + localTerm G v C := by
  have hh := (hp.map (localTerm G v)).sum_eq
  rw [h.local_sum v hv] at hh
  simpa [Nat.add_assoc] using hh

lemma AtomCover.local_sum_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B])
    {v : V} (hv : v ∈ S) :
    localDegree G S v = localTerm G v A + localTerm G v B := by
  have hh := (hp.map (localTerm G v)).sum_eq
  rw [h.local_sum v hv] at hh
  simpa using hh

lemma AtomCover.bridge_of_three_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B E : Finset V} (h : AtomCover G S) (hp : h.blocks.Perm [A, B, E])
    (hconn : (G.induce (S : Set V)).Connected)
    (hA : G.IsClique (A : Set V)) (hB : G.IsClique (B : Set V))
    (hE : E.card = 2) (hAs : 2 ≤ A.card) (hBs : 2 ≤ B.card)
    (hcard : A.card + B.card = S.card)
    (hlarge : 5 < (A.card - 1) + (B.card - 1))
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) :
    BridgeCliquesOn G S A.card B.card := by
  have hAm : A ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hBm : B ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hEm : E ∈ h.blocks := hp.mem_iff.mpr (by simp)
  have hAS := h.contained A hAm
  have hBS := h.contained B hBm
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h.local_sum_three hp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hA hvA
    have hb := localDegree_eq_card_sub_one_of_clique hB hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hu : A ∪ B = S := by
    apply eq_of_subset_of_card_le (union_subset hAS hBS)
    rw [card_union_of_disjoint hd, hcard]
  obtain ⟨x, hxA, y, hyB, hxy⟩ := exists_cross_edge_of_connected hconn hu hd
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
  have cross_in_E : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u ∈ E ∧ v ∈ E := by
    intro u huA v hvB hadj
    obtain ⟨C, hC, huC, hvC⟩ := h.edge_cover u (hAS huA) v (hBS hvB) hadj
    have hcases : C = A ∨ C = B ∨ C = E := by simpa using hp.mem_iff.mp hC
    rcases hcases with rfl | rfl | rfl
    · exact False.elim (Finset.disjoint_left.mp hd hvC hvB)
    · exact False.elim (Finset.disjoint_left.mp hd huA huC)
    · exact ⟨huC, hvC⟩
  obtain ⟨hxE, hyE⟩ := cross_in_E x hxA y hyB hxy
  have hpair : ({x, y} : Finset V) ⊆ E := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxE
    · exact hyE
  have heq : E = {x, y} := by
    symm
    apply eq_of_subset_of_card_le hpair
    simp [hE, hxy.ne]
  refine ⟨A, B, x, y, hd, hu, rfl, rfl, hA, hB, hxA, hyB, ?_⟩
  intro u huA v hvB
  constructor
  · intro hadj
    obtain ⟨huE, hvE⟩ := cross_in_E u huA v hvB hadj
    have hue : u = x ∨ u = y := by simpa [heq] using huE
    have hve : v = x ∨ v = y := by simpa [heq] using hvE
    have huy : u ≠ y := by
      intro he
      exact Finset.disjoint_left.mp hd (he ▸ huA) hyB
    have hvx : v ≠ x := by
      intro he
      exact Finset.disjoint_left.mp hd hxA (he ▸ hvB)
    exact ⟨hue.resolve_right huy, hve.resolve_left hvx⟩
  · rintro ⟨rfl, rfl⟩
    exact hxy

lemma AtomCover.reorder_codes {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {cs : List AtomCode}
    (hp : (h.blocks.map (blockCode G)).Perm cs) :
    ∃ h' : AtomCover G S, h'.blocks.map (blockCode G) = cs := by
  have hr : Relation.Comp (fun a b => a = List.map (blockCode G) b) List.Perm
      cs h.blocks := by
    rw [List.eq_map_comp_perm]
    exact hp.symm
  obtain ⟨bs, hmap, hperm⟩ := hr
  exact ⟨h.reorder hperm.symm, hmap.symm⟩

lemma map_eq_three {α β : Type*} {f : α → β} {xs : List α} {a b c : β}
    (h : xs.map f = [a, b, c]) :
    ∃ x y z, xs = [x, y, z] ∧ f x = a ∧ f y = b ∧ f z = c := by
  have hlen : xs.length = 3 := by
    have hh := congrArg List.length h
    simpa using hh
  obtain ⟨x, y, z, heq⟩ := List.length_eq_three.mp hlen
  subst xs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨x, y, z, rfl, h.1, h.2.1, h.2.2⟩

lemma map_eq_two {α β : Type*} {f : α → β} {xs : List α} {a b : β}
    (h : xs.map f = [a, b]) :
    ∃ x y, xs = [x, y] ∧ f x = a ∧ f y = b := by
  have hlen : xs.length = 2 := by
    have hh := congrArg List.length h
    simpa using hh
  obtain ⟨x, y, heq⟩ := List.length_eq_two.mp hlen
  subst xs
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨x, y, rfl, h.1, h.2⟩

lemma AtomCover.bridge_of_code_profile {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {c : AtomCode}
    (hc0 : 0 < c.val) (hc4 : c.val < 4) (hcard : S.card = 7 + c.val)
    (hconn : (G.induce (S : Set V)).Connected)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, c, 0]) :
    BridgeCliquesOn G S 5 (c.val + 2) := by
  have hbound : S.card ≤ 10 := by omega
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, E, hlist, hAc, hBc, hEc⟩ := map_eq_three hmap
  have hAd := h'.block_described hbound hclique (B := A) (by rw [hlist]; simp)
  have hBd := h'.block_described hbound hclique (B := B) (by rw [hlist]; simp)
  have hEd := h'.block_described hbound hclique (B := E) (by rw [hlist]; simp)
  rw [hAc] at hAd
  rw [hBc] at hBd
  rw [hEc] at hEd
  obtain ⟨hAcard, hAclique⟩ := hAd.clique (by decide)
  obtain ⟨hBcard, hBclique⟩ := hBd.clique hc4
  obtain ⟨hEcard, hEclique⟩ := hEd.clique (by decide)
  have hA5 : A.card = 5 := by simpa using hAcard
  have hE2 : E.card = 2 := by simpa using hEcard
  have hpp : h'.blocks.Perm [A, B, E] := by rw [hlist]
  have hh := h'.bridge_of_three_cliques hpp hconn hAclique hBclique hE2
    (by omega) (by omega) (by omega) (by omega) hmax
  simpa only [hA5, hBcard] using hh

lemma AtomCover.not_code_profile_five_four {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) (hcard : S.card = 8)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, 4]) : False := by
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, hlist, hAc, hBc⟩ := map_eq_two hmap
  have hAm : A ∈ h'.blocks := by rw [hlist]; simp
  have hBm : B ∈ h'.blocks := by rw [hlist]; simp
  have hAd := h'.block_described (by omega) hclique hAm
  have hBd := h'.block_described (by omega) hclique hBm
  rw [hAc] at hAd
  rw [hBc] at hBd
  change A.card = 5 ∧ G.IsClique (A : Set V) at hAd
  change B.card = 4 ∧ ∀ v ∈ B, localDegree G B v = 2 at hBd
  have hAS := h'.contained A hAm
  have hBS := h'.contained B hBm
  have hpp : h'.blocks.Perm [A, B] := by rw [hlist]
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h'.local_sum_two hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hb := hBd.2 v hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hc := card_le_card (union_subset hAS hBS)
  rw [card_union_of_disjoint hd, hAd.1, hBd.1, hcard] at hc
  omega

lemma AtomCover.not_connected_profile_five_three_three {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (h : AtomCover G S) (hcard : S.card = 9)
    (hconn : (G.induce (S : Set V)).Connected)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5)
    (hp : (h.blocks.map (blockCode G)).Perm [3, 1, 1]) : False := by
  obtain ⟨h', hmap⟩ := h.reorder_codes hp
  obtain ⟨A, B, C, hlist, hAc, hBc, hCc⟩ := map_eq_three hmap
  have hAm : A ∈ h'.blocks := by rw [hlist]; simp
  have hBm : B ∈ h'.blocks := by rw [hlist]; simp
  have hCm : C ∈ h'.blocks := by rw [hlist]; simp
  have hAd := h'.block_described (by omega) hclique hAm
  have hBd := h'.block_described (by omega) hclique hBm
  have hCd := h'.block_described (by omega) hclique hCm
  rw [hAc] at hAd
  rw [hBc] at hBd
  rw [hCc] at hCd
  change A.card = 5 ∧ G.IsClique (A : Set V) at hAd
  change B.card = 3 ∧ G.IsClique (B : Set V) at hBd
  change C.card = 3 ∧ G.IsClique (C : Set V) at hCd
  have hAS := h'.contained A hAm
  have hBS := h'.contained B hBm
  have hCS := h'.contained C hCm
  have hpp : h'.blocks.Perm [A, B, C] := by rw [hlist]
  have hdAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have hvS := hAS hvA
    have hh := h'.local_sum_three hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hb := localDegree_eq_card_sub_one_of_clique hBd.2 hvB
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvB] at hh
    omega
  have hdAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro v hvA hvC
    have hvS := hAS hvA
    have hh := h'.local_sum_three hpp hvS
    have ha := localDegree_eq_card_sub_one_of_clique hAd.2 hvA
    have hc := localDegree_eq_card_sub_one_of_clique hCd.2 hvC
    have hm := hmax v hvS
    simp only [localTerm, if_pos hvA, if_pos hvC] at hh
    omega
  have hu : A ∪ (B ∪ C) = S := by
    apply Subset.antisymm (union_subset hAS (union_subset hBS hCS))
    intro v hv
    obtain ⟨D, hD, hvD⟩ := h'.vertex_cover (by omega) v hv
    rw [hlist] at hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl
    · exact mem_union_left _ hvD
    · exact mem_union_right _ (mem_union_left _ hvD)
    · exact mem_union_right _ (mem_union_right _ hvD)
  have hd : Disjoint A (B ∪ C) := disjoint_union_right.mpr ⟨hdAB, hdAC⟩
  have hc : noCross G A (B ∪ C) := by
    intro u huA v hvBC hadj
    have huS := hAS huA
    have hvS := union_subset hBS hCS hvBC
    obtain ⟨D, hD, huD, hvD⟩ := h'.edge_cover u huS v hvS hadj
    rw [hlist] at hD
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
    rcases hD with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hd hvD hvBC
    · exact Finset.disjoint_left.mp hdAB huA huD
    · exact Finset.disjoint_left.mp hdAC huA huD
  obtain ⟨u, huA, v, hvBC, hadj⟩ := exists_cross_edge_of_connected hconn hu hd
    (card_pos.mp (by omega)) ((card_pos.mp (by omega : 0 < B.card)).mono subset_union_left)
  exact hc u huA v hvBC hadj

lemma tree_ten_degree42_bridge55 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 10)
    (hsum : degreeSum G S = 42)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 5 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 10 - 1 = 9 by decide, packs_9_9_42] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 3, 3] ∨
      h.blocks.map (blockCode G) = [3, 0, 3] ∨
      h.blocks.map (blockCode G) = [3, 3, 0] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 3, 0] := by
    rcases hcases with he | he | he <;> rw [he] <;> decide
  exact h.bridge_of_code_profile (c := 3) (by decide) (by decide)
    (by simpa using hcard) htree.connected hclique hmax hp

lemma tree_nine_degree34_bridge54 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 34)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 4 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 9 - 1 = 8 by decide, packs_8_8_34] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 2, 3] ∨
      h.blocks.map (blockCode G) = [0, 3, 2] ∨
      h.blocks.map (blockCode G) = [2, 0, 3] ∨
      h.blocks.map (blockCode G) = [2, 3, 0] ∨
      h.blocks.map (blockCode G) = [3, 0, 2] ∨
      h.blocks.map (blockCode G) = [3, 2, 0] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 2, 0] := by
    rcases hcases with he | he | he | he | he | he <;> rw [he] <;> decide
  exact h.bridge_of_code_profile (c := 2) (by decide) (by decide)
    (by simpa using hcard) htree.connected hclique hmax hp

lemma not_tree_nine_degree32 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 32)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : False := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 9 - 1 = 8 by decide, packs_8_8_32] at hm
  have hcases : h.blocks.map (blockCode G) = [1, 1, 3] ∨
      h.blocks.map (blockCode G) = [1, 3, 1] ∨
      h.blocks.map (blockCode G) = [3, 1, 1] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 1, 1] := by
    rcases hcases with he | he | he <;> rw [he] <;> decide
  exact h.not_connected_profile_five_three_three hcard htree.connected hclique hmax hp

lemma tree_eight_degree28_bridge53 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 8)
    (hsum : degreeSum G S = 28)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 3 := by
  obtain ⟨h⟩ := htree.atomCover
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hm := atom_list_mem_packs (h.blocks.map (blockCode G))
  rw [hcost, hweight, hcard, hsum] at hm
  rw [show 8 - 1 = 7 by decide, packs_7_7_28] at hm
  have hcases : h.blocks.map (blockCode G) = [0, 1, 3] ∨
      h.blocks.map (blockCode G) = [0, 3, 1] ∨
      h.blocks.map (blockCode G) = [1, 0, 3] ∨
      h.blocks.map (blockCode G) = [1, 3, 0] ∨
      h.blocks.map (blockCode G) = [3, 0, 1] ∨
      h.blocks.map (blockCode G) = [3, 1, 0] ∨
      h.blocks.map (blockCode G) = [3, 4] ∨
      h.blocks.map (blockCode G) = [4, 3] := by simpa using hm
  have hp : (h.blocks.map (blockCode G)).Perm [3, 1, 0] ∨
      (h.blocks.map (blockCode G)).Perm [3, 4] := by
    rcases hcases with he | he | he | he | he | he | he | he
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inl (by rw [he] <;> decide)
    · exact Or.inr (by rw [he] <;> decide)
    · exact Or.inr (by rw [he] <;> decide)
  rcases hp with hp | hp
  · exact h.bridge_of_code_profile (c := 1) (by decide) (by decide)
      (by simpa using hcard) htree.connected hclique hmax hp
  · exact False.elim (h.not_code_profile_five_four hcard hclique hmax hp)

end P62
end P62_Part_Shapes

section P62_Part_ForestShapes


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]

lemma degreeSum_le_card_mul {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) :
    degreeSum G S ≤ S.card * (S.card - 1) := by
  unfold degreeSum
  calc
    _ ≤ ∑ _v ∈ S, (S.card - 1) := by
      apply sum_le_sum
      intro v hv
      exact localDegree_le_card_sub_one hv
    _ = _ := by simp [mul_comm]

lemma clique_of_min_local_degree {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hmin : ∀ v ∈ S, S.card - 1 ≤ localDegree G S v) :
    G.IsClique (S : Set V) := by
  apply clique_of_localDegree_eq_card_sub_one
  intro v hv
  exact Nat.le_antisymm (localDegree_le_card_sub_one hv) (hmin v hv)

lemma AtomCover.clique_of_single_code {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (h : AtomCover G S) {c : AtomCode}
    (hcardlo : 2 ≤ S.card) (hcardhi : S.card ≤ 10) (hc : c.val < 4)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmap : h.blocks.map (blockCode G) = [c]) : G.IsClique (S : Set V) := by
  obtain ⟨B, hlist, hcode⟩ := List.map_eq_singleton_iff.mp hmap
  have hBm : B ∈ h.blocks := by rw [hlist]; simp
  have hBS := h.contained B hBm
  have hSB : S ⊆ B := by
    intro v hv
    obtain ⟨C, hC, hvC⟩ := h.vertex_cover hcardlo v hv
    have hCB : C = B := by simpa [hlist] using hC
    exact hCB ▸ hvC
  have heq : B = S := Subset.antisymm hBS hSB
  have hd := h.block_described hcardhi hclique hBm
  rw [hcode] at hd
  exact heq ▸ (hd.clique hc).2

lemma tree_four_dense_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 4)
    (hsum : 10 ≤ degreeSum G S) : G.IsClique (S : Set V) := by
  obtain ⟨h⟩ := htree.atomCover
  have hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 := by
    intro B hBS hc
    have hh := card_le_card hBS
    omega
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hcost3 : ((h.blocks.map (blockCode G)).map atomCost).sum = 3 := by
    simpa only [hcard] using hcost
  have hm := atom_profile_cost3 hcost3 (by omega)
  exact h.clique_of_single_code (by omega) (by omega) (by decide) hclique hm

lemma tree_five_dense_clique {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (htree : GallaiTreeOn G S) (hcard : S.card = 5)
    (hsum : 16 ≤ degreeSum G S) : G.IsClique (S : Set V) := by
  obtain ⟨h⟩ := htree.atomCover
  have hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 := by
    intro B hBS hc
    have hh := card_le_card hBS
    omega
  obtain ⟨hcost, hweight⟩ := h.code_sums (by omega) hclique
  have hcost4 : ((h.blocks.map (blockCode G)).map atomCost).sum = 4 := by
    simpa only [hcard] using hcost
  have hm := atom_profile_cost4 hcost4 (by omega)
  exact h.clique_of_single_code (by omega) (by omega) (by decide) hclique hm

def SeparateTreesOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (d : ℕ) : Prop :=
  ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧
    GallaiTreeOn G A ∧ GallaiTreeOn G B ∧ noCross G A B ∧
      d + 1 ≤ A.card ∧ d + 1 ≤ B.card

lemma forest_one_or_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) {d : ℕ}
    (hpos : 0 < S.card) (hmin : ∀ v ∈ S, d ≤ localDegree G S v)
    (hthree : S.card < 3 * (d + 1)) : GallaiTreeOn G S ∨ SeparateTreesOn G S d := by
  obtain ⟨h⟩ := hforest.forestCover
  have hlenpos : 0 < h.components.length := by
    by_contra hn
    have hl : h.components = [] := List.length_eq_zero_iff.mp (by omega)
    have hh := h.card_sum
    simp only [hl, List.map_nil, List.sum_nil] at hh
    omega
  have hlenle : h.components.length ≤ 2 := by
    have hh := h.component_card_sum_lower hmin
    by_contra hn
    have h3 : 3 ≤ h.components.length := by omega
    have hm := Nat.mul_le_mul_right (d + 1) h3
    omega
  have hlens : h.components.length = 1 ∨ h.components.length = 2 := by omega
  rcases hlens with hlen | hlen
  · obtain ⟨A, hlist⟩ := List.length_eq_one_iff.mp hlen
    have hAm : A ∈ h.components := by rw [hlist]; simp
    have hAS := h.contained A hAm
    have hcards : A.card = S.card := by simpa [hlist] using h.card_sum
    have heq : A = S := eq_of_subset_of_card_le hAS hcards.ge
    exact Or.inl (heq ▸ h.trees A hAm)
  · obtain ⟨A, B, hlist⟩ := List.length_eq_two.mp hlen
    have hAm : A ∈ h.components := by rw [hlist]; simp
    have hBm : B ∈ h.components := by rw [hlist]; simp
    have hAS := h.contained A hAm
    have hBS := h.contained B hBm
    have hsep : Disjoint A B ∧ noCross G A B := by simpa [hlist] using h.separated
    have hu : A ∪ B = S := by
      apply Subset.antisymm (union_subset hAS hBS)
      intro v hv
      obtain ⟨C, hC, hvC⟩ := h.vertex_cover v hv
      have hcases : C = A ∨ C = B := by simpa [hlist] using hC
      rcases hcases with rfl | rfl
      · exact mem_union_left _ hvC
      · exact mem_union_right _ hvC
    exact Or.inr ⟨A, B, hsep.1, hu, h.trees A hAm, h.trees B hBm, hsep.2,
      h.component_card_lower hmin hAm, h.component_card_lower hmin hBm⟩

lemma min_local_degree_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {d : ℕ} (hu : A ∪ B = S) (hc : noCross G A B)
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) : ∀ v ∈ A, d ≤ localDegree G A v := by
  intro v hv
  have hvS : v ∈ S := hu ▸ mem_union_left B hv
  have hh := hmin v hvS
  rw [← hu, localDegree_union_of_noCross_left hc hv] at hh
  exact hh

lemma min_local_degree_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} {d : ℕ} (hu : A ∪ B = S) (hc : noCross G A B)
    (hmin : ∀ v ∈ S, d ≤ localDegree G S v) : ∀ v ∈ B, d ≤ localDegree G B v := by
  intro v hv
  have hvS : v ∈ S := hu ▸ mem_union_right A hv
  have hh := hmin v hvS
  rw [← hu, localDegree_union_of_noCross_right hc hv] at hh
  exact hh

lemma forest_ten_degree42_bridge55 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 10)
    (hsum : degreeSum G S = 42) (hmin : ∀ v ∈ S, 4 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 5 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact tree_ten_degree42_bridge55 ht hcard hsum hclique hmax
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hA5 : A.card = 5 := by omega
    have hB5 : B.card = 5 := by omega
    have hA := clique_of_min_local_degree (S := A)
      (by simpa only [hA5] using min_local_degree_left hu hc hmin)
    have hB := clique_of_min_local_degree (S := B)
      (by simpa only [hB5] using min_local_degree_right hu hc hmin)
    have hh := degreeSum_disjoint_union hd hc
    rw [hu, hsum, degreeSum_clique hA, degreeSum_clique hB, hA5, hB5] at hh
    omega

lemma forest_nine_degree34_bridge54 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 34) (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : BridgeCliquesOn G S 5 4 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact tree_nine_degree34_bridge54 ht hcard hsum hclique hmax
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 4 ∧ B.card = 5) ∨ (A.card = 5 ∧ B.card = 4) := by omega
    have hA := degreeSum_le_card_mul (G := G) A
    have hB := degreeSum_le_card_mul (G := G) B
    have hh := degreeSum_disjoint_union hd hc
    rw [hu, hsum] at hh
    rcases hcases with ⟨ha4, hb5⟩ | ⟨ha5, hb4⟩
    · rw [ha4] at hA
      rw [hb5] at hB
      omega
    · rw [ha5] at hA
      rw [hb4] at hB
      omega

lemma split_four_five_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hc : noCross G A B) (htB : GallaiTreeOn G B)
    (ha : A.card = 4) (hb : B.card = 5) (hsum : degreeSum G S = 32)
    (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v) : SeparateCliquesOn G S 4 5 := by
  have hA := clique_of_min_local_degree (S := A)
    (by simpa only [ha] using min_local_degree_left hu hc hmin)
  have hh := degreeSum_disjoint_union hd hc
  rw [hu, hsum, degreeSum_clique hA, ha] at hh
  have hB := tree_five_dense_clique htB hb (by omega)
  exact ⟨A, B, hd, hu, ha, hb, hA, hB, hc⟩

lemma forest_nine_degree32_separate45 {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 9)
    (hsum : degreeSum G S = 32) (hmin : ∀ v ∈ S, 3 ≤ localDegree G S v)
    (hclique : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5)
    (hmax : ∀ v ∈ S, localDegree G S v ≤ 5) : SeparateCliquesOn G S 4 5 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact False.elim (not_tree_nine_degree32 ht hcard hsum hclique hmax)
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 4 ∧ B.card = 5) ∨ (A.card = 5 ∧ B.card = 4) := by omega
    rcases hcases with ⟨ha4, hb5⟩ | ⟨ha5, hb4⟩
    · exact split_four_five_cliques hd hu hc htB ha4 hb5 hsum hmin
    · exact split_four_five_cliques hd.symm (by simpa [union_comm] using hu)
        (noCross_symm hc) htA hb4 ha5 hsum hmin

lemma split_three_five_cliques {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A B : Finset V} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hc : noCross G A B) (htB : GallaiTreeOn G B)
    (ha : A.card = 3) (hb : B.card = 5) (hsum : 22 ≤ degreeSum G S)
    (hmin : ∀ v ∈ S, 2 ≤ localDegree G S v) : SeparateCliquesOn G S 3 5 := by
  have hA := clique_of_min_local_degree (S := A)
    (by simpa only [ha] using min_local_degree_left hu hc hmin)
  have hh := degreeSum_disjoint_union hd hc
  rw [hu, degreeSum_clique hA, ha] at hh
  have hB := tree_five_dense_clique htB hb (by omega)
  exact ⟨A, B, hd, hu, ha, hb, hA, hB, hc⟩

lemma forest_eight_cases {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} (hforest : GallaiForestOn G S) (hcard : S.card = 8)
    (hsum : 22 ≤ degreeSum G S) (hmin : ∀ v ∈ S, 2 ≤ localDegree G S v) :
    GallaiTreeOn G S ∨ SeparateCliquesOn G S 3 5 ∨ SeparateCliquesOn G S 4 4 := by
  rcases forest_one_or_two hforest (by omega) hmin (by omega) with ht | hs
  · exact Or.inl ht
  · obtain ⟨A, B, hd, hu, htA, htB, hc, ha, hb⟩ := hs
    have hcards := card_union_of_disjoint hd
    rw [hu, hcard] at hcards
    have hcases : (A.card = 3 ∧ B.card = 5) ∨ (A.card = 4 ∧ B.card = 4) ∨
        (A.card = 5 ∧ B.card = 3) := by omega
    rcases hcases with ⟨ha3, hb5⟩ | ⟨ha4, hb4⟩ | ⟨ha5, hb3⟩
    · exact Or.inr (Or.inl (split_three_five_cliques hd hu hc htB ha3 hb5 hsum hmin))
    · have hAmax := degreeSum_le_card_mul (G := G) A
      have hBmax := degreeSum_le_card_mul (G := G) B
      rw [ha4] at hAmax
      rw [hb4] at hBmax
      have hh := degreeSum_disjoint_union hd hc
      rw [hu] at hh
      have hA := tree_four_dense_clique htA ha4 (by omega)
      have hB := tree_four_dense_clique htB hb4 (by omega)
      exact Or.inr (Or.inr ⟨A, B, hd, hu, ha4, hb4, hA, hB, hc⟩)
    · exact Or.inr (Or.inl (split_three_five_cliques hd.symm
        (by simpa [union_comm] using hu) (noCross_symm hc) htA hb3 ha5 hsum hmin))

end P62
end P62_Part_ForestShapes

section P62_Part_OreConstructions



namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def OrePartition : Prop :=
  ∃ (A B : Finset V) (x y : V),
    Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = 6 ∧ B.card = 5 ∧
      x ∈ A ∧ y ∈ A ∧ x ≠ y ∧ ¬ G.Adj x y ∧
      (∑ u ∈ A, (A.filter fun w => G.Adj u w).card = 28) ∧
      (∀ a ∈ A, a ≠ x → a ≠ y → ∀ b ∈ B, ¬ G.Adj a b) ∧
      (∀ b ∈ B, ¬ (G.Adj b x ∧ G.Adj b y))

lemma ore_localDegree_union (A B : Finset V) (hd : Disjoint A B) (v : V) :
    localDegree G (A ∪ B) v = localDegree G A v + localDegree G B v := by
  have hd' : Disjoint (A.filter (G.Adj v)) (B.filter (G.Adj v)) :=
    hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  simp only [localDegree, Finset.filter_union, Finset.card_union_of_disjoint hd']

lemma ore_degree_partition (S H : Finset V) (hd : Disjoint S H)
    (hu : S ∪ H = Finset.univ) (v : V) :
    G.degree v = localDegree G S v + localDegree G H v := by
  rw [← localDegree_univ G v, ← hu, ore_localDegree_union G S H hd v]

lemma ore_localDegree_singleton (z u : V) :
    localDegree G {z} u = if G.Adj u z then 1 else 0 := by
  by_cases h : G.Adj u z
  · rw [if_pos h]
    apply Finset.card_eq_one.mpr
    refine ⟨z, ?_⟩
    apply Finset.filter_eq_self.mpr
    intro w hw
    have hwz : w = z := Finset.mem_singleton.mp hw
    simpa only [hwz] using h
  · rw [if_neg h]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    have hwz : w = z := Finset.mem_singleton.mp hw
    exact h (by simpa only [hwz] using hadj)

lemma ore_localDegree_insert (A : Finset V) (z u : V) (hz : z ∉ A) :
    localDegree G (insert z A) u =
      localDegree G A u + if G.Adj u z then 1 else 0 := by
  have hd : Disjoint A {z} := by
    rw [Finset.disjoint_left]
    intro w hw hwz
    exact hz ((Finset.mem_singleton.mp hwz) ▸ hw)
  rw [← Finset.union_singleton, ore_localDegree_union G A {z} hd u,
    ore_localDegree_singleton G z u]

lemma ore_localDegree_noCross {A B : Finset V}
    (hcross : noCross G A B) {u : V} (hu : u ∈ A) :
    localDegree G B u = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro w hw hadj
  exact hcross u hu w hw hadj

lemma ore_localDegree_bridge_right {A B : Finset V} {x y : V}
    (hy : y ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v ↔ u = x ∧ v = y)
    {u : V} (hu : u ∈ A) :
    localDegree G B u = if u = x then 1 else 0 := by
  by_cases hux : u = x
  · subst u
    simp only [if_pos rfl]
    apply Finset.card_eq_one.mpr
    refine ⟨y, ?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨hwB, hadj⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_singleton.mpr ((hcross x hu w hwB).mp hadj).2
    · intro hw
      have hwy : w = y := Finset.mem_singleton.mp hw
      subst w
      exact Finset.mem_filter.mpr ⟨hy, (hcross x hu y hy).mpr ⟨rfl, rfl⟩⟩
  · simp only [if_neg hux]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro w hw hadj
    exact hux ((hcross u hu w hw).mp hadj).1

lemma ore_of_bridge55 (S H : Finset V) (hSH : Disjoint S H)
    (hunion : S ∪ H = Finset.univ) (hH : H.card = 1)
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hshape : BridgeCliquesOn G S 5 5) : OrePartition G := by
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp hH
  obtain ⟨A, B, x, y, hd, hAB, hAc, hBc, hAcl, hBcl, hxA, hyB, hcross⟩ := hshape
  have hAS : A ⊆ S := by
    intro a ha
    exact hAB ▸ Finset.mem_union_left B ha
  have hBS : B ⊆ S := by
    intro b hb
    exact hAB ▸ Finset.mem_union_right A hb
  have hzS : z ∉ S := by
    intro hz
    exact Finset.disjoint_left.mp hSH hz (Finset.mem_singleton_self z)
  have hzA : z ∉ A := fun hz => hzS (hAS hz)
  have hzB : z ∉ B := fun hz => hzS (hBS hz)
  have hcross' : ∀ b ∈ B, ∀ a ∈ A, G.Adj b a ↔ b = y ∧ a = x := by
    intro b hb a ha
    constructor
    · intro hba
      have h := (hcross a ha b hb).mp hba.symm
      exact ⟨h.2, h.1⟩
    · rintro ⟨hby, hax⟩
      exact ((hcross a ha b hb).mpr ⟨hax, hby⟩).symm
  have hAz : ∀ a ∈ A, G.Adj a z ↔ a ≠ x := by
    intro a ha
    have hp := ore_degree_partition G S {z} hSH hunion a
    rw [hlow a (hAS ha), ← hAB, ore_localDegree_union G A B hd a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc,
      ore_localDegree_bridge_right G hyB hcross ha,
      ore_localDegree_singleton G z a] at hp
    constructor
    · intro haz hax
      simp only [if_pos haz, if_pos hax] at hp
      omega
    · intro hax
      by_contra haz
      simp only [if_neg haz, if_neg hax] at hp
      omega
  have hyz : ¬ G.Adj y z := by
    have hp := ore_degree_partition G S {z} hSH hunion y
    rw [hlow y (hBS hyB), ← hAB, ore_localDegree_union G A B hd y,
      ore_localDegree_bridge_right G hxA hcross' hyB,
      localDegree_eq_card_sub_one_of_clique hBcl hyB, hBc,
      ore_localDegree_singleton G z y] at hp
    intro hyz
    have hfalse : (5 : ℕ) = 6 := by simpa only [if_pos True.intro, if_pos hyz] using hp
    exact (by decide : (5 : ℕ) ≠ 6) hfalse
  have hrowA : ∀ a ∈ A,
      localDegree G (insert z A) a = if a = x then 4 else 5 := by
    intro a ha
    rw [ore_localDegree_insert G A z a hzA,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc]
    by_cases hax : a = x
    · have haz : ¬ G.Adj a z := fun h => (hAz a ha).mp h hax
      simp only [if_neg haz, if_pos hax]
    · have haz : G.Adj a z := (hAz a ha).mpr hax
      simp only [if_pos haz, if_neg hax]
  have hrowz : localDegree G (insert z A) z = 4 := by
    have heq : (insert z A).filter (G.Adj z) = A.erase x := by
      ext w
      constructor
      · intro hw
        obtain ⟨hw, hzw⟩ := Finset.mem_filter.mp hw
        rcases Finset.mem_insert.mp hw with rfl | hwA
        · exact False.elim (hzw.ne rfl)
        · exact Finset.mem_erase.mpr ⟨(hAz w hwA).mp hzw.symm, hwA⟩
      · intro hw
        obtain ⟨hwx, hwA⟩ := Finset.mem_erase.mp hw
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem hwA, ((hAz w hwA).mpr hwx).symm⟩
    simp only [localDegree, heq, Finset.card_erase_of_mem hxA, hAc]
  have hsumA : ∑ a ∈ A, localDegree G (insert z A) a = 24 := by
    have hrest : ∑ a ∈ A.erase x, localDegree G (insert z A) a = 20 := by
      calc
        _ = ∑ _a ∈ A.erase x, 5 := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [hrowA a (Finset.mem_of_mem_erase ha), if_neg (Finset.mem_erase.mp ha).1]
        _ = 20 := by simp [Finset.card_erase_of_mem hxA, hAc]
    have hsum := Finset.sum_erase_add A (localDegree G (insert z A)) hxA
    have hxrow : localDegree G (insert z A) x = 4 := by simpa using hrowA x hxA
    rw [hrest, hxrow] at hsum
    omega
  have hd' : Disjoint (insert z A) B := by
    rw [Finset.disjoint_left]
    intro w hw hwB
    rcases Finset.mem_insert.mp hw with rfl | hwA
    · exact hzB hwB
    · exact Finset.disjoint_left.mp hd hwA hwB
  have hcover : (insert z A) ∪ B = Finset.univ := by
    calc
      _ = (A ∪ B) ∪ {z} := by ext w; simp only [Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]; tauto
      _ = Finset.univ := by rw [hAB]; exact hunion
  have hxz : x ≠ z := by
    intro h
    exact hzA (h ▸ hxA)
  refine ⟨insert z A, B, x, z, hd', hcover, ?_, hBc,
    Finset.mem_insert_of_mem hxA, Finset.mem_insert_self z A, hxz,
    ?_, ?_, ?_, ?_⟩
  · simp [Finset.card_insert_of_notMem hzA, hAc]
  · intro hxzad
    exact (hAz x hxA).mp hxzad rfl
  · change ∑ a ∈ insert z A, localDegree G (insert z A) a = 28
    rw [Finset.sum_insert hzA, hrowz, hsumA]
  · intro a ha hax haz b hb hab
    have haA : a ∈ A := (Finset.mem_insert.mp ha).resolve_left haz
    exact hax ((hcross a haA b hb).mp hab).1
  · intro b hb hbad
    have hby : b = y := ((hcross x hxA b hb).mp hbad.1.symm).2
    exact hyz (hby ▸ hbad.2)

lemma ore_of_separate45 (S H : Finset V) (hSH : Disjoint S H)
    (hunion : S ∪ H = Finset.univ) (hH : H.card = 2)
    (hHind : G.IsIndepSet (H : Set V))
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hshape : SeparateCliquesOn G S 4 5) : OrePartition G := by
  obtain ⟨A, B, hd, hAB, hAc, hBc, hAcl, hBcl, hcross⟩ := hshape
  obtain ⟨x, y, hxy, hHxy⟩ := Finset.card_eq_two.mp hH
  have hxH : x ∈ H := by simp [hHxy]
  have hyH : y ∈ H := by simp [hHxy]
  have hAS : A ⊆ S := by
    intro a ha
    exact hAB ▸ Finset.mem_union_left B ha
  have hBS : B ⊆ S := by
    intro b hb
    exact hAB ▸ Finset.mem_union_right A hb
  have hAH : Disjoint A H := hSH.mono hAS (Finset.Subset.refl H)
  have hcross' : noCross G B A := by
    intro b hb a ha hba
    exact hcross a ha b hb hba.symm
  have hhighA : ∀ a ∈ A, localDegree G H a = 2 := by
    intro a ha
    have hp := ore_degree_partition G S H hSH hunion a
    rw [hlow a (hAS ha), ← hAB, ore_localDegree_union G A B hd a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc,
      ore_localDegree_noCross G hcross ha] at hp
    omega
  have hhighB : ∀ b ∈ B, localDegree G H b = 1 := by
    intro b hb
    have hp := ore_degree_partition G S H hSH hunion b
    rw [hlow b (hBS hb), ← hAB, ore_localDegree_union G A B hd b,
      ore_localDegree_noCross G hcross' hb,
      localDegree_eq_card_sub_one_of_clique hBcl hb, hBc] at hp
    omega
  have hjoin : ∀ a ∈ A, ∀ h ∈ H, G.Adj a h := by
    intro a ha h hh
    have heq : H.filter (G.Adj a) = H := by
      apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      change H.card ≤ localDegree G H a
      rw [hH, hhighA a ha]
    have hm : h ∈ H.filter (G.Adj a) := by rw [heq]; exact hh
    exact (Finset.mem_filter.mp hm).2
  have hrowA : ∀ a ∈ A, localDegree G (A ∪ H) a = 5 := by
    intro a ha
    rw [ore_localDegree_union G A H hAH a,
      localDegree_eq_card_sub_one_of_clique hAcl ha, hAc, hhighA a ha]
  have hrowH : ∀ h ∈ H, localDegree G (A ∪ H) h = 4 := by
    intro h hh
    have hHA : localDegree G A h = 4 := by
      have heq : A.filter (G.Adj h) = A := Finset.filter_eq_self.mpr
        (fun a ha => (hjoin a ha h hh).symm)
      simp only [localDegree, heq, hAc]
    have hHH : localDegree G H h = 0 := by
      apply ore_localDegree_noCross G (A := H) (B := H) ?_ hh
      intro u hu v hv hadj
      exact hHind hu hv hadj.ne hadj
    rw [ore_localDegree_union G A H hAH h, hHA, hHH]
  have hd' : Disjoint (A ∪ H) B := by
    rw [Finset.disjoint_left]
    intro w hw hwB
    rcases Finset.mem_union.mp hw with hwA | hwH
    · exact Finset.disjoint_left.mp hd hwA hwB
    · exact Finset.disjoint_left.mp hSH (hBS hwB) hwH
  have hcover : (A ∪ H) ∪ B = Finset.univ := by
    calc
      _ = (A ∪ B) ∪ H := by ext w; simp only [Finset.mem_union]; tauto
      _ = Finset.univ := by rw [hAB]; exact hunion
  refine ⟨A ∪ H, B, x, y, hd', hcover, ?_, hBc,
    Finset.mem_union_right A hxH, Finset.mem_union_right A hyH, hxy,
    hHind hxH hyH hxy, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hAH, hAc, hH]
  · change ∑ u ∈ A ∪ H, localDegree G (A ∪ H) u = 28
    rw [Finset.sum_union hAH]
    have hsA : ∑ a ∈ A, localDegree G (A ∪ H) a = 20 := by
      calc
        _ = ∑ _a ∈ A, 5 := Finset.sum_congr rfl hrowA
        _ = 20 := by simp [hAc]
    have hsH : ∑ h ∈ H, localDegree G (A ∪ H) h = 8 := by
      calc
        _ = ∑ _h ∈ H, 4 := Finset.sum_congr rfl hrowH
        _ = 8 := by simp [hH]
    rw [hsA, hsH]
  · intro a ha hax hay b hb hab
    rcases Finset.mem_union.mp ha with haA | haH
    · exact hcross a haA b hb hab
    · have hae : a = x ∨ a = y := by simpa [hHxy] using haH
      exact (hae.elim hax hay).elim
  · intro b hb hbad
    have hcard : (H.filter (G.Adj b)).card ≤ 1 := by
      change localDegree G H b ≤ 1
      rw [hhighB b hb]
    exact hxy ((Finset.card_le_one_iff.mp hcard)
      (Finset.mem_filter.mpr ⟨hxH, hbad.1⟩) (Finset.mem_filter.mpr ⟨hyH, hbad.2⟩))

end P62
end P62_Part_OreConstructions

section P62_Part_CliqueLists


namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma clique_induce_connected (S : Finset V) (hne : S.Nonempty)
    (hclique : G.IsClique (S : Set V)) : (G.induce (S : Set V)).Connected := by
  obtain ⟨r, hr⟩ := hne
  refine { preconnected := ?_, nonempty := ⟨⟨r, hr⟩⟩ }
  intro u v
  by_cases huv : u = v
  · subst v
    exact .rfl
  · have hadj : (G.induce (S : Set V)).Adj u v :=
      hclique u.property v.property (fun he => huv (Subtype.ext he))
    exact hadj.reachable

lemma clique_delete_connected (S : Finset V) (hcard : 2 ≤ S.card)
    (hclique : G.IsClique (S : Set V)) {u : V} (hu : u ∈ S) :
    (G.induce ((S.erase u : Finset V) : Set V)).Connected := by
  apply clique_induce_connected G (S.erase u)
  · apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hu]
    omega
  · intro v hv w hw hvw
    exact hclique (Finset.mem_of_mem_erase hv) (Finset.mem_of_mem_erase hw) hvw

lemma bad_clique_lists_constant (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hclique : G.IsClique (S : Set V))
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hbad : ¬ HasListColoringOn G S L) :
    ∀ u ∈ S, ∀ v ∈ S, L u = L v := by
  apply constant_lists_of_bad G S L
    (clique_induce_connected G S (Finset.card_pos.mp (by omega)) hclique)
  · intro u hu
    exact clique_delete_connected G S hcard hclique hu
  · exact hbound
  · exact hbad

lemma forced_clique_root_excludes_color (S : Finset V) (L : V → Finset (Fin 5))
    (hcard : 2 ≤ S.card) (hclique : G.IsClique (S : Set V)) {r : V} (hr : r ∈ S)
    (hbound : ∀ w ∈ S, localDegree G S w ≤ (L w).card)
    (hstrict : localDegree G S r < (L r).card) {c : Fin 5}
    (hforced : ∀ d, rootColorableOn G S L r d → d = c) :
    ∀ v ∈ S, v ≠ r → c ∉ L v := by
  let M := Function.update L r ((L r).erase c)
  have hboundM : ∀ w ∈ S, localDegree G S w ≤ (M w).card := by
    intro w hw
    by_cases hwr : w = r
    · subst w
      simp only [M, Function.update_self]
      by_cases hc : c ∈ L r
      · rw [Finset.card_erase_of_mem hc]
        omega
      · rw [Finset.erase_eq_of_notMem hc]
        exact hstrict.le
    · simpa only [M, Function.update_of_ne hwr] using hbound w hw
  have hbadM : ¬ HasListColoringOn G S M := by
    rintro ⟨f, hf, hvalid⟩
    have hfr : f r ∈ (L r).erase c := by
      simpa only [M, Function.update_self] using hf r hr
    apply (Finset.mem_erase.mp hfr).1
    apply hforced (f r)
    refine ⟨f, ?_, hvalid, rfl⟩
    intro w hw
    by_cases hwr : w = r
    · subst w
      exact Finset.mem_of_mem_erase hfr
    · simpa only [M, Function.update_of_ne hwr] using hf w hw
  intro v hv hvr
  have heq := bad_clique_lists_constant G S M hcard hclique hboundM hbadM v hv r hr
  simp only [M, Function.update_of_ne hvr, Function.update_self] at heq
  rw [heq]
  exact Finset.notMem_erase _ _

lemma rootColorableOn_glue_bridge (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    {c d : Fin 5} (hA : rootColorableOn G A L a c)
    (hB : rootColorableOn G B L b d) (hcd : c ≠ d) :
    HasListColoringOn G (A ∪ B) L := by
  obtain ⟨f, hf, hfvalid, hfa⟩ := hA
  obtain ⟨g, hg, hgvalid, hgb⟩ := hB
  have hnotA : ∀ v ∈ B, v ∉ A := by
    intro v hvB hvA
    exact Finset.disjoint_left.mp hdisjoint hvA hvB
  refine ⟨fun v => if v ∈ A then f v else g v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simpa only [if_pos hvA] using hf v hvA
    · simpa only [if_neg hvA] using hg v ((Finset.mem_union.mp hv).resolve_left hvA)
  · intro u hu v hv huv
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · simpa only [if_pos huA, if_pos hvA] using hfvalid u huA v hvA huv
      · have hvB := (Finset.mem_union.mp hv).resolve_left hvA
        obtain ⟨rfl, rfl⟩ := hcross u huA v hvB huv
        simpa only [if_pos huA, if_neg hvA, hfa, hgb] using hcd
    · have huB := (Finset.mem_union.mp hu).resolve_left huA
      by_cases hvA : v ∈ A
      · obtain ⟨rfl, rfl⟩ := hcross v hvA u huB huv.symm
        simpa only [if_neg huA, if_pos hvA, hfa, hgb] using hcd.symm
      · have hvB := (Finset.mem_union.mp hv).resolve_left hvA
        simpa only [if_neg huA, if_neg hvA] using hgvalid u huB v hvB huv

lemma bad_bridge_forces_one_root_color (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    (hA : HasListColoringOn G A L) (hB : HasListColoringOn G B L)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    ∃ c : Fin 5,
      rootColorableOn G A L a c ∧ rootColorableOn G B L b c ∧
      (∀ d, rootColorableOn G A L a d → d = c) ∧
      (∀ d, rootColorableOn G B L b d → d = c) := by
  obtain ⟨f, hf, hfvalid⟩ := hA
  obtain ⟨g, hg, hgvalid⟩ := hB
  have hfa : rootColorableOn G A L a (f a) := ⟨f, hf, hfvalid, rfl⟩
  have hgb : rootColorableOn G B L b (g b) := ⟨g, hg, hgvalid, rfl⟩
  have hequal : ∀ c d, rootColorableOn G A L a c → rootColorableOn G B L b d → c = d := by
    intro c d hc hd
    by_contra hne
    exact hbad (rootColorableOn_glue_bridge G A B L hdisjoint ha hb hcross hc hd hne)
  have hfg : f a = g b := hequal _ _ hfa hgb
  refine ⟨f a, hfa, hfg.symm ▸ hgb, ?_, ?_⟩
  · intro d hd
    exact (hequal d (g b) hd hgb).trans hfg.symm
  · intro d hd
    exact (hequal (f a) d hfa hd).symm

lemma bad_clique_bridge_excludes_color (A B : Finset V) (L : V → Finset (Fin 5))
    (hdisjoint : Disjoint A B) (hcardA : 2 ≤ A.card) (hcardB : 2 ≤ B.card)
    (hcliqueA : G.IsClique (A : Set V)) (hcliqueB : G.IsClique (B : Set V))
    {a b : V} (ha : a ∈ A) (hb : b ∈ B)
    (hcross : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v → u = a ∧ v = b)
    (hboundA : ∀ w ∈ A, localDegree G A w ≤ (L w).card)
    (hboundB : ∀ w ∈ B, localDegree G B w ≤ (L w).card)
    (hstrictA : localDegree G A a < (L a).card)
    (hstrictB : localDegree G B b < (L b).card)
    (hbad : ¬ HasListColoringOn G (A ∪ B) L) :
    ∃ c : Fin 5,
      c ∈ L a ∧ c ∈ L b ∧
      (∀ u ∈ A, u ≠ a → c ∉ L u) ∧ (∀ v ∈ B, v ≠ b → c ∉ L v) := by
  have hA := connected_strict G A
    (clique_induce_connected G A ⟨a, ha⟩ hcliqueA) L ha hboundA hstrictA
  have hB := connected_strict G B
    (clique_induce_connected G B ⟨b, hb⟩ hcliqueB) L hb hboundB hstrictB
  obtain ⟨c, hcA, hcB, hforceA, hforceB⟩ :=
    bad_bridge_forces_one_root_color G A B L hdisjoint ha hb hcross hA hB hbad
  have hca : c ∈ L a := by
    obtain ⟨f, hf, _, hfc⟩ := hcA
    simpa only [hfc] using hf a ha
  have hcb : c ∈ L b := by
    obtain ⟨f, hf, _, hfc⟩ := hcB
    simpa only [hfc] using hf b hb
  exact ⟨c, hca, hcb,
    forced_clique_root_excludes_color G A L hcardA hcliqueA ha hboundA hstrictA hforceA,
    forced_clique_root_excludes_color G B L hcardB hcliqueB hb hboundB hstrictB hforceB⟩

end P62
end P62_Part_CliqueLists

section P62_Part_BridgeExclusion


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_injective_palette (H : Finset V) (hcard : H.card ≤ 5) :
    ∃ f : V → Fin 5, Set.InjOn f (H : Set V) := by
  classical
  let e : (H : Set V) ↪ Fin 5 :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard)).some
  let f : V → Fin 5 := fun v => if hv : v ∈ H then e ⟨v, hv⟩ else 0
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  change x ∈ H at hx
  change y ∈ H at hy
  have he : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
    simpa only [f, dif_pos hx, dif_pos hy] using hxy
  exact congrArg Subtype.val (e.injective he)

lemma exists_outside_neighbor_of_unavailable (S : Finset V) (f : V → Fin 5)
    {v : V} {c : Fin 5} (hc : c ∉ availableColors G S f v) :
    ∃ w, w ∉ S ∧ G.Adj v w ∧ f w = c := by
  classical
  by_contra h
  apply hc
  apply (mem_availableColors G S f v c).mpr
  intro w hw hvw hfw
  exact h ⟨w, hw, hvw, hfw⟩

lemma colorable_of_bridge_and_high_clique (S H : Finset V)
    (hcardV : Fintype.card V = 11) (hpart : Disjoint S H)
    (hunion : S ∪ H = Finset.univ) (hcardH : H.card ≤ 5)
    (hdegreeS : ∀ v ∈ S, G.degree v = 5)
    (hdegreeH : ∀ v ∈ H, G.degree v ≤ 7) (hcliqueH : G.IsClique (H : Set V))
    {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hbridge : BridgeCliquesOn G S p q) :
    G.Colorable 5 := by
  classical
  by_contra hnc
  obtain ⟨A, B, a, b, hdisjoint, hAB, hcardA, hcardB,
    hcliqueA, hcliqueB, ha, hb, hcross⟩ := hbridge
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  have hab : G.Adj a b := (hcross a ha b hb).mpr ⟨rfl, rfl⟩
  have hbA : b ∉ A := fun h => Finset.disjoint_left.mp hdisjoint h hb
  have haB : a ∉ B := fun h => Finset.disjoint_left.mp hdisjoint ha h
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact Finset.disjoint_left.mp hpart hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp hm).resolve_left hv
  obtain ⟨f, hinj⟩ := exists_injective_palette (V := V) H hcardH
  have hinjS : Set.InjOn f ((S : Set V)ᶜ) := by
    intro x hx y hy hxy
    exact hinj (houtsideH x hx) (houtsideH y hy) hxy
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv he
    exact huv.ne (hinjS hu hv he)
  let L := availableColors G S f
  have hcards : ∀ v ∈ S, (L v).card = localDegree G S v := by
    intro v hv
    exact card_availableColors_of_injOn G S f hinjS (hdegreeS v hv)
  have hbad : ¬ HasListColoringOn G (A ∪ B) L := by
    intro h
    apply hnc
    apply colorable_of_availableColors G S f hout
    simpa only [hAB] using h
  have hboundA : ∀ v ∈ A, localDegree G A v ≤ (L v).card := by
    intro v hv
    rw [hcards v (hAS hv)]
    exact localDegree_mono (G := G) hAS v
  have hboundB : ∀ v ∈ B, localDegree G B v ≤ (L v).card := by
    intro v hv
    rw [hcards v (hBS hv)]
    exact localDegree_mono (G := G) hBS v
  have hstrictA : localDegree G A a < (L a).card := by
    rw [hcards a (hAS ha)]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset_filter _ hAS, ?_⟩
    intro he
    have hm : b ∈ S.filter (G.Adj a) := Finset.mem_filter.mpr ⟨hBS hb, hab⟩
    rw [← he] at hm
    exact hbA (Finset.mem_filter.mp hm).1
  have hstrictB : localDegree G B b < (L b).card := by
    rw [hcards b (hBS hb)]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset_filter _ hBS, ?_⟩
    intro he
    have hm : a ∈ S.filter (G.Adj b) := Finset.mem_filter.mpr ⟨hAS ha, hab.symm⟩
    rw [← he] at hm
    exact haB (Finset.mem_filter.mp hm).1
  obtain ⟨c, hca, hcb, hnotA, hnotB⟩ :=
    bad_clique_bridge_excludes_color G A B L hdisjoint (by omega) (by omega)
      hcliqueA hcliqueB ha hb (fun u hu v hv h => (hcross u hu v hv).mp h)
      hboundA hboundB hstrictA hstrictB hbad
  have hAe : (A.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨u, hu⟩ := hAe
  obtain ⟨z, hzS, huz, hfz⟩ := exists_outside_neighbor_of_unavailable G S f
    (hnotA u (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1)
  have hzH : z ∈ H := houtsideH z hzS
  have hadj_low : ∀ w ∈ A.erase a ∪ B.erase b, G.Adj z w := by
    intro w hw
    have hcw : c ∉ L w := by
      rcases Finset.mem_union.mp hw with hwA | hwB
      · exact hnotA w (Finset.mem_erase.mp hwA).2 (Finset.mem_erase.mp hwA).1
      · exact hnotB w (Finset.mem_erase.mp hwB).2 (Finset.mem_erase.mp hwB).1
    obtain ⟨z', hz'S, hwz', hfz'⟩ := exists_outside_neighbor_of_unavailable G S f hcw
    have he : z' = z := hinjS hz'S hzS (hfz'.trans hfz.symm)
    simpa only [he] using hwz'.symm
  let N := (A.erase a ∪ B.erase b) ∪ H.erase z
  have hNsub : N ⊆ G.neighborFinset z := by
    intro w hw
    apply (G.mem_neighborFinset z w).mpr
    rcases Finset.mem_union.mp hw with hwL | hwH
    · exact hadj_low w hwL
    · exact hcliqueH hzH (Finset.mem_erase.mp hwH).2 (Finset.mem_erase.mp hwH).1.symm
  have hdisjointAB : Disjoint (A.erase a) (B.erase b) :=
    hdisjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hdisjointH : Disjoint (A.erase a ∪ B.erase b) (H.erase z) := by
    apply hpart.mono _ (Finset.erase_subset _ _)
    intro w hw
    rcases Finset.mem_union.mp hw with hwA | hwB
    · exact hAS (Finset.mem_of_mem_erase hwA)
    · exact hBS (Finset.mem_of_mem_erase hwB)
  have htotal : A.card + B.card + H.card = 11 := by
    rw [← Finset.card_union_of_disjoint hdisjoint, hAB,
      ← Finset.card_union_of_disjoint hpart, hunion, Finset.card_univ, hcardV]
  have hNcard : N.card = 8 := by
    dsimp only [N]
    rw [Finset.card_union_of_disjoint hdisjointH,
      Finset.card_union_of_disjoint hdisjointAB,
      Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem hzH]
    have hHpos := Finset.card_pos.mpr ⟨z, hzH⟩
    omega
  have hle := Finset.card_le_card hNsub
  rw [hNcard, G.card_neighborFinset_eq_degree] at hle
  have hmax := hdegreeH z hzH
  omega

end P62
end P62_Part_BridgeExclusion

section P62_Part_ThreeHigh


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma three_high_isClique (S H : Finset V)
    (hunion : S ∪ H = Finset.univ) (hdisjoint : Disjoint S H)
    (hS : S.card = 8) (hH : H.card = 3)
    (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6)
    (hconn : (G.induce (S : Set V)).Connected)
    (hnc : ¬ G.Colorable 5) : G.IsClique (H : Set V) := by
  classical
  have hpart (v : V) : v ∈ H ↔ v ∉ S := by
    constructor
    · intro hv hs
      exact Finset.disjoint_left.mp hdisjoint hs hv
    · intro hv
      have hm : v ∈ S ∪ H := by
        rw [hunion]
        exact Finset.mem_univ v
      exact (Finset.mem_union.mp hm).resolve_left hv
  intro x hx y hy hne
  by_contra hnAdj
  let T := (H.erase x).erase y
  have hyErase : y ∈ H.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  have hTcard : T.card = 1 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hyErase, Finset.card_erase_of_mem hx, hH]
  have hsmall (u : V) (hux : ¬ G.Adj u x) (huy : ¬ G.Adj u y) :
      (Finset.univ.filter fun w => w ∉ S ∧ G.Adj u w).card ≤ 1 := by
    have hsub : (Finset.univ.filter fun w => w ∉ S ∧ G.Adj u w) ⊆ T := by
      intro w hw
      have hwS := (Finset.mem_filter.mp hw).2.1
      have huw := (Finset.mem_filter.mp hw).2.2
      exact Finset.mem_erase.mpr ⟨fun he => huy (he ▸ huw),
        Finset.mem_erase.mpr ⟨fun he => hux (he ▸ huw), (hpart w).mpr hwS⟩⟩
    exact (Finset.card_le_card hsub).trans_eq hTcard
  have hsmallx := hsmall x (fun h => h.ne rfl) hnAdj
  have hsmally := hsmall y (fun h => hnAdj h.symm) (fun h => h.ne rfl)
  let A := S.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  have hA : 5 ≤ A.card := by
    have hs := degree_split G S x
    have hd := hhigh x hx
    change 5 ≤ localDegree G S x
    omega
  have hB : 5 ≤ B.card := by
    have hs := degree_split G S y
    have hd := hhigh y hy
    change 5 ≤ localDegree G S y
    omega
  have hAB : (A ∪ B).card ≤ 8 := by
    rw [← hS]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hcard := Finset.card_union_add_card_inter A B
  have hinter : 0 < (A ∩ B).card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hinter
  obtain ⟨hvA, hvB⟩ := Finset.mem_inter.mp hv
  have hvS : v ∈ S := (Finset.mem_filter.mp hvA).1
  have hvx : G.Adj v x := (Finset.mem_filter.mp hvA).2.symm
  have hvy : G.Adj v y := (Finset.mem_filter.mp hvB).2.symm
  let f : V → Fin 5 := fun w => if w = x ∨ w = y then 0 else 1
  have hout : ∀ a, a ∉ S → ∀ b, b ∉ S → G.Adj a b → f a ≠ f b := by
    intro a haS b hbS hab
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact (hab.ne rfl).elim
          · exact (hnAdj hab).elim
        · rcases hb with rfl | rfl
          · exact (hnAdj hab.symm).elim
          · exact (hab.ne rfl).elim
      · simpa only [f, if_pos ha, if_neg hb] using (show (0 : Fin 5) ≠ 1 by decide)
    · by_cases hb : b = x ∨ b = y
      · simpa only [f, if_neg ha, if_pos hb] using (show (1 : Fin 5) ≠ 0 by decide)
      · have haT : a ∈ T := Finset.mem_erase.mpr ⟨(not_or.mp ha).2,
          Finset.mem_erase.mpr ⟨(not_or.mp ha).1, (hpart a).mpr haS⟩⟩
        have hbT : b ∈ T := Finset.mem_erase.mpr ⟨(not_or.mp hb).2,
          Finset.mem_erase.mpr ⟨(not_or.mp hb).1, (hpart b).mpr hbS⟩⟩
        exact (hab.ne (Finset.card_le_one.mp hTcard.le a haT b hbT)).elim
  have hbound : ∀ w ∈ S, localDegree G S w ≤ (availableColors G S f w).card := by
    intro w hw
    exact degree_le_availableColors G S f (hlow w hw).le
  have hstrict : localDegree G S v < (availableColors G S f v).card := by
    apply degree_lt_availableColors_of_collision G S f (hlow v hvS).le
      ((hpart x).mp hx) ((hpart y).mp hy) hvx hvy hne
    simp [f]
  exact hnc (colorable_of_availableColors G S f hout
    (connected_strict G S hconn (availableColors G S f) hvS hbound hstrict))

end P62
end P62_Part_ThreeHigh

section P62_Part_SmallHigh



namespace P62

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma degreeSum_eq_twice_induce_edges (S : Finset V) :
    degreeSum G S = 2 * (G.induce (S : Set V)).edgeFinset.card := by
  have hsum : (∑ v : (S : Set V), (G.induce (S : Set V)).degree v) =
      degreeSum G S := by
    calc
      _ = ∑ v : (S : Set V), localDegree G S v.val := by
        apply Finset.sum_congr rfl
        intro v hv
        exact degree_induce_finset G S v
      _ = degreeSum G S := Finset.sum_coe_sort S (localDegree G S)
  exact hsum.symm.trans (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges

lemma localDegree_le_one_of_degreeSum_eq_two (S : Finset V)
    (hsum : degreeSum G S = 2) : ∀ v ∈ S, localDegree G S v ≤ 1 := by
  have hedge : (G.induce (S : Set V)).edgeFinset.card = 1 := by
    have h := degreeSum_eq_twice_induce_edges G S
    omega
  intro v hv
  have h := (G.induce (S : Set V)).degree_le_card_edgeFinset ⟨v, hv⟩
  rw [degree_induce_finset, hedge] at h
  exact h

lemma degreeSum_of_separate_cliques {S : Finset V} {p q : ℕ}
    (hshape : SeparateCliquesOn G S p q) :
    degreeSum G S = p * (p - 1) + q * (q - 1) := by
  obtain ⟨A, B, hd, hAB, hAc, hBc, hAcl, hBcl, hcross⟩ := hshape
  rw [← hAB, degreeSum_disjoint_union hd hcross, degreeSum_clique hAcl,
    degreeSum_clique hBcl, hAc, hBc]

end P62
end P62_Part_SmallHigh

section P62_Part_SeparateExclusion


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

lemma unused_palette_subset_available (S H : Finset V) (f : V → Fin 5)
    (houtside : ∀ w, w ∉ S → w ∈ H) (v : V) :
    Finset.univ \ H.image f ⊆ availableColors G S f v := by
  intro c hc
  apply (mem_availableColors G S f v c).mpr
  intro w hw _ he
  exact (Finset.mem_sdiff.mp hc).2
    (Finset.mem_image.mpr ⟨w, houtside w hw, he⟩)

lemma listColoring_of_unused_palette (S H C : Finset V) (f : V → Fin 5)
    (houtside : ∀ w, w ∉ S → w ∈ H)
    (hbudget : C.card + (H.image f).card ≤ 5) :
    HasListColoringOn G C (availableColors G S f) := by
  have hcard : (Finset.univ \ H.image f).card = 5 - (H.image f).card := by
    simp [Finset.card_sdiff]
  have hbound (v : V) : C.card ≤ (availableColors G S f v).card := by
    have hle := Finset.card_le_card (unused_palette_subset_available G S H f houtside v)
    omega
  apply greedy_order G C (availableColors G S f) (fun _ => 0)
  intro v hv
  simp only [le_refl, and_true]
  change localDegree G C v < (availableColors G S f v).card
  have hd := localDegree_le_card_sub_one (G := G) hv
  have hp := Finset.card_pos.mpr ⟨v, hv⟩
  have hb := hbound v
  omega

lemma clique_available_coloring_of_palette (S H C : Finset V) (f : V → Fin 5)
    (hCS : C ⊆ S) (hcard : 2 ≤ C.card) (hclique : G.IsClique (C : Set V))
    (hdegree : ∀ v ∈ S, G.degree v ≤ 5)
    (houtside : ∀ z ∈ H, z ∉ S)
    (hneighbors : ∀ z ∈ H, ∃ v ∈ C, G.Adj v z)
    (hbudget : 5 < C.card - 1 + (H.image f).card) :
    HasListColoringOn G C (availableColors G S f) := by
  classical
  let L := availableColors G S f
  by_contra hbad
  have hbound : ∀ v ∈ C, localDegree G C v ≤ (L v).card := by
    intro v hv
    exact (localDegree_mono (G := G) hCS v).trans
      (degree_le_availableColors G S f (hdegree v (hCS hv)))
  have hconstant := bad_clique_lists_constant G C L hcard hclique hbound hbad
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (show 0 < C.card by omega)
  have hdisjoint : Disjoint (L r) (H.image f) := by
    apply Finset.disjoint_left.mpr
    intro c hcL hcH
    obtain ⟨z, hz, hfz⟩ := Finset.mem_image.mp hcH
    obtain ⟨v, hv, hvz⟩ := hneighbors z hz
    have hcv : c ∈ L v := by
      rw [← hconstant r hr v hv]
      exact hcL
    exact (mem_availableColors G S f v c).mp hcv z (houtside z hz) hvz hfz
  have hupper : (L r ∪ H.image f).card ≤ 5 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 5 := by decide
  rw [Finset.card_union_of_disjoint hdisjoint] at hupper
  have hlower := hbound r hr
  rw [localDegree_eq_card_sub_one_of_clique hclique hr] at hlower
  omega

lemma hasListColoringOn_union_of_noCross (A B : Finset V) (L : V → Finset (Fin 5))
    (hcross : noCross G A B) (hA : HasListColoringOn G A L)
    (hB : HasListColoringOn G B L) : HasListColoringOn G (A ∪ B) L := by
  obtain ⟨f, hf, hfvalid⟩ := hA
  obtain ⟨g, hg, hgvalid⟩ := hB
  refine ⟨fun v => if v ∈ A then f v else g v, ?_, ?_⟩
  · intro v hv
    by_cases hvA : v ∈ A
    · simpa only [if_pos hvA] using hf v hvA
    · simpa only [if_neg hvA] using hg v ((Finset.mem_union.mp hv).resolve_left hvA)
  · intro u hu v hv huv
    by_cases huA : u ∈ A
    · by_cases hvA : v ∈ A
      · simpa only [if_pos huA, if_pos hvA] using hfvalid u huA v hvA huv
      · exact (hcross u huA v ((Finset.mem_union.mp hv).resolve_left hvA) huv).elim
    · have huB := (Finset.mem_union.mp hu).resolve_left huA
      by_cases hvA : v ∈ A
      · exact (hcross v hvA u huB huv.symm).elim
      · simpa only [if_neg huA, if_neg hvA] using
          hgvalid u huB v ((Finset.mem_union.mp hv).resolve_left hvA) huv

lemma neighbor_in_part_of_degree_gt (S H A B : Finset V)
    (hunion : S ∪ H = Finset.univ) (hdisjoint : Disjoint S H)
    (hAB : A ∪ B = S) (hdisjointAB : Disjoint A B) (z : V)
    (hgt : B.card + localDegree G H z < G.degree z) :
    ∃ v ∈ A, G.Adj v z := by
  have hsplit := localDegree_add_of_partition G S H hdisjoint hunion z
  have hparts := localDegree_add_of_disjoint G A B hdisjointAB z
  rw [hAB] at hparts
  have hB : localDegree G B z ≤ B.card := Finset.card_filter_le _ _
  have hpos : 0 < localDegree G A z := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact ⟨v, (Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.symm⟩

lemma two_color_three_nonclique (H : Finset V) (hH : H.card = 3)
    (hnot : ¬ G.IsClique (H : Set V)) :
    ∃ f : V → Fin 5, (H.image f).card = 2 ∧
      ∀ u ∈ H, ∀ v ∈ H, G.Adj u v → f u ≠ f v := by
  classical
  have hex : ∃ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hh
    apply hnot
    intro x hx y hy hne
    by_contra hna
    exact hh ⟨x, hx, y, hy, hne, hna⟩
  obtain ⟨x, hx, y, hy, hne, hnAdj⟩ := hex
  let T := (H.erase x).erase y
  have hyErase : y ∈ H.erase x := Finset.mem_erase.mpr ⟨hne.symm, hy⟩
  have hTcard : T.card = 1 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hyErase, Finset.card_erase_of_mem hx, hH]
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hzH : z ∈ H := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  let f : V → Fin 5 := fun w => if w = x ∨ w = y then 0 else 1
  have himage : H.image f = {0, 1} := by
    ext c
    constructor
    · rintro hc
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hc
      by_cases h : w = x ∨ w = y <;> simp [f, h]
    · intro hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact Finset.mem_image.mpr ⟨x, hx, by simp [f]⟩
      · exact Finset.mem_image.mpr ⟨z, hzH, by simp [f, hzx, hzy]⟩
  refine ⟨f, ?_, ?_⟩
  · rw [himage]
    decide
  · intro a haH b hbH hab
    by_cases ha : a = x ∨ a = y
    · by_cases hb : b = x ∨ b = y
      · rcases ha with rfl | rfl
        · rcases hb with rfl | rfl
          · exact (hab.ne rfl).elim
          · exact (hnAdj hab).elim
        · rcases hb with rfl | rfl
          · exact (hnAdj hab.symm).elim
          · exact (hab.ne rfl).elim
      · simpa only [f, if_pos ha, if_neg hb] using (show (0 : Fin 5) ≠ 1 by decide)
    · by_cases hb : b = x ∨ b = y
      · simpa only [f, if_neg ha, if_pos hb] using (show (1 : Fin 5) ≠ 0 by decide)
      · have haT : a ∈ T := Finset.mem_erase.mpr ⟨(not_or.mp ha).2,
          Finset.mem_erase.mpr ⟨(not_or.mp ha).1, haH⟩⟩
        have hbT : b ∈ T := Finset.mem_erase.mpr ⟨(not_or.mp hb).2,
          Finset.mem_erase.mpr ⟨(not_or.mp hb).1, hbH⟩⟩
        exact (hab.ne (Finset.card_le_one.mp hTcard.le a haT b hbT)).elim

lemma colorable_of_separate_three_five (S H : Finset V)
    (hunion : S ∪ H = Finset.univ) (hdisjoint : Disjoint S H)
    (hH : H.card = 3) (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6) (hsum : degreeSum G H = 4)
    (hshape : SeparateCliquesOn G S 3 5) : G.Colorable 5 := by
  classical
  obtain ⟨A, B, hdisjointAB, hAB, hA, hB, hcliqueA, hcliqueB, hcross⟩ := hshape
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact Finset.disjoint_left.mp hdisjoint hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp hm).resolve_left hv
  have hnot : ¬ G.IsClique (H : Set V) := by
    intro hc
    have hs := degreeSum_clique hc
    rw [hH] at hs
    omega
  obtain ⟨f, hpalette, hproper⟩ := two_color_three_nonclique G H hH hnot
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv
    exact hproper u (houtsideH u hu) v (houtsideH v hv) huv
  have hcolorA : HasListColoringOn G A (availableColors G S f) :=
    listColoring_of_unused_palette G S H A f houtsideH (by omega)
  have hneighborsB : ∀ z ∈ H, ∃ v ∈ B, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H B A hunion hdisjoint
      ((Finset.union_comm B A).trans hAB) hdisjointAB.symm z
    have hlocal := localDegree_le_card_sub_one (G := G) hz
    have hdegree := hhigh z hz
    omega
  have hcolorB : HasListColoringOn G B (availableColors G S f) :=
    clique_available_coloring_of_palette G S H B f hBS (by omega) hcliqueB
      (fun v hv => (hlow v hv).le) hHoutside hneighborsB (by omega)
  apply colorable_of_availableColors G S f hout
  simpa only [hAB] using
    hasListColoringOn_union_of_noCross G A B (availableColors G S f) hcross hcolorA hcolorB

lemma colorable_of_separate_four_four (S H : Finset V)
    (hunion : S ∪ H = Finset.univ) (hdisjoint : Disjoint S H)
    (hH : H.card = 3) (hlow : ∀ v ∈ S, G.degree v = 5)
    (hhigh : ∀ v ∈ H, G.degree v = 6) (hsum : degreeSum G H = 2)
    (hshape : SeparateCliquesOn G S 4 4) : G.Colorable 5 := by
  classical
  obtain ⟨A, B, hdisjointAB, hAB, hA, hB, hcliqueA, hcliqueB, hcross⟩ := hshape
  have hAS : A ⊆ S := hAB ▸ Finset.subset_union_left
  have hBS : B ⊆ S := hAB ▸ Finset.subset_union_right
  have hHoutside : ∀ v ∈ H, v ∉ S := by
    intro v hvH hvS
    exact Finset.disjoint_left.mp hdisjoint hvS hvH
  have houtsideH : ∀ v, v ∉ S → v ∈ H := by
    intro v hv
    have hm : v ∈ S ∪ H := by rw [hunion]; exact Finset.mem_univ v
    exact (Finset.mem_union.mp hm).resolve_left hv
  obtain ⟨f, hinj⟩ := exists_injective_palette (V := V) H (by omega)
  have hpalette : (H.image f).card = 3 :=
    (Finset.card_image_of_injOn hinj).trans hH
  have hout : ∀ u, u ∉ S → ∀ v, v ∉ S → G.Adj u v → f u ≠ f v := by
    intro u hu v hv huv he
    exact huv.ne (hinj (houtsideH u hu) (houtsideH v hv) he)
  have hlocal := localDegree_le_one_of_degreeSum_eq_two G H hsum
  have hneighborsA : ∀ z ∈ H, ∃ v ∈ A, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H A B hunion hdisjoint hAB hdisjointAB z
    have hloc := hlocal z hz
    have hdegree := hhigh z hz
    omega
  have hneighborsB : ∀ z ∈ H, ∃ v ∈ B, G.Adj v z := by
    intro z hz
    apply neighbor_in_part_of_degree_gt G S H B A hunion hdisjoint
      ((Finset.union_comm B A).trans hAB) hdisjointAB.symm z
    have hloc := hlocal z hz
    have hdegree := hhigh z hz
    omega
  have hcolorA : HasListColoringOn G A (availableColors G S f) :=
    clique_available_coloring_of_palette G S H A f hAS (by omega) hcliqueA
      (fun v hv => (hlow v hv).le) hHoutside hneighborsA (by omega)
  have hcolorB : HasListColoringOn G B (availableColors G S f) :=
    clique_available_coloring_of_palette G S H B f hBS (by omega) hcliqueB
      (fun v hv => (hlow v hv).le) hHoutside hneighborsB (by omega)
  apply colorable_of_availableColors G S f hout
  simpa only [hAB] using
    hasListColoringOn_union_of_noCross G A B (availableColors G S f) hcross hcolorA hcolorB

end P62
end P62_Part_SeparateExclusion

section P62_Part_Main


namespace P62

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem critical_eleven_ore (hcard : Fintype.card V = 11)
    (hedges : G.edgeFinset.card = 29) (hnc : ¬ G.Colorable 5)
    (hcrit : ∀ v : V, (G.induce {u : V | u ≠ v}).Colorable 5) : OrePartition G := by
  classical
  have hmin := OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.min_degree_ge_five
    G hnc hcrit
  have hexcess := sum_degree_excess_eq_three G hcard hedges hmin
  let S := lowVertices G
  let H := highVertices G
  obtain ⟨hd, hu⟩ : Disjoint S H ∧ S ∪ H = Finset.univ := low_high_partition G hmin
  have hcards : S.card + H.card = 11 := low_high_card_add G hcard hmin
  have hHne : H.Nonempty := highVertices_nonempty G hexcess
  have hHle : H.card ≤ 3 := highVertices_card_le_three G hexcess
  have hHpos : 0 < H.card := Finset.card_pos.mpr hHne
  have hlow : ∀ v ∈ S, G.degree v = 5 := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hforest : GallaiForestOn G S := critical_low_forest G hnc hcrit
  have hclique_bound : ∀ B ⊆ S, G.IsClique (B : Set V) → B.card ≤ 5 :=
    critical_low_clique_bound G hcrit hHne
  have hdegrees : ∀ v ∈ S,
      5 - H.card ≤ localDegree G S v ∧ localDegree G S v ≤ 5 := by
    intro v hv
    exact low_internal_degree_bounds G hmin hv
  have hmax : ∀ v ∈ S, localDegree G S v ≤ 5 := fun v hv => (hdegrees v hv).2
  have hsums : degreeSum G S + 10 * H.card = 52 + degreeSum G H :=
    low_high_internal_degree_sum G hcard hedges hmin
  have hhigh_bound : ∀ v ∈ H, G.degree v + H.card ≤ 9 := by
    intro v hv
    exact degree_high_add_card_le_nine G hcard hedges hmin hv
  have hcases : H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
  rcases hcases with hH | hH | hH
  · have hS : S.card = 10 := by omega
    have hHzero : degreeSum G H = 0 := degreeSum_eq_zero_of_card_one G hH
    have hsum : degreeSum G S = 42 := by omega
    have hlow_min : ∀ v ∈ S, 4 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    have hshape := forest_ten_degree42_bridge55 hforest hS hsum hlow_min hclique_bound hmax
    exact ore_of_bridge55 G S H hd hu hH hlow hshape
  · have hS : S.card = 9 := by omega
    have hlow_min : ∀ v ∈ S, 3 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    rcases two_vertices_dichotomy G H hH with ⟨hHind, hHzero⟩ | ⟨hHclique, hHtwo⟩
    · have hsum : degreeSum G S = 32 := by omega
      have hshape := forest_nine_degree32_separate45 hforest hS hsum
        hlow_min hclique_bound hmax
      exact ore_of_separate45 G S H hd hu hH hHind hlow hshape
    · have hsum : degreeSum G S = 34 := by omega
      have hshape := forest_nine_degree34_bridge54 hforest hS hsum
        hlow_min hclique_bound hmax
      have hhigh7 : ∀ v ∈ H, G.degree v ≤ 7 := by
        intro v hv
        have hh := hhigh_bound v hv
        omega
      exact (hnc (colorable_of_bridge_and_high_clique G S H hcard hd hu (by omega)
        hlow hhigh7 hHclique (by decide) (by decide) hshape)).elim
  · have hS : S.card = 8 := by omega
    have hhigh : ∀ v ∈ H, G.degree v = 6 :=
      high_degree_eq_six_of_card_three G hcard hedges hmin hH
    have hhigh7 : ∀ v ∈ H, G.degree v ≤ 7 := by
      intro v hv
      rw [hhigh v hv]
      decide
    have hlow_min : ∀ v ∈ S, 2 ≤ localDegree G S v := by
      intro v hv
      have hh := (hdegrees v hv).1
      omega
    have hsum_ge : 22 ≤ degreeSum G S := by omega
    rcases forest_eight_cases hforest hS hsum_ge hlow_min with htree | hsep | hsep
    · have hconn := htree.connected
      have hHclique := three_high_isClique G S H hu hd hS hH hlow hhigh hconn hnc
      have hHsum : degreeSum G H = 6 := by rw [degreeSum_clique hHclique, hH]
      have hsum : degreeSum G S = 28 := by omega
      have hshape := tree_eight_degree28_bridge53 htree hS hsum hclique_bound hmax
      exact (hnc (colorable_of_bridge_and_high_clique G S H hcard hd hu (by omega)
        hlow hhigh7 hHclique (by decide) (by decide) hshape)).elim
    · have hsum : degreeSum G S = 26 := by
        obtain ⟨A, B, hABd, hAB, hAcard, hBcard, hAcl, hBcl, hcross⟩ := hsep
        rw [← hAB, degreeSum_disjoint_union hABd hcross,
          degreeSum_clique hAcl, degreeSum_clique hBcl, hAcard, hBcard]
      have hHsum : degreeSum G H = 4 := by omega
      exact (hnc (colorable_of_separate_three_five G S H hu hd hH hlow hhigh hHsum hsep)).elim
    · have hsum : degreeSum G S = 24 := by
        obtain ⟨A, B, hABd, hAB, hAcard, hBcard, hAcl, hBcl, hcross⟩ := hsep
        rw [← hAB, degreeSum_disjoint_union hABd hcross,
          degreeSum_clique hAcl, degreeSum_clique hBcl, hAcard, hBcard]
      have hHsum : degreeSum G H = 2 := by omega
      exact (hnc (colorable_of_separate_four_four G S H hu hd hH hlow hhigh hHsum hsep)).elim

end P62

theorem OMA.solution : OMA.R_opg_coloring_the_union_of_degenerate_graphs_R1.H2 := by
  intro V _ _ G _ hcard hedges hnc hcrit
  exact P62.critical_eleven_ore G hcard hedges hnc hcrit
end P62_Part_Main
