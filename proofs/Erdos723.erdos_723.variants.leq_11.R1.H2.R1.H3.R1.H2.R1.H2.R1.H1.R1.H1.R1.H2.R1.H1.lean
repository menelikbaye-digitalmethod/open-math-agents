import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases

-- First proof: @avivorly (credit line below; merged as PR 57425 by @b-ionut-r). Shortened by removing the vendored cubic-graph classification library (enumeration table, relabelling and representative lemmas shared with the sibling steps) that this step never uses: only the obstruction for the graph 0x2e69807 is needed here.

-- Credit: @avivorly
namespace WeightSixteenCubicGeometry

open Finset

def together (A : Fin 8 → Fin 111 → Bool) (p : Fin 111) (a b : Fin 8) : Prop :=
  A a p = true ∧ A b p = true

noncomputable def outer (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (a : Fin 8) :
    Finset (Fin 8) := by
  classical
  exact Finset.univ.filter fun b => b ≠ a ∧ ∃ p ∉ S, together A p a b

lemma mem_outer (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (a b : Fin 8) :
    b ∈ outer A S a ↔ b ≠ a ∧ ∃ p ∉ S, together A p a b := by
  classical
  simp [outer]

theorem outer_symm (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (a b : Fin 8) :
    b ∈ outer A S a ↔ a ∈ outer A S b := by
  rw [mem_outer, mem_outer]
  constructor <;> rintro ⟨different, p, outside, on_a, on_b⟩
  · exact ⟨different.symm,p,outside,on_b,on_a⟩
  · exact ⟨different.symm,p,outside,on_b,on_a⟩

theorem outer_irrefl (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (a : Fin 8) :
    a ∉ outer A S a := by simp [mem_outer]

lemma second_row (A : Fin 8 → Fin 111 → Bool) (p : Fin 111)
    (rows : (Finset.univ.filter fun l => A l p = true).card = 2)
    (a : Fin 8) (on_a : A a p = true) : ∃! b, b ≠ a ∧ A b p = true := by
  let here : Finset (Fin 8) := Finset.univ.filter fun r => A r p = true
  have contains_a : a ∈ here := Finset.mem_filter.mpr ⟨Finset.mem_univ _,on_a⟩
  have residual : (here.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem contains_a]
    exact Nat.sub_eq_of_eq_add rows
  obtain ⟨b, represented⟩ := Finset.card_eq_one.mp residual
  have iff_mem (r : Fin 8) : r ∈ here.erase a ↔ r ≠ a ∧ A r p = true := by
    simp [here, Finset.mem_erase, Finset.mem_filter]
  have hb : b ∈ here.erase a := by rw [represented]; exact Finset.mem_singleton_self b
  refine ⟨b,(iff_mem b).mp hb,fun r hr => ?_⟩
  have h := (iff_mem r).mpr hr
  rw [represented] at h
  exact Finset.mem_singleton.mp h

end WeightSixteenCubicGeometry

namespace FiniteSearchMasks

variable {α : Type}

def bitMask (xs : List α) (chosen : α → Bool) : Nat :=
  (xs.zipIdx.map fun (x, i) => if chosen x then 2^i else 0).foldr Nat.lor 0

lemma foldr_or_testBit (words : List Nat) (i : Nat) :
    (words.foldr Nat.lor 0).testBit i = true ↔ ∃ n ∈ words, n.testBit i = true := by
  induction words with
  | nil => simp
  | cons word words ih =>
      change (word ||| words.foldr Nat.lor 0).testBit i = true ↔ _
      simp only [Nat.testBit_lor, Bool.or_eq_true, ih, List.mem_cons]
      constructor
      · intro h
        rcases h with bit | ⟨n, hn, bit⟩
        · exact ⟨word, Or.inl rfl, bit⟩
        · exact ⟨n, Or.inr hn, bit⟩
      · rintro ⟨n, h, bit⟩
        rcases h with rfl | mem
        · exact Or.inl bit
        · exact Or.inr ⟨n, mem, bit⟩

theorem bitMask_testBit (xs : List α) (chosen : α → Bool) (i : Nat) :
    (bitMask xs chosen).testBit i = true ↔ ∃ x, xs[i]? = some x ∧ chosen x = true := by
  rw [bitMask, foldr_or_testBit]
  constructor
  · rintro ⟨n, member, set⟩
    obtain ⟨⟨x,j⟩, hxj, rfl⟩ := List.mem_map.mp member
    cases hx : chosen x with
    | false => simp [hx] at set
    | true =>
      have ji : j = i := by simpa [hx, Nat.testBit_two_pow] using set
      subst j
      exact ⟨x, List.mk_mem_zipIdx_iff_getElem?.mp hxj, hx⟩
  · rintro ⟨x, hx, chosen_x⟩
    refine ⟨2^i, ?_, Nat.testBit_two_pow_self⟩
    apply List.mem_map.mpr
    exact ⟨(x,i), List.mk_mem_zipIdx_iff_getElem?.mpr hx, by simp [chosen_x]⟩

lemma bitMask_getElem_testBit (xs : List α) (chosen : α → Bool) (i : ℕ) (in_list : i < xs.length) :
    (bitMask xs chosen).testBit i = chosen xs[i] := by
  apply Bool.eq_iff_iff.mpr
  rw [bitMask_testBit]
  simp [List.getElem?_eq_getElem in_list]

end FiniteSearchMasks


namespace WeightSixteenCubicGraphs

open Finset FiniteSearchMasks

def rowMasks : List Nat := [0x7f, 0x1f81, 0x3e082, 0x3c2104, 0x1c44208, 0x6488410, 0xa910820, 0xd221040]

def rowMask (v : Nat) : Nat := rowMasks[v]?.getD 0

def countBits : Nat → Nat → Nat
  | 0, _ => 0
  | steps+1, word => if word = 0 then 0 else
    1 + countBits steps (word ^^^ 2^word.log2)

def degree (code v : Nat) : Nat := countBits 7 (code &&& rowMask v)

def edgeIndex (i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * (15-a)/2 + (b-a-1)

def pairs : List (Fin 8 × Fin 8) := [(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (0,7), (1,2), (1,3), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7), (4,5), (4,6), (4,7), (5,6), (5,7), (6,7)]

lemma pairs_size : pairs.length = 28 := rfl

def pairOf (i : Fin 28) : Fin 8 × Fin 8 := pairs[i.val]'(by simpa only [pairs_size] using i.isLt)

def neighbor (v : Fin 8) (i : Fin 28) : Fin 8 :=
  if (pairOf i).1 = v then (pairOf i).2 else (pairOf i).1

def encode (g : Fin 8 → Fin 8 → Bool) : Nat :=
  bitMask pairs (fun (v,w) => g v w)

lemma encode_bit (g : Fin 8 → Fin 8 → Bool) (i : Fin 28) :
    (encode g).testBit i.val = g (pairOf i).1 (pairOf i).2 := by
  unfold encode pairOf
  exact bitMask_getElem_testBit _ _ _ (by simpa only [pairs_size] using i.isLt)

lemma ordered_pair_exists (v w : Fin 8) (different : v ≠ w) :
    ∃ i : Fin 28, pairOf i = (v,w) ∨ pairOf i = (w,v) := by
  have Numeric : ∀ v w : Fin 8, v ≠ w →
      ∃ i : Fin 28, pairOf i = (v,w) ∨ pairOf i = (w,v) := by decide +kernel
  exact Numeric v w different

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

open Finset WeightSixteenCubicGeometry

noncomputable def exteriorGraph
    (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (e : Equiv.Perm (Fin 8))
    (a b : Fin 8) : Bool :=
  decide (e b ∈ outer A S (e a))

lemma exteriorGraph_symm
    (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (e : Equiv.Perm (Fin 8)) :
    ∀ a b, exteriorGraph A S e a b = exteriorGraph A S e b a := by
  intro a b
  apply Bool.eq_iff_iff.mpr
  simpa only [exteriorGraph, decide_eq_true_eq] using outer_symm A S (e a) (e b)

lemma exteriorGraph_loopfree
    (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111)) (e : Equiv.Perm (Fin 8)) :
    ∀ a, exteriorGraph A S e a a = false := by
  intro a
  exact decide_eq_false (outer_irrefl A S (e a))

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

def edges : List (Nat × Nat) :=
  (List.range 8).flatMap fun a => ((List.range 8).filter fun b => a < b).map fun b => (a,b)

def imageOf (packed i : Nat) : Nat := ((packed >>> (3*i)) &&& 7)

def moveWord (word move : Nat) : Nat :=
  (edges.zipIdx.map fun (e,j) =>
    if word.testBit j then 2^edgeIndex (imageOf move e.1) (imageOf move e.2) else 0).foldr Nat.lor 0

def representatives : List Nat := [0x1da9807, 0x2e69807, 0x3569807, 0x35a5807, 0x3da1087, 0xfc02187]

inductive EntryTable where
  | leaf (row : Nat × (Nat × Nat))
  | node (pivot : Nat) (left right : EntryTable)

def valid (record : Nat × (Nat × Nat)) : Bool :=
  decide (((List.range 8).map (imageOf record.2.2)).Nodup) &&
    representatives[record.2.1]? == some (moveWord record.1 record.2.2)

end WeightSixteenCubicGraphs

namespace WeightSixteenCubicGraphs

open FiniteSearchMasks Finset

lemma edgeIndex_comm (a b : Nat) : edgeIndex a b = edgeIndex b a := by
  simp [edgeIndex, min_comm a b, max_comm a b]

lemma index_pairOf : ∀ i : Fin 28, edgeIndex (pairOf i).1.val (pairOf i).2.val = i.val := by
  decide +kernel

end WeightSixteenCubicGraphs


namespace WeightSixteenTripleProjection

open Finset
open WeightSixteenCubicGeometry

theorem free_internal_neighbors (A : Fin 8 → Fin 111 → Bool) (S : Finset (Fin 111))
    (T : Finset (Fin 8)) (degree : ∀ p ∈ S, (Finset.univ.filter fun a => A a p = true).card = 2)
    (rowPairs : ∀ a b, a ≠ b → ∃! p, A a p = true ∧ A b p = true)
    (a : Fin 8) (outsideT : a ∉ T) :
    (S.filter fun p => A a p = true ∧ ∀ b ∈ T, A b p = false).card =
    (Finset.univ.filter fun b => b ≠ a ∧ b ∉ T ∧ ¬ (∃ p ∉ S, A a p = true ∧ A b p = true)).card := by
  classical
  let free := S.filter fun p => A a p = true ∧ ∀ b ∈ T, A b p = false
  let candidates := Finset.univ.filter
    fun b => b ≠ a ∧ b ∉ T ∧ ¬ (∃ p ∉ S, A a p = true ∧ A b p = true)
  have picked (p : Fin 111) (hp : p ∈ free) : ∃! b, b ≠ a ∧ A b p = true :=
    second_row A p (degree p (Finset.mem_filter.mp hp).1) a (Finset.mem_filter.mp hp).2.1
  let other (p : Fin 111) (hp : p ∈ free) := Classical.choose (picked p hp)
  have spec (p : Fin 111) (hp : p ∈ free) :
      (other p hp ≠ a ∧ A (other p hp) p = true) ∧
      ∀ b, b ≠ a ∧ A b p = true → b = other p hp :=
    Classical.choose_spec (picked p hp)
  change free.card = candidates.card
  apply Finset.card_bij other
  · intro p hp
    obtain ⟨inS,ona,off⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne,onb⟩ := (spec p hp).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne,?_,?_⟩
    · intro insideT
      have notOn := off _ insideT
      rw [notOn] at onb
      contradiction
    · rintro ⟨r,outside,hr⟩
      obtain ⟨_,_,unique⟩ := rowPairs a _ ne.symm
      have eq := (unique p ⟨ona,onb⟩).trans (unique r hr).symm
      exact outside (eq ▸ inS)
  · intro p hp q hq equal
    obtain ⟨ne,onb⟩ := (spec p hp).1
    have onq := (spec q hq).1.2
    rw [← equal] at onq
    obtain ⟨_,_,unique⟩ := rowPairs a _ ne.symm
    exact (unique p ⟨(Finset.mem_filter.mp hp).2.1,onb⟩).trans
      (unique q ⟨(Finset.mem_filter.mp hq).2.1,onq⟩).symm
  · intro b hb
    obtain ⟨_,ne,outB,noOuter⟩ := Finset.mem_filter.mp hb
    obtain ⟨p,onBoth,_⟩ := rowPairs a b ne.symm
    have inS : p ∈ S := by
      by_contra outside
      exact noOuter ⟨p,outside,onBoth⟩
    obtain ⟨d,_,unique⟩ := second_row A p (degree p inS) a onBoth.1
    have bd : b = d := unique b ⟨ne,onBoth.2⟩
    have not_in (c : Fin 8) (hc : c ∈ T) : A c p = false := by
      cases val : A c p with
      | false => rfl
      | true =>
        have ca : c ≠ a := fun same => outsideT (same ▸ hc)
        have cb := (unique c ⟨ca,val⟩).trans bd.symm
        exact False.elim (outB (cb ▸ hc))
    have hp : p ∈ free := Finset.mem_filter.mpr ⟨inS,onBoth.1,not_in⟩
    exact ⟨p,hp,((spec p hp).2 b ⟨ne,onBoth.2⟩).symm⟩

end WeightSixteenTripleProjection


namespace WeightSixteenSaturatedColumn

open Finset
open scoped BigOperators

theorem saturated_column {R P : Type} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]
    (M : R → P → Bool) (pointCount : Fintype.card P = 111)
    (rowSize : ∀ l, (Finset.univ.filter fun q => M l q = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (p : P) (onSize : (Finset.univ.filter fun l => M l p = true).card = 11) :
    ∀ q, p ≠ q → ∃! l, M l p = true ∧ M l q = true := by
  let on := Finset.univ.filter fun l => M l p = true
  let ray (l : R) := (Finset.univ.filter fun q => M l q = true).erase p
  let covered := on.biUnion ray
  let other : Finset P := Finset.univ.erase p
  have rays_disjoint : (on : Set R).PairwiseDisjoint ray := by
    intro a ha b hb different
    change Disjoint (ray a) (ray b)
    rw [Finset.disjoint_left]
    intro q qa qb
    obtain ⟨ne,in_a⟩ := Finset.mem_erase.mp qa
    obtain ⟨_,in_b⟩ := Finset.mem_erase.mp qb
    exact different (columnPairs p q ne.symm a b
      (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2 (Finset.mem_filter.mp in_a).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2 (Finset.mem_filter.mp in_b).2)
  have ray_size (l : R) (hl : l ∈ on) : (ray l).card = 10 := by
    change ((Finset.univ.filter fun q => M l q = true).erase p).card = 10
    have on_l : p ∈ Finset.univ.filter (fun q => M l q = true) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2⟩
    rw [Finset.card_erase_of_mem on_l,rowSize]
  have matched : covered.card = 110 := by
    change (on.biUnion ray).card = 110
    rw [Finset.card_biUnion rays_disjoint,Finset.sum_congr rfl ray_size,Finset.sum_const,Nat.nsmul_eq_mul]
    change (Finset.univ.filter fun l => M l p = true).card * 10 = 110
    rw [onSize]
  have other_size : other.card = 110 := by
    change ((Finset.univ : Finset P).erase p).card = 110
    rw [Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ,pointCount]
  have subset : covered ⊆ other := by
    intro q hq
    obtain ⟨l,_,loc⟩ := Finset.mem_biUnion.mp hq
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp loc).1,Finset.mem_univ _⟩
  have full : covered = other := by
    apply Finset.eq_of_subset_of_card_le subset
    rw [other_size,matched]
  intro q ne
  have elsewhere : q ∈ other := Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩
  have some_ray : q ∈ covered := full.symm ▸ elsewhere
  obtain ⟨l,hl,present⟩ := Finset.mem_biUnion.mp some_ray
  have lp := (Finset.mem_filter.mp hl).2
  have lq := (Finset.mem_filter.mp (Finset.mem_erase.mp present).2).2
  exact ⟨l,⟨lp,lq⟩,fun m hm => columnPairs p q ne m l hm.1 hm.2 lp lq⟩

lemma count_incidence_sum {X Y : Type} [Fintype X] [Fintype Y]
    (P : X ⊕ Y → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = (Finset.univ.filter fun x => P (.inl x)).card +
      (Finset.univ.filter fun y => P (.inr y)).card := by
  have same : Finset.univ.filter P = (Finset.univ.filter fun x => P (.inl x)).disjSum
      (Finset.univ.filter fun y => P (.inr y)) := by
    ext l
    cases l <;> simp [Finset.mem_filter]
  rw [same,Finset.card_disjSum]

theorem free_points_on_heavy_line
    (M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool) (S : Finset (Fin 111))
    (rows : ∀ l, (Finset.univ.filter fun p => M l p = true).card = 11)
    (columnPairs : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (inside : ∀ p ∈ S, (Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 2 ∧
      (Finset.univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 9)
    (q : Fin 111) (hq : q ∉ S) (a : Fin 8) :
    let onQ := Finset.univ.filter fun b : Fin 8 => M (.inl b) q = true
    let free := S.filter fun p => M (.inl a) p = true ∧ ∀ b ∈ onQ, M (.inl b) p = false
    free.card ≤ (Finset.univ.filter fun b : Fin 72 => M (.inr b) q = true).card := by
  classical
  let onQ := Finset.univ.filter fun b : Fin 8 => M (.inl b) q = true
  let free := S.filter fun p => M (.inl a) p = true ∧ ∀ b ∈ onQ, M (.inl b) p = false
  let B := Finset.univ.filter fun b : Fin 72 => M (.inr b) q = true
  have exists_line (p : Fin 111) (hp : p ∈ free) : ∃ b ∈ B, M (.inr b) p = true := by
    obtain ⟨inS,_,off⟩ := Finset.mem_filter.mp hp
    have degree : (Finset.univ.filter fun l => M l p = true).card = 11 := by
      rw [count_incidence_sum, (inside p inS).1, (inside p inS).2]
    have ne : p ≠ q := fun equal => hq (equal ▸ inS)
    obtain ⟨l,left,_⟩ := saturated_column M (Fintype.card_fin 111) rows columnPairs p degree q ne
    cases l with
    | inl b =>
      have found : b ∈ onQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,left.2⟩
      exact False.elim (Bool.noConfusion ((off b found).symm.trans left.1))
    | inr b =>
      exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,left.2⟩,left.1⟩
  let f (p : ↥free) : ↥B := ⟨Classical.choose (exists_line p.val p.property),
    (Classical.choose_spec (exists_line p.val p.property)).1⟩
  have known (p : ↥free) : M (.inr (f p).val) p.val = true :=
    (Classical.choose_spec (exists_line p.val p.property)).2
  have injective : Function.Injective f := by
    intro p t equality
    apply Subtype.ext
    by_contra ne
    have ap := ((Finset.mem_filter.mp p.property).2).1
    have at' := ((Finset.mem_filter.mp t.property).2).1
    have bp := known p
    have bt := known t
    rw [← equality] at bt
    have wrong := columnPairs p.val t.val ne (.inl a) (.inr (f p).val) ap at' bp bt
    cases wrong
  exact Finset.card_le_card_of_injective injective

end WeightSixteenSaturatedColumn


namespace WeightSixteenTripleNumerics

open Finset
open WeightSixteenCubicGraphs

def adj (r : Nat) (a b : Fin 8) : Bool :=
  decide (a ≠ b) && r.testBit (edgeIndex a.val b.val)

def CanHold (G : Fin 8 → Fin 8 → Bool) (T : Finset (Fin 8)) : Prop :=
  T.card = 3 ∧
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → G a b = true) ∧
    ∀ a ∉ T, (Finset.univ.filter fun b => b ≠ a ∧ b ∉ T ∧ G a b = false).card ≤ 2

instance (G : Fin 8 → Fin 8 → Bool) (T : Finset (Fin 8)) : Decidable (CanHold G T) := by
  unfold CanHold
  infer_instance

lemma recover_adjacency (G : Fin 8 → Fin 8 → Bool) (symm : ∀ a b, G a b = G b a)
    (loop : ∀ a, G a a = false) : adj (encode G) = G := by
  funext a b
  by_cases equal : a = b
  · subst b
    simp [adj,loop a]
  obtain ⟨x,shape⟩ := ordered_pair_exists a b equal
  have bit := encode_bit G x
  have at_index := index_pairOf x
  have index : edgeIndex a.val b.val = x.val := by
    rcases shape with ab | ba
    · simpa only [ab] using at_index
    · rw [edgeIndex_comm]
      simpa only [ba] using at_index
  change (decide (a ≠ b) && (encode G).testBit (edgeIndex a.val b.val)) = G a b
  rw [index]
  simp only [equal,ne_eq,not_false_eq_true,decide_true,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [bit]
  rcases shape with ab | ba
  · simp [ab]
  · simpa only [ba] using (show G b a = true ↔ G a b = true by rw [symm b a])

end WeightSixteenTripleNumerics


namespace WeightSixteenTripleNumerics

open Finset WeightSixteenCubicGraphs

lemma cardinal_relabel {X Y : Type} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (P : Y → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x => P (e x)).card = (Finset.univ.filter P).card := by
  have mapped := Finset.filter_map (s := Finset.univ) (p := P) (f := e.toEmbedding)
  rw [Finset.map_univ_equiv] at mapped
  rw [mapped, Finset.card_map]
  rfl

theorem geometry_allows_triangle (M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool) (S : Finset (Fin 111))
    (rows : ∀ l, (Finset.univ.filter fun p => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (cols : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (inside : ∀ p ∈ S, (Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 2 ∧
      (Finset.univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 9)
    (outside : ∀ p ∉ S, 2 * (Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true).card +
      (Finset.univ.filter fun b : Fin 72 => M (.inr b) p = true).card = 8)
    (e : Equiv.Perm (Fin 8)) (q : Fin 111) (hq : q ∉ S)
    (triple : (Finset.univ.filter fun a : Fin 8 => M (.inl a) q = true).card = 3) :
    CanHold (exteriorGraph (fun a p => M (.inl a) p) S e)
      (Finset.univ.filter fun a => M (.inl (e a)) q = true) := by
  classical
  let A (a : Fin 8) (p : Fin 111) := M (.inl a) p
  let R (a : Fin 8) (p : Fin 111) := A (e a) p
  let T := Finset.univ.filter fun a => R a q = true
  let original := Finset.univ.filter fun a => A a q = true
  let G := exteriorGraph A S e
  have T_iff (a : Fin 8) : a ∈ T ↔ R a q = true := by simp [T]
  have orig_iff (a : Fin 8) : a ∈ original ↔ A a q = true := by simp [original]
  have lead (a b : Fin 8) (ne : a ≠ b) :
      G a b = true ↔ ∃ p ∉ S, R a p = true ∧ R b p = true := by
    have distinct : e b ≠ e a := fun same => ne (e.injective same).symm
    simp [G,exteriorGraph,WeightSixteenCubicGeometry.mem_outer,distinct,R,
      WeightSixteenCubicGeometry.together]
  have B_count : (Finset.univ.filter fun b : Fin 72 => M (.inr b) q = true).card = 2 := by
    have count := outside q hq
    rw [triple] at count
    omega
  refine ⟨(cardinal_relabel e (fun a => A a q = true)).trans triple,?_,?_⟩
  · intro a ha b hb distinct
    exact (lead a b distinct).mpr ⟨q,hq,(T_iff a).mp ha,(T_iff b).mp hb⟩
  · intro a ha
    have degree (p : Fin 111) (hp : p ∈ S) : (Finset.univ.filter fun a => R a p = true).card = 2 :=
      (cardinal_relabel e (fun b => A b p = true)).trans (inside p hp).1
    have shares (a b : Fin 8) (distinct : a ≠ b) : ∃! p, R a p = true ∧ R b p = true :=
      rowPairs (.inl (e a)) (.inl (e b)) (fun same => distinct (e.injective (Sum.inl.inj same)))
    have count := WeightSixteenTripleProjection.free_internal_neighbors R S T degree shares a ha
    have same_candidates :
        (Finset.univ.filter fun b => b ≠ a ∧ b ∉ T ∧ G a b = false) =
        Finset.univ.filter fun b => b ≠ a ∧ b ∉ T ∧ ¬ (∃ p ∉ S, R a p = true ∧ R b p = true) := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      apply and_congr_right
      intro ne
      apply and_congr_right
      intro _
      cases value : G a b with
      | false => simp [← lead a b (Ne.symm ne),value]
      | true => simp [← lead a b (Ne.symm ne),value]
    rw [same_candidates,← count]
    have free :
        (S.filter fun p => R a p = true ∧ ∀ b ∈ T, R b p = false) =
        S.filter fun p => A (e a) p = true ∧ ∀ b ∈ original, A b p = false := by
      ext p
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro _
      apply and_congr_right
      intro _
      constructor
      · intro prop b hb
        obtain ⟨c,rfl⟩ := e.surjective b
        exact prop c ((T_iff c).mpr ((orig_iff (e c)).mp hb))
      · intro prop b hb
        exact prop (e b) ((orig_iff (e b)).mpr ((T_iff b).mp hb))
    rw [free,← B_count]
    exact WeightSixteenSaturatedColumn.free_points_on_heavy_line M S rows cols inside q hq (e a)

end WeightSixteenTripleNumerics


namespace WeightSixteenTripleNumerics

open Finset WeightSixteenCubicGraphs

lemma word_model_syntax (M : Fin 8 ⊕ Fin 72 → Fin 111 → Bool) (S : Finset (Fin 111))
    (e : Equiv.Perm (Fin 8)) :
    encode (fun a b => decide (b ≠ a ∧ ∃ p ∉ S, M (.inl (e a)) p = true ∧ M (.inl (e b)) p = true)) =
      encode (exteriorGraph (fun a p => M (.inl a) p) S e) := by
  congr 1
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,exteriorGraph,WeightSixteenCubicGeometry.mem_outer,
    WeightSixteenCubicGeometry.together]
  exact and_congr (not_congr e.injective.eq_iff.symm) Iff.rfl

end WeightSixteenTripleNumerics


namespace WeightSixteenTripleTriangleObstruction

open Finset WeightSixteenSaturatedColumn
open WeightSixteenCubicGraphs WeightSixteenTripleNumerics

abbrev Lines := Fin 8 ⊕ Fin 72
abbrev Points := Fin 111

def heavyAt (M : Lines → Points → Bool) (p : Points) : Finset (Fin 8) :=
  univ.filter fun a => M (.inl a) p = true

def lightAt (M : Lines → Points → Bool) (p : Points) : Finset (Fin 72) :=
  univ.filter fun b => M (.inr b) p = true

lemma mem_heavyAt {M : Lines → Points → Bool} {p : Points} {a : Fin 8} :
    a ∈ heavyAt M p ↔ M (.inl a) p = true := by simp [heavyAt]

theorem free_points_count (M : Lines → Points → Bool) (S : Finset Points)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (unique : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (inside : ∀ p ∈ S, (heavyAt M p).card = 2 ∧ (lightAt M p).card = 9)
    (q : Points) (external : q ∉ S) (T : Finset Points) (in_code : T ⊆ S)
    (off_heavy : ∀ p ∈ T, Disjoint (heavyAt M p) (heavyAt M q))
    (pair_heavy : ∀ p ∈ T, ∀ r ∈ T, p ≠ r →
      ∃ a, a ∈ heavyAt M p ∧ a ∈ heavyAt M r) :
    T.card ≤ (lightAt M q).card := by
  classical
  have neighbor (p : Points) (hp : p ∈ T) : ∃ b ∈ lightAt M q, M (.inr b) p = true := by
    have degree : (univ.filter fun l => M l p = true).card = 11 := by
      rw [count_incidence_sum]
      change (heavyAt M p).card + (lightAt M p).card = 11
      rw [(inside p (in_code hp)).1,(inside p (in_code hp)).2]
    have different : p ≠ q := fun equal => external (equal ▸ in_code hp)
    obtain ⟨l,⟨throughP,throughQ⟩,_⟩ :=
      saturated_column M (Fintype.card_fin 111) rows unique p degree q different
    cases l with
    | inl a =>
      exact (Finset.disjoint_left.mp (off_heavy p hp) (mem_heavyAt.mpr throughP)
        (mem_heavyAt.mpr throughQ)).elim
    | inr b => exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,throughQ⟩,throughP⟩
  let f (p : ↥T) : ↥(lightAt M q) :=
    ⟨Classical.choose (neighbor p.val p.property),(Classical.choose_spec (neighbor p.val p.property)).1⟩
  have at_point (p : ↥T) : M (.inr (f p).val) p.val = true :=
    (Classical.choose_spec (neighbor p.val p.property)).2
  have injective : Function.Injective f := by
    intro p r equal
    apply Subtype.ext
    by_contra different
    obtain ⟨a,hp,hr⟩ := pair_heavy p.val p.property r.val r.property different
    have hit := at_point r
    rw [← equal] at hit
    have equ := unique p.val r.val different (.inl a) (.inr (f p).val)
      (mem_heavyAt.mp hp) (mem_heavyAt.mp hr) (at_point p) hit
    cases equ
  exact Finset.card_le_card_of_injective injective

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 6000 in
private lemma only_external_triple : ∀ T : Finset (Fin 8),
    CanHold (adj 0x2e69807) T → T = {4,5,6} := by decide +kernel

/-- The three internal intersections of heavy rows 1, 2, 3 require distinct
two-secants through the exterior triple, which only has room for two. -/
theorem graph_2e69807_excluded
    (M : Lines → Points → Bool) (S : Finset Points)
    (rows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (rowPairs : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (unique : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (inside : ∀ p ∈ S, (heavyAt M p).card = 2 ∧ (lightAt M p).card = 9)
    (outside : ∀ p ∉ S, 2 * (heavyAt M p).card + (lightAt M p).card = 8)
    (e : Equiv.Perm (Fin 8))
    (shape : encode (exteriorGraph (fun a p => M (.inl a) p) S e) = 0x2e69807)
    (q : Points) (external : q ∉ S) (triple : (heavyAt M q).card = 3) : False := by
  let A (a : Fin 8) (p : Points) := M (.inl a) p
  let g := exteriorGraph A S e
  let support (p : Points) := univ.filter fun a : Fin 8 => A (e a) p = true
  have support_mem {p : Points} {a : Fin 8} : a ∈ support p ↔ A (e a) p = true := by
    simp [support]
  have graph : g = adj 0x2e69807 := by
    have recovered := recover_adjacency g (exteriorGraph_symm A S e) (exteriorGraph_loopfree A S e)
    rw [show encode g = 0x2e69807 from shape] at recovered
    exact recovered.symm
  have triangle : support q = {4,5,6} := by
    have valid := geometry_allows_triangle M S rows rowPairs unique inside outside e q external triple
    change CanHold g (support q) at valid
    rw [graph] at valid
    exact only_external_triple _ valid
  have locate (a b : Fin 8) (different : a ≠ b) (notEdge : adj 0x2e69807 a b = false) :
      ∃ p ∈ S, support p = {a,b} := by
    obtain ⟨p,⟨ha,hb⟩,_⟩ := rowPairs (.inl (e a)) (.inl (e b))
      (fun same => different (e.injective (Sum.inl.inj same)))
    have code : p ∈ S := by
      by_contra off
      have apart : e b ≠ e a := fun same => different (e.injective same).symm
      have present : g a b = true := by
        simp only [g,exteriorGraph,decide_eq_true_eq,WeightSixteenCubicGeometry.mem_outer,
          WeightSixteenCubicGeometry.together]
        exact ⟨apart,p,off,ha,hb⟩
      rw [graph,notEdge] at present
      cases present
    have two : (support p).card = 2 :=
      (cardinal_relabel e (fun a => A a p = true)).trans (inside p code).1
    have included : ({a,b} : Finset (Fin 8)) ⊆ support p := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | memberB
      · exact support_mem.mpr ha
      · obtain rfl := Finset.mem_singleton.mp memberB
        exact support_mem.mpr hb
    refine ⟨p,code,(Finset.eq_of_subset_of_card_le included ?_).symm⟩
    rw [two,Finset.card_pair different]
  obtain ⟨p12,h12,e12⟩ := locate 1 2 (by decide) (by decide)
  obtain ⟨p13,h13,e13⟩ := locate 1 3 (by decide) (by decide)
  obtain ⟨p23,h23,e23⟩ := locate 2 3 (by decide) (by decide)
  have d12_13 : p12 ≠ p13 := by
    intro same
    exact (by decide : ({1,2} : Finset (Fin 8)) ≠ {1,3}) (e12.symm.trans ((congrArg support same).trans e13))
  have d12_23 : p12 ≠ p23 := by
    intro same
    exact (by decide : ({1,2} : Finset (Fin 8)) ≠ {2,3}) (e12.symm.trans ((congrArg support same).trans e23))
  have d13_23 : p13 ≠ p23 := by
    intro same
    exact (by decide : ({1,3} : Finset (Fin 8)) ≠ {2,3}) (e13.symm.trans ((congrArg support same).trans e23))
  let T : Finset Points := {p12,p13,p23}
  have in_code : T ⊆ S := by
    intro p hp
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have contained {p : Points} (hp : p ∈ T) : support p ⊆ ({1,2,3} : Finset (Fin 8)) := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [e12]; decide
    · rw [e13]; decide
    · rw [e23]; decide
  have off (p : Points) (hp : p ∈ T) : Disjoint (heavyAt M p) (heavyAt M q) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨b,rfl⟩ := e.surjective a
    have hp' := contained hp (support_mem.mpr (mem_heavyAt.mp ha))
    have hq' : b ∈ ({4,5,6} : Finset (Fin 8)) := triangle ▸ support_mem.mpr (mem_heavyAt.mp hb)
    exact (Finset.disjoint_left.mp (by decide : Disjoint ({1,2,3} : Finset (Fin 8)) {4,5,6}) hp' hq')
  have shared (p : Points) (hp : p ∈ T) (r : Points) (hr : r ∈ T) (_ : p ≠ r) :
      ∃ a, a ∈ heavyAt M p ∧ a ∈ heavyAt M r := by
    have intersect : ¬ Disjoint (support p) (support r) := by
      intro disjoint
      have together : support p ∪ support r ⊆ ({1,2,3} : Finset (Fin 8)) := union_subset (contained hp) (contained hr)
      have card := Finset.card_le_card together
      rw [Finset.card_union_of_disjoint disjoint] at card
      have size (b : Points) (hb : b ∈ T) : (support b).card = 2 :=
        (cardinal_relabel e (fun a => A a b = true)).trans (inside b (in_code hb)).1
      rw [size p hp,size r hr] at card
      exact (by decide : ¬ (2 + 2 ≤ ({1,2,3} : Finset (Fin 8)).card)) card
    obtain ⟨a,ha,hb⟩ := Finset.not_disjoint_iff.mp intersect
    exact ⟨e a,mem_heavyAt.mpr (support_mem.mp ha),mem_heavyAt.mpr (support_mem.mp hb)⟩
  have count := free_points_count M S rows unique inside q external T in_code off shared
  have size : T.card = 3 := by simp [T,d12_13,d12_23,d13_23]
  rw [size] at count
  have light := outside q external
  rw [triple] at light
  omega

end WeightSixteenTripleTriangleObstruction


theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨M,S,_,rows,_,_,inside,outside,rowPairs,cols,_,tripleCount,e,word⟩
  let triples := Finset.univ.filter fun p : Fin 111 => p ∉ S ∧
      (Finset.univ.filter fun a : Fin 8 => M (.inl a) p = true).card = 3
  have count : triples.card = 1 := tripleCount
  have present : 0 < triples.card := by rw [count]; decide
  obtain ⟨q,hq⟩ := Finset.card_pos.mp present
  obtain ⟨_,off,three⟩ := Finset.mem_filter.mp hq
  have shape :
      WeightSixteenCubicGraphs.encode
        (WeightSixteenCubicGraphs.exteriorGraph (fun a p => M (.inl a) p) S e) = 0x2e69807 := by
    rw [← WeightSixteenTripleNumerics.word_model_syntax]
    exact word
  exact WeightSixteenTripleTriangleObstruction.graph_2e69807_excluded
    M S rows rowPairs cols inside outside e shape q off three
