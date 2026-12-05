import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1

import Mathlib

/-! No six-point star cover. Combines the indexing proof with the partition-count reduction of avivorly (PR 35905, adapted from MrSeizy, PR 2033) and the two finite certificates of sturdy4days (PRs 9885 and 10365). The star-cover reduction is from PR 30351 and the catalogue conventions from PR 35915. -/

namespace StarIndex

private def isPerfectMatching (L : Finset (Fin 111)) (M : Finset (Finset (Fin 111))) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ L ∧ e.card = 2) ∧
    ∀ l ∈ L, ∃! e, e ∈ M ∧ l ∈ e

private def isExteriorLabel (L : Finset (Fin 111)) (C : Finset (Finset (Finset (Fin 111)))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, isPerfectMatching L M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N

private def HasStarCover : Prop :=
  ∃ L : Finset (Fin 111), L.card = 6 ∧
    ∃ stars : ↥(L.powersetCard 2) → Fin 6 → Finset (Finset (Finset (Finset (Fin 111)))),
      (∀ e i C, C ∈ stars e i → isExteriorLabel L C ∧ ∀ M ∈ C, e.val ∉ M) ∧
      (∀ e i M, isPerfectMatching L M → e.val ∉ M → ∃! C, C ∈ stars e i ∧ M ∈ C) ∧
      (∀ e C, isExteriorLabel L C → (∀ M ∈ C, e.val ∉ M) → ∃! i, C ∈ stars e i) ∧
      ∀ e f, e ≠ f → ∀ i j, (stars e i ∩ stars f j).card ≤ 1

private def PackedCover : Prop :=
  (
    let allowed (g : Fin 15) (p : Fin 60) := (0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000:Nat).testBit (60 * g.val + p.val) = true
    let required (g m : Fin 15) := (0x1fedbef6efdbf6f77bf5bff76df7edf6fdf6df8fffe3fff8fffe3fff8:Nat).testBit (15 * g.val + m.val) = true
    let endpoint (p : Fin 60) (m : Fin 15) := (0x5000600220014008400880208011000a000c01040108011000a0202020401080110201020200840088005000604020404040804100220014200410081010082008400888008801040202040208011000a000c80044008401040201040108011000a400240042008201020202040108011:Nat).testBit (15 * p.val + m.val) = true
    ∃ s : Fin 15 → Fin 6 → Finset (Fin 60),
      (∀ g i p,p ∈ s g i → allowed g p) ∧
      (∀ g i m,required g m → ∃! p, p ∈ s g i ∧ endpoint p m) ∧
      (∀ g p,allowed g p → ∃! i, p ∈ s g i) ∧
      ∀ g h i j, g ≠ h → (s g i ∩ s h j).card ≤ 1)

def H1 : Prop := HasStarCover → PackedCover

def H2 : Prop := ¬ PackedCover

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro index excluded cover
  exact excluded (index cover)

end StarIndex

namespace CarrierIndex

-- The fixed masks and incidence conventions are from the merged reduction, PR 35915.
open Finset

-- Enumerate the members of the specified finite set for bounded universal checks.
private instance (priority := 2000) catalogueAll {α : Type} (s : Finset α) (p : α → Prop)
    [DecidablePred p] : Decidable (∀ x ∈ s, p x) := Finset.decidableDforallFinset

private abbrev P := Fin 111
private def base : Finset P := ([0,1,2,3,4,5] : List P).toFinset
private def pairAt : Fin 15 → Finset P := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]
private def matchingAt : Fin 15 → Finset (Finset P) := ![{pairAt 0, pairAt 14, pairAt 9}, {pairAt 0, pairAt 10, pairAt 13}, {pairAt 0, pairAt 11, pairAt 12}, {pairAt 1, pairAt 14, pairAt 6}, {pairAt 1, pairAt 13, pairAt 7}, {pairAt 1, pairAt 12, pairAt 8}, {pairAt 14, pairAt 2, pairAt 5}, {pairAt 11, pairAt 2, pairAt 7}, {pairAt 10, pairAt 2, pairAt 8}, {pairAt 13, pairAt 3, pairAt 5}, {pairAt 11, pairAt 3, pairAt 6}, {pairAt 3, pairAt 8, pairAt 9}, {pairAt 12, pairAt 4, pairAt 5}, {pairAt 10, pairAt 4, pairAt 6}, {pairAt 4, pairAt 7, pairAt 9}]
private def labelAt : Fin 60 → Finset (Finset (Finset P)) := ![{matchingAt 0, matchingAt 4}, {matchingAt 0, matchingAt 5}, {matchingAt 0, matchingAt 7}, {matchingAt 0, matchingAt 8}, {matchingAt 0, matchingAt 9}, {matchingAt 0, matchingAt 10}, {matchingAt 0, matchingAt 12}, {matchingAt 0, matchingAt 13}, {matchingAt 1, matchingAt 3}, {matchingAt 1, matchingAt 5}, {matchingAt 1, matchingAt 6}, {matchingAt 1, matchingAt 7}, {matchingAt 1, matchingAt 10}, {matchingAt 1, matchingAt 11}, {matchingAt 1, matchingAt 12}, {matchingAt 1, matchingAt 14}, {matchingAt 2, matchingAt 3}, {matchingAt 2, matchingAt 4}, {matchingAt 2, matchingAt 6}, {matchingAt 2, matchingAt 8}, {matchingAt 2, matchingAt 9}, {matchingAt 11, matchingAt 2}, {matchingAt 13, matchingAt 2}, {matchingAt 14, matchingAt 2}, {matchingAt 3, matchingAt 7}, {matchingAt 3, matchingAt 8}, {matchingAt 3, matchingAt 9}, {matchingAt 11, matchingAt 3}, {matchingAt 12, matchingAt 3}, {matchingAt 14, matchingAt 3}, {matchingAt 4, matchingAt 6}, {matchingAt 4, matchingAt 8}, {matchingAt 10, matchingAt 4}, {matchingAt 11, matchingAt 4}, {matchingAt 12, matchingAt 4}, {matchingAt 13, matchingAt 4}, {matchingAt 5, matchingAt 6}, {matchingAt 5, matchingAt 7}, {matchingAt 5, matchingAt 9}, {matchingAt 10, matchingAt 5}, {matchingAt 13, matchingAt 5}, {matchingAt 14, matchingAt 5}, {matchingAt 10, matchingAt 6}, {matchingAt 11, matchingAt 6}, {matchingAt 13, matchingAt 6}, {matchingAt 14, matchingAt 6}, {matchingAt 7, matchingAt 9}, {matchingAt 11, matchingAt 7}, {matchingAt 12, matchingAt 7}, {matchingAt 13, matchingAt 7}, {matchingAt 8, matchingAt 9}, {matchingAt 10, matchingAt 8}, {matchingAt 12, matchingAt 8}, {matchingAt 14, matchingAt 8}, {matchingAt 13, matchingAt 9}, {matchingAt 14, matchingAt 9}, {matchingAt 10, matchingAt 12}, {matchingAt 10, matchingAt 14}, {matchingAt 11, matchingAt 12}, {matchingAt 11, matchingAt 13}]
private def matching (M : Finset (Finset P)) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ base ∧ e.card = 2) ∧
    ∀ l ∈ base, ∃! e, e ∈ M ∧ l ∈ e
private def valid (C : Finset (Finset (Finset P))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, matching M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N


private def allM := Finset.univ.image matchingAt
private def allC := Finset.univ.image labelAt

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem pairOK (g : Fin 15) : pairAt g ∈ base.powersetCard 2 := by
  exact (by decide +kernel : ∀ g, pairAt g ∈ base.powersetCard 2) g

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem mediumOK (j : Fin 15) : matching (matchingAt j) := by
  have cert : ∀ i, (matchingAt i).card = 3 ∧
      (∀ e ∈ matchingAt i, e ⊆ base ∧ e.card = 2) ∧
      ∀ x ∈ base, ∃ e ∈ matchingAt i, x ∈ e ∧
        ∀ f ∈ matchingAt i, x ∈ f → f = e := by decide +kernel
  obtain ⟨a,b,c⟩ := cert j
  refine ⟨a,b, fun x hx => ?_⟩
  obtain ⟨e, he, hx', h⟩ := c x hx
  exact ⟨e, ⟨he,hx'⟩, fun f hf => h f hf.1 hf.2⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem exteriorOK (p : Fin 60) : valid (labelAt p) := by
  have cert : ∀ i, (labelAt i).card = 2 ∧ (labelAt i ⊆ allM) ∧
      ∀ m ∈ labelAt i, ∀ n ∈ labelAt i, m ≠ n → Disjoint m n := by decide +kernel
  obtain ⟨a,b,c⟩ := cert p
  refine ⟨a,fun m hm => ?_,c⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (b hm)
  exact mediumOK j

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem matchComplete {M : Finset (Finset P)} (h : matching M) : M ∈ allM := by
  have hsub : M ⊆ base.powersetCard 2 := fun e he => mem_powersetCard.mpr (h.2.1 e he)
  have hc : M ∈ (base.powersetCard 2).powersetCard 3 := mem_powersetCard.mpr ⟨hsub,h.1⟩
  have cert : ∀ m ∈ (base.powersetCard 2).powersetCard 3,
      (∀ x ∈ base, ∃ e ∈ m, x ∈ e) → m ∈ allM := by decide +kernel
  apply cert M hc
  intro x hx
  obtain ⟨e,he,_⟩ := h.2.2 x hx
  exact ⟨e,he⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem labelComplete {C : Finset (Finset (Finset P))} (h : valid C) :
    ∃ p, labelAt p = C := by
  have hc : C ∈ allM.powersetCard 2 := mem_powersetCard.mpr
    ⟨fun m hm => matchComplete (h.2.1 m hm), h.1⟩
  have cert : ∀ c ∈ allM.powersetCard 2,
      (∀ m ∈ c, ∀ n ∈ c, m ≠ n → Disjoint m n) → c ∈ allC := by decide +kernel
  obtain ⟨p,_,hp⟩ := Finset.mem_image.mp (cert C hc h.2.2)
  exact ⟨p,hp⟩

private def allowed (g : Fin 15) (p : Fin 60) := (0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000:Nat).testBit (60 * g.val + p.val) = true
private def required (g m : Fin 15) := (0x1fedbef6efdbf6f77bf5bff76df7edf6fdf6df8fffe3fff8fffe3fff8:Nat).testBit (15 * g.val + m.val) = true
private def endpoint (p : Fin 60) (m : Fin 15) := (0x5000600220014008400880208011000a000c01040108011000a0202020401080110201020200840088005000604020404040804100220014200410081010082008400888008801040202040208011000a000c80044008401040201040108011000a400240042008201020202040108011:Nat).testBit (15 * p.val + m.val) = true

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem groupInj : ∀ i j, pairAt i = pairAt j → i = j := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem labelInj : ∀ i j, labelAt i = labelAt j → i = j := by decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem tableA : ∀ g p, allowed g p ↔ ∀ m ∈ labelAt p, pairAt g ∉ m := by 
  unfold allowed
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem tableR : ∀ g m, required g m ↔ pairAt g ∉ matchingAt m := by 
  unfold required
  decide +kernel
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem tableE : ∀ p m, endpoint p m ↔ matchingAt m ∈ labelAt p := by 
  unfold endpoint
  decide +kernel

private def pm (L : Finset P) (M : Finset (Finset P)) : Prop :=
  M.card = 3 ∧ (∀ e ∈ M, e ⊆ L ∧ e.card = 2) ∧
    ∀ l ∈ L, ∃! e, e ∈ M ∧ l ∈ e
private def extLabel (L : Finset P) (C : Finset (Finset (Finset P))) : Prop :=
  C.card = 2 ∧ (∀ M ∈ C, pm L M) ∧
    ∀ M ∈ C, ∀ N ∈ C, M ≠ N → Disjoint M N

private lemma moveMem {α β : Type} (e : α ≃ β) (a : α) (s : Finset α) :
    e a ∈ e.finsetCongr s ↔ a ∈ s := Finset.mem_map' e.toEmbedding

private lemma movePM (e : P ≃ P) {L M} (h : pm L M) :
    pm (e.finsetCongr L) (e.finsetCongr.finsetCongr M) := by
  refine ⟨(card_map _).trans h.1, ?_, ?_⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := mem_map.mp hu
    exact ⟨map_subset_map.mpr (h.2.1 t ht).1, (card_map _).trans (h.2.1 t ht).2⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    apply e.finsetCongr.existsUnique_congr_right.mp
    simpa only [Equiv.coe_toEmbedding, moveMem] using h.2.2 x hx

private lemma moveExt (e : P ≃ P) {L C} (h : extLabel L C) :
    extLabel (e.finsetCongr L) (e.finsetCongr.finsetCongr.finsetCongr C) := by
  refine ⟨(card_map _).trans h.1, ?_, ?_⟩
  · intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_map.mp hu
    exact movePM e (h.2.1 m hm)
  · intro u hu v hv huv
    obtain ⟨m,hm,rfl⟩ := mem_map.mp hu
    obtain ⟨n,hn,rfl⟩ := mem_map.mp hv
    exact (disjoint_map _).mpr (h.2.2 m hm n hn (fun eq => huv (eq ▸ rfl)))

private lemma moveBase (L : Finset P) (h : L.card = 6) :
    ∃ e : P ≃ P, e.finsetCongr base = L := by
  classical
  have hb : base.card = 6 := by decide
  let f : ↥base ≃ ↥L := Fintype.equivOfCardEq (by simpa using hb.trans h.symm)
  refine ⟨f.extendSubtype, eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact f.extendSubtype_mem x hx
  · simpa [hb,h] using (show L.card ≤ base.card by omega)

theorem toPacked : StarIndex.H1 := by
  classical
  rintro ⟨L,hL,stars,hvalid,hmedium,hpart,hcross⟩
  obtain ⟨e,rfl⟩ := moveBase L hL
  let E := e.finsetCongr
  let M := E.finsetCongr
  let C := M.finsetCongr
  let group (g : Fin 15) : ↥((E base).powersetCard 2) :=
    ⟨E (pairAt g), mem_powersetCard.mpr
      ⟨map_subset_map.mpr (mem_powersetCard.mp (pairOK g)).1,
        (Finset.card_map _).trans (mem_powersetCard.mp (pairOK g)).2⟩⟩
  let pack (g : Fin 15) (i : Fin 6) :=
    univ.filter fun p : Fin 60 => C (labelAt p) ∈ stars (group g) i
  have packMem g i p : p ∈ pack g i ↔ C (labelAt p) ∈ stars (group g) i := by simp [pack]
  have complete (c : Finset (Finset (Finset P))) (hc : extLabel (E base) c) :
      ∃ p, C (labelAt p) = c := by
    have hb := moveExt e.symm hc
    change extLabel (E.symm (E base)) (C.symm c) at hb
    rw [Equiv.symm_apply_apply] at hb
    obtain ⟨p,hp⟩ := labelComplete hb
    exact ⟨p,(C.eq_symm_apply).mp hp⟩
  have allow g p : allowed g p ↔ ∀ m ∈ C (labelAt p), (group g).val ∉ m := by
    rw [tableA]
    constructor
    · intro h m hm
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hm
      exact fun hx => h t ht ((moveMem E _ _).mp hx)
    · intro h m hm hx
      exact h (M m) ((moveMem M _ _).mpr hm) ((moveMem E _ _).mpr hx)
  refine ⟨pack, ?_, ?_, ?_, ?_⟩
  · intro g i p hp
    exact (allow g p).mpr (hvalid _ i _ ((packMem g i p).mp hp)).2
  · intro g i m hm
    have hreq : (group g).val ∉ M (matchingAt m) :=
      fun hx => (tableR g m).mp hm ((moveMem E _ _).mp hx)
    obtain ⟨c,⟨hc,hm'⟩,hu⟩ := hmedium (group g) i (M (matchingAt m))
      (movePM e (mediumOK m)) hreq
    obtain ⟨p,rfl⟩ := complete c (hvalid _ i c hc).1
    refine ⟨p,⟨(packMem g i p).mpr hc,(tableE p m).mpr ((moveMem M _ _).mp hm')⟩,?_⟩
    intro q hq
    apply labelInj q p
    apply C.injective
    exact hu _ ⟨(packMem g i q).mp hq.1,(moveMem M _ _).mpr ((tableE q m).mp hq.2)⟩
  · intro g p hp
    obtain ⟨i,hi,hu⟩ := hpart (group g) (C (labelAt p)) (moveExt e (exteriorOK p)) ((allow g p).mp hp)
    exact ⟨i,(packMem g i p).mpr hi,fun j hj => hu j ((packMem g j p).mp hj)⟩
  · intro g h i j hgh
    have hne : group g ≠ group h := fun eq => hgh (groupInj g h (E.injective (congrArg Subtype.val eq)))

    apply card_le_one_iff.mpr
    intro p q hp hq
    apply labelInj p q
    apply C.injective
    apply card_le_one_iff.mp (hcross _ _ hne i j)
    · exact mem_inter.mpr ⟨(packMem g i p).mp (mem_inter.mp hp).1,(packMem h j p).mp (mem_inter.mp hp).2⟩
    · exact mem_inter.mpr ⟨(packMem g i q).mp (mem_inter.mp hq).1,(packMem h j q).mp (mem_inter.mp hq).2⟩

end CarrierIndex


/- The exhaustive classification below is due to sturdy4days, PR 10365. -/

namespace EC

structure Tables where
  rows : Bool → Nat → Nat
  point : Bool → Nat → Nat
  disj : Bool → Nat → Nat
  cross : Bool → Nat → Nat

structure State where
  rem : Bool → Nat
  opts : Bool → Nat

def picks (t : Tables) (s : State) (side : Bool) (p : Nat) : Nat :=
  s.opts side &&& t.point side p

def child (t : Tables) (s : State) (side : Bool) (i : Nat) : State :=
  { rem := fun a =>
      if a = side then s.rem a ^^^ (s.rem a &&& t.rows side i) else s.rem a
    opts := fun a =>
      s.opts a &&& (if a = side then t.disj side i else t.cross side i) }

def highBit : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, k, w =>
    let upper := w >>> k
    if upper = 0 then highBit n (k/2) w else k + highBit n (k/2) upper

def pivotIndex (w : Nat) : Nat := highBit 9 256 w

def branches (step : Nat → Nat → Option Nat) : Nat → Nat → Nat → Option Nat
  | 0, pool, cert => if pool = 0 then some cert else none
  | fuel + 1, pool, cert =>
    if pool = 0 then some cert else
    let i := pivotIndex pool
    match step i cert with
    | none => none
    | some remaining => branches step fuel (pool ^^^ (2 ^ i)) remaining

def visit (t : Tables) : Nat → State → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, s, cert =>
    let tag := cert % 128
    let side := decide (60 < tag)
    let p := if side then tag - 61 else tag - 1
    if 0 < tag ∧ tag ≤ 120 ∧ (s.rem side).testBit p = true then
      branches (fun i r => visit t fuel (child t s side i) r) 344
        (picks t s side p) (cert / 128)
    else none

end EC

namespace PlaneData
private def pos0Part : Nat → Nat
  | 0 => 0xe37ae87d8eb7aa87d8eb6b677d8eb7b277d8ef8b667d8eb9b267d8ef8de47d8eb9da47d8eb6ce9798ef8ca9798eb7ce8798eb9ca8798eb6d67798ef7d27798ef8d66798ef9d26798
  | 1 => 0xdb4b67858df4b27858e35b26858e74b26858e36d64858e76d24858eb2b29818db4ae9818eb2b68818df4ae8818ef4b66818eb5b26818eb6d64818ef7d24818e36ae97d8eb6aa97d8
  | 2 => 0xeb7ce48d8eb9ca48d8db3ae9898ef2aa9898df3ae8898e72ae8898ef2b67898db5ae7898ef3b66898ef5aa6898ef7ce4898ef9ca4898e32b29858db4aa9858e32b68858df4aa8858
  | 3 => 0xe37be8799eb9ba8799eb7c67799ef7c27799eb9c66799ef9c26799ef8de5799eb9da5799e32ae98d8eb2aa98d8eb2b678d8df4ae78d8eb3b668d8e35ae68d8e74ae68d8eb5aa68d8
  | 4 => 0xe36b65859e37b25859e37c64859e76c24859eaeb29819db0ae9819eaeb68819df0ae8819eb1b66819ef0b66819eb6b65819eb7b25819eb7c64819ef7c24819e36be9799ef8ba9799
  | 5 => 0xdefb27899df1ae7899e6fb26899e71ae6899e76ae5899ef7aa5899e76be4899ef9ba4899e2eb29859db0aa9859e2eb68859df0aa8859db0b67859df0b27859e31b66859e70b26859
  | 6 => 0xe2eae98d9eaeaa98d9eaeb678d9df0ae78d9e2fb668d9e70ae68d9e37ae58d9eb7aa58d9e37be48d9eb9ba48d9dafaa9899eeeaa9899e6eae8899defaa8899dafb67899eeeb67899
  | 7 => 0xe2fb687dae70ae87daeb1b677daef0b677daef8b657daeb9b257daeb9c647daef9c247daeb3c6979aef3c2979ae35be879ae74be879aeb5c6779aef5c2779aef8d6579aef9d2579a
  | 8 => 0xe35b2585ae74b2585ae35c6485ae74c6485ad2fb2981ad31ae981ad2fb6881ad70ae881aef4b6581aeb5b2581aeb5c6481aef5c2481ae2fb297dae31ae97daeb1aa97daef0aa97da
  | 9 => 0xe35be48dae74be48dacefb2989acf1ae989acefb6889ad6faa889ad6fb2789ad71ae789aef3b6589aef5aa589acf0b2985ad31aa985acf0b6885ad70aa885ad31b6785ad70b2785a
  | 10 => 0xe35ba879be74ba879bdf4c6779bdb5c2779be35c6679be74c6679be36d6579be76d2579bcf0ae98dad2faa98dad2fb678dad70ae78daeb3b658dae35ae58dae74ae58daeb5aa58da
  | 11 => 0xe2eb297dbdb0aa97dbe2eb687dbdf0aa87dbdb0b677dbdf0b277dbe31b667dbe70b267dbe36b657dbe37b257dbe37c647dbe76c247dbe32c6979bdb3c2979bdf3c2879be72c2879b
  | 12 => 0xdb3b6589bdf3b2589be72b2589bdb5aa589bdf3c6489be72c6489bcb0b2981bd2eb2981bcb0b6881bd2eb6881bd31b6681bd70b2681bdb4b6581bdf4b2581bdf4c6481bdb5c2481b
  | 13 => 0xcf0b668dbd70aa68dbe32b658dbdf4aa58dbdf3c248dbe72c248dbe35ba48dbe74ba48dbceeb2989bcb1aa989bceeb6889bd6eaa889bcb1b6789bd6eb2789bcf1b6689bd71aa689b
  | 14 => 0xe76ae57dcef7aa57dce76be47dcef9ba47dcdb3be979cef3ba979cdf3be879ce72be879cdb5be779cef5ba779cef7ce579cef9ca579ccb0aa98dbd2eaa98dbcb0b678dbd2eb678db
  | 15 => 0xd6fb2681cd71ae681cef2b6581cdb5ae581cdb5be481cef5ba481cdafaa97dceeeaa97dce6eae87dcdefaa87dcdafb677dceeeb677dcdefb277dcdf1ae77dce6fb267dce71ae67dc
  | 16 => 0xceeb6885cd6eaa885ccb1b6785cd6eb2785ccf1b6685cd71aa685cdb3b6585cdf3b2585ce72b2585cdb5aa585cdf3c6485ce72c6485ccafb2981ccb1ae981ccafb6881cd6eae881c
  | 17 => 0xeb3c6679def3c2679deb6ce579def8ca579dceeae98dccafaa98dccafb678dcd6eae78dccefb668dcd6faa68dcdf3ae58dce72ae58dcdf3be48dce72be48dcceeb2985ccb1aa985c
  | 18 => 0xeaeb277dddb0ae77dde2fb267dde31ae67ddeb1aa67ddef0aa67dde36ae57ddeb6aa57dde36be47ddef8ba47dde32be879deb3ba879deb2c6779def2c2779ddb4be779def4ba779d
  | 19 => 0xe32b2585ddb4aa585de32c6485ddb3c2485dcb0ae881dd2eae881dd2fb2681dd31ae681deb2b2581ddb4ae581deb2c6481def2c2481ddb4be481def4ba481de2eae87ddeaeaa87dd
  | 20 => 0xceeae889dcafaa889dcafb2789dcb1ae789dcefb2689dcf1ae689ddb3ae589def2aa589ddb3be489def3ba489dcb0aa885dd2eaa885dcb0b2785dd2eb2785dcf0b2685dd31aa685d
  | 21 => 0xcb0ae78ddd2eae78ddcf0ae68ddd2faa68dde32ae58ddeb2aa58dde32be48ddeb3ba48dd
  | _ => 0

def pos0 (i : Nat) : Nat := (pos0Part (i / 16) >>> (36 * (i % 16))) &&& 0xfffffffff
private def pos9Part : Nat → Nat
  | 0 => 0xd319a0488db4960488e2ea1f488db09df488e3199f488e3695f488cb0aa8448d2eaa8448cb0b27448d2eb27448cf0b26448d31aa6448e32b25448db4aa5448e32c64448db3c24448
  | 1 => 0xc2c9a04c8db09204c8e2ea1e4c8db09de4c8e3199e4c8e3695e4c8cb09e3488d2e9e3488cf09a3488e32963488ceea22488cb19e2488cf19a2488db3962488cb0a20488d2ea20488
  | 2 => 0xcec962508cf1922508d2c960508d31920508c2aa1f508c2c9df508e2c95f508e3191f508cf0a1e508d319de508c2a9a34c8e2e9234c8baaa224c8bac9e24c8c6a9a24c8daa9624c8
  | 3 => 0xe2eb1f409db0a9f409e32c5e409db3c1e409caa962588cee922588cb0920588d2e920588c2a99f588e2e91f588cb09de588d2e9de588cf099e588e3295e588d2a963508cf0923508
  | 4 => 0xdb4818489e367d8489ceeb1c449cb1a9c449cf0b1a449d31a9a449e2eb19449db0a99449e32b18449db4a98449cb0aa3409d2eaa3409ceeb22409cb1aa2409cb0b20409d2eb20409
  | 5 => 0xc2a8da4c9c6a89a4c9c2c81a4c9e3179a4c9daa8984c9e367984c9cee8dc489cb181c489cf08da489cf189a489d3181a489e317da489e2e8d9489db0819489e328d8489db3898489
  | 6 => 0xbaa899589e2e799589caa898589e32798589c6a7dc509cf179c509c2a8d9509c6a899509c2c819509e31799509d2a8d8509cec898509d2c818509e2c7d8509baa8dc4c9bac81c4c9
  | 7 => 0xceea2240acb19e240acf19a240adb396240acb0a2040ad2ea2040ad319a040adb496040ae2ea1f40adb09df40ae3199f40ae3695f40abaa7dc589cee79c589c2a7da589cf079a589
  | 8 => 0xceea1c44acb19dc44acf199c44adb395c44acf0a1a44ad319da44ae2ea1944adb09d944ae3199944ae3695944ae32a1844adb49d844acb09e340ad2e9e340acf09a340ae3296340a
  | 9 => 0xc6789950ac2881950ad278d850ace889850ad2881850ae287d850aba78dc4caba881c4cac6681c4cada581c4cac278da4cae258da4cac6789a4cac2881a4cae268d84cada78984ca
  | 10 => 0xca581c58aba77dc58ace589a58ad2581a58ac277da58ae257da58aba789958ac2681958aca789858ace689858ad2681858ae267d858ace58dc50ac677dc50ac278d950ae258d950a
  | 11 => 0xd2aa1a44bd2c9da44be2c99944be3691944bd2a9a340be3292340bcaaa2240bcac9e240bcec9a240bdb392240bd2c9a040bdb492040be2c99f40be3691f40be32a1e40bdb49de40b
  | 12 => 0xb2789a4cbe2879a4cbca78dc48bce68dc48bca881c48bda77dc48bd278da48bce889a48bd2881a48be287da48be268d948bda789948bcaaa1c44bcac9dc44bcec99c44bdb391c44b
  | 13 => 0xaa689958be2679958bce48dc50baa87dc50bb277dc50bce879c50be248d950baa889950bb2789950be2879950baa68dc4cbb2681c4cbda481c4cbda779c4cbe248da4cbaa889a4cb
  | 14 => 0xcac96240ccb192240cc2c99f40cdb091f40ccb0a1e40cd2ea1e40cd3199e40cdb495e40cca481c58baa67dc58bca779c58bce679c58bce489a58bd2481a58be247da58bd2779a58b
  | 15 => 0xc268d948cba889948cc6689948cda589948cd268d848cca889848ccac95c44ccb191c44cd2c95a44cd3191a44cc2c99944cdb091944cd2c99844cdb491844ccb092340cd2e92340c
  | 16 => 0xba48dc4ccba879c4ccc6679c4ccda579c4ccc248da4ccb2589a4ccc6489a4ccc2879a4ccb268984ccda48984ccca58dc48cba87dc48cc667dc48cda57dc48cd258da48cc287da48c
  | 17 => 0xba47dc58cca579c58cc247da58cd2579a58cba489958cc2679958cca489858cd2679858cb257dc50cc647dc50cc248d950cb2589950cc6489950cc2879950cd248d850cd2879850c
  | 18 => 0xcaaa1844ecac9d844ecec99844edb391844ecaa96340ecee92340ecac96040ecb192040ebaaa1f40ebac9df40ec6a99f40edaa95f40eceea1e40ecb19de40ecf199e40edb395e40e
  | 19 => 0xce58da48ec677da48eba78d948eba881948ec6681948eda581948eca78d848ece68d848eca881848eda77d848ecec95a44ecf191a44ebaaa1944ebac9d944ec6a99944edaa95944e
  | 20 => 0xaa58d950eb2581950ec6481950ec6779950ece48d850eaa87d850eb277d850ece879850eaa58da4ceb2581a4cec6481a4cec6779a4ceaa68d84ceb268184ceda48184ceda77984ce
  | 21 => 0xaa57da58ece579a58eba481958eba779958eca481858eaa67d858eca779858ece679858e
  | _ => 0

def pos9 (i : Nat) : Nat := (pos9Part (i / 16) >>> (36 * (i % 16))) &&& 0xfffffffff
private def point9Part : Nat → Nat
  | 0 => 0xffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0x840600404000f0a0c0001d0000304218000440000c4c140400000000fa080400104000c0c00f0000003c005311110000000f5505710000000f314444400000030000000000000005544014000000303c00c03c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0c0f03c030000f03c3c3c0f0000c00c03c0f000000c0c0303003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c000f0c030000030000f0300c0000f0003c3c0c0003c00003c0c0000030000f0f00c00000000000000000030f0003c0f00000c3c0000f0300000c3c0003030000303c00003c00000c3c0000c030000000000000000000f0f0f03c0f000030300c00c0c000000000000000000f03c0300300000303c0c03c0c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000ff000000000000ffc00000000000fff000000000000ff000000000000ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000ff0000000000003fc000000000000ffc00000000000ffc000000000003ffc0000000000000ff000000000000ffc000000000003fc0000000000003ff000000000003fc0000000000003ffc000000000000ffc000000000003ffc00000000003ff000000000000000000000000003ffc0000000000003fffc00000000003ff0000000000003fc00000000000ff00000000000fff00000000000003fc000000000000003ff00000000000fff000000000003ff00000000000fff00000000000ffff000000000003ff000000000000000
  | 2 => 0x300000300c04c88800c01040010400000000000000420003008204848cc003020822198550001c2121214000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004244002462400090048002a8a0000890800661a80000000000000000009d20002a8b8000a604800000e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000848488000b88b00000000000000040912100088a00000000000000000aab22c80015744882082b0000031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500108880880005411144000c00154149c8820200005d048a208c8000000000000000000888202323001212116244404400000000000000210884a61441014a86a229451c404000000000000000300444131010c005000c0902202205002088a8282250c030102228a801700082208222200000000000000088002288888830c0c0c084210a115090142612808100000000000000b4090050104111100000000000000806a2010444440c28282200101500aa6a8a400157508e220a0001145400000000000000000000000000000741511040000003008888a3000c000022882288030000222232200c00000b2232000f00000222828a00300003003003c00000000000000000000a1806c07400c0088181811003c022c090090000f000a1104841000c0c00c00f003c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002860661c8003000000000000000084001808800030912049c400000f0000892124800303003000c003c000
  | 3 => 0x242424060340e0411041202e100b05044141a4280a04403102c402c0a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003044110110000104410141100000c04111055000000411150115000000c05c140500000015404540500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001103000208cd070500000280c8311020280004140700002800208451011230400101c1544109008130340b00000000000000182400110300c020481000b802b005041002c128081409c08000ac00210a00000280cb04420000200702c8a00000280c070280800000402948003000010210a62a2400000252028a00303048120126004822082140420000000000000000048088648062200d4051701404200051420818881200000000000000242409018032380000000000000009024024090a08430280a084092252a90ca0d28212a1
  | _ => 0

def point9 (i : Nat) : Nat := (point9Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def pos14Part : Nat → Nat
  | 0 => 0xe37be34c9eb9ba34c9e76be24c9ef9ba24c9e37c614c9e76c214c9eb7c604c9ef7c204c9eb7cf1449eb9cb1449ef7cf0449ef9cb0449e36d6f449e76d2f449ef8d6e449ef9d2e449
  | 1 => 0xe35ba3549e74ba3549df3c62549e72c62549df4c60549db5c20549e37c5f549e76c1f549e35be3509e74be3509e35c61509e74c61509eb5c60509ef5c20509eb9c5f509ef9c1f509
  | 2 => 0xdb4be05c9ef4ba05c9e36bdf5c9ef8b9f5c9df3be2589e72be2589df3c21589e72c21589e35ba1589e74ba1589df4be0589eb5ba0589e37bdf589eb9b9f589df3c23549e72c23549
  | 3 => 0xeb6ce944bef8ca944beb7ce844beb9ca844beb6d6744bef7d2744bef8d6644bef9d2644be32be35c9eb3ba35c9db3be25c9ef3ba25c9e32c615c9db3c215c9eb2c605c9ef2c205c9
  | 4 => 0xef3a6250bef59e250be35a2150be74a2150bef4a6050beb5a2050bef8a5f50beb9a1f50beb79e34cbeb99a34cbef79e24cbef99a24cbe36a614cbe37a214cbeb6a604cbeb7a204cb
  | 5 => 0xeb79df58beb999f58be32a6354bdf49e354be359a354be749a354bdb3a6254bdf3a2254be72a2254bdb59e254bdb4a6054bdf4a2054be36a5f54be37a1f54beb3a6350beb59e350b
  | 6 => 0xeb29e35cbeb39a35cbef29e25cbef39a25cbe32a215cbdb49e15cbeb2a205cbef49a05cbeb69df5cbef899f5cbe32a6158bdf49e158be359a158be749a158beb2a6058beb59a058b
  | 7 => 0xdafa624cceeea624ccdefa224ccef79624ccdb0a614ccdf0a214cceb2c6944cef2c2944cdb4be944cef4ba944cdf4be844ceb5ba844ceb5c6644cef5c2644ceb6d6544cef7d2544c
  | 8 => 0xcb1a6254cd6ea2254cd719a254cdb596254cdb0a5f54cdf0a1f54cd2fa6350ceb596350cd6fa2250cef596250cd31a6150cd70a2150ceb1a5f50cef0a5f50ceaea634cceb79634cc
  | 9 => 0xeaea1f5cceb199f5ccef099f5cceb695f5cccafa6258cd6f9a258ccb0a6158cd2ea6158cd709a158cdf496158ceaea5f58ceb795f58ccb0a6354cd2ea6354cd709a354cdf496354c
  | 10 => 0xe35ba844de74ba844ddf4c6744ddb5c2744de35c6644de74c6644de36d6544de76d2544dd2f9a35cceb29635cccafa225ccef29625cccb0a215ccd2ea215ccd319a15ccdb49615cc
  | 11 => 0xe31a5f50de70a1f50de2ea634cddf09e34cde709a34cde379634cde6ea224cddf19e24cde719a24cde769624cddb0a604cddf0a204cde32c6944ddb3c2944ddf3c2844de72c2844d
  | 12 => 0xcb0a6058dd2ea6058dd709a058ddf496058de2ea5f58ddf09df58de7099f58de3795f58dcf0a6350dd709e350de3596350de7496350dcf1a6250dd719e250dd31a6050dd70a2050d
  | 13 => 0xceea225cdcb19e25cdcf19a25cddb39625cdcb0a205cdd2ea205cdd319a05cddb49605cde2ea1f5cddb09df5cde3199f5cde3695f5cdceea6258dd6e9e258ddf396258de7296258d
  | 14 => 0xdafa604ceeeea604cedefa204ceef79604cedb3be944eef3ba944edf3be844ee72be844edb5be744eef5ba744eef7ce544eef9ca544ecb09e35cdd2e9e35cdcf09a35cde329635cd
  | 15 => 0xe7199f54ee7695f54ecefa6350ed6f9e350ecf1a6150ed719e150ed6fa2050eef596050ee6fa1f50eef995f50edef9e34cee6f9a34cee6ea214cedf19e14cee719a14cee769614ce
  | 16 => 0xdf396158ee7296158ecafa6058ed6f9a058edef9df58ee6f99f58eceea6354ed6e9e354edf396354ee7296354ecb1a6054ed6ea2054ed719a054edb596054ee6ea1f54edf19df54e
  | 17 => 0xeb3c6644fef3c2644feb6ce544fef8ca544fcaf9e35cecef9a35ceceea215cecb19e15cecf19a15cedb39615cecafa205ceef29605cedaf9df5ceeee9df5ceceea6158ed6e9e158e
  | 18 => 0xdaf9e24cfeee9e24cfe2ea214cfdb09e14cfe319a14cfe369614cfeaea204cfeb19a04cfef09a04cfeb69604cfe32be844feb3ba844feb2c6744fef2c2744fdb4be744fef4ba744f
  | 19 => 0xe3199f54fe3695f54fd2f9e350feb396350fcefa2250fef396250fcf0a2150fd319e150fd2fa2050fef496050fe2fa1f50feb19df50fef09df50fef895f50feae9e34cfe2f9a34cf
  | 20 => 0xeae9df58fe2f99f58fcb09e354fd2e9e354fcf09a354fe3296354fceea2254fcb19e254fcf19a254fdb396254fcb0a2054fd2ea2054fd319a054fdb496054fe2ea1f54fdb09df54f
  | 21 => 0xcaf9e258fcef9a258fcb09e158fd2e9e158fcf09a158fe3296158fd2f9a058feb296058f
  | _ => 0

def pos14 (i : Nat) : Nat := (pos14Part (i / 16) >>> (36 * (i % 16))) &&& 0xfffffffff
private def point14Part : Nat → Nat
  | 0 => 0xfffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 1 => 0xc003c03c0000000c0c03c0c0000000f00f00c0000000f0300c0c000000c0c00c03000000300c0303000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffc00000000000ffff00000000000fff00000000000ffc00000000000fff00000000000ffc000000000000003fc0000000000000fff00000000000ff000000000003fc000000000000ffc00000000003fffc0000000000003ffc00000000000000000000000000ffc00000000003ffc000000000003ff0000000000003ffc0000000000003fc00000000000ffc0000000000003fc000000000003ff000000000000ff00000000000003ffc000000000003ff000000000003ff0000000000003fc000000000000ff000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff000000000000ff000000000000fff000000000003ff000000000000ff000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  | 2 => 0xc2400028a180220c283c0032b0ab8000000000000000a00c000280a0a000000000000000a0ac2800c0a00c109212000262110207031200084444848c48002200c004812440024050000000000000005050d4c00050030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222202800cc000008c88aa02c00000b2c8a2ecbc00022222a8a0ac0000000000000000002320aa0223002200012028823008c8000014213c02c8000449024300a00019435053000000000000000b0b101211ad00f090d0901142400cc4044044411003000000000000000a490904140a00c000000000000004a488880010980c4801408801200022220220008800c8264822000000c514d4c0000500300000000000000050444544404403050c0c4414110311113113004400351105111411003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c00300300000c0003c03030000f000000f03c0000c0000f03030000c0003c0300c000c00003c0c0c000c003c00c00c0000000000000000000f00f000c03c000300c00f0c0f000300003c0c03000300c00300030003c000003003c0003c3c0000c0f0000000000000000000f03c000300c000c3c0000300c000c03c000300c0003003c00c003c00030303c0300f0000f00f00300300000000000000000030300300c030003c0300c0c0300
  | 3 => 0x44c40855014000001405470000000000000001020000044514531400000ca30471150000005113301800010120358a0000000000000000000000000000040d030010b021ac283c00305c3b8420014000a42c00000000000000000004442c0db0110000102104ac145000000000000000004448011501100054551537455044402c0252c20100000000000000100b00920a4088a000000000000000868280c220c4288308882a0880a00000000000000000088810024322000021500151220000051040134210010911400a524000a2a2a008ba0000045400094422048000440018880115000000064130110001800888204800268000a8824a0000500240c000000000000000001111c170000c00004206500009a00048271d0001e0009084164000a00009084ac000a12101c21c00003000000000000000407005012000065870145022000e10514143018000500c06048500005480ac01e000010e6c2828028000e22b00a008800060000000000000000500003028000a0740a02200000a0a525200000002c193060600000011948018000000900780a0880000300aa2220800000508b05011000005000018881100908818000298c0600006220000e81882c024000a0280208000000000000000a00003a3a0ac028282102081084400000000000000a0840a6c158371008228a0c140d040000000000000005030305050530
  | _ => 0

def point14 (i : Nat) : Nat := (point14Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def rowPos (s : Bool) (i : Nat) : Nat := if s then pos14 i else pos9 i

def asRow (w : Nat) : Nat :=
  (1 <<< (w % 64)) ||| (1 <<< ((w >>> 6) % 64)) ||| (1 <<< ((w >>> 12) % 64)) |||
  (1 <<< ((w >>> 18) % 64)) ||| (1 <<< ((w >>> 24) % 64)) ||| (1 <<< ((w >>> 30) % 64))

def row (s : Bool) (i : Nat) : Nat := asRow (rowPos s i)
def rootRow (i : Nat) : Nat := asRow (pos0 i)
def point (s : Bool) (i : Nat) : Nat := if s then point14 i else point9 i
def twoHits (s : Bool) (w : Nat) : Nat :=
  let a := point s (w % 64)
  let b := point s ((w >>> 6) % 64)
  let c := point s ((w >>> 12) % 64)
  let d := point s ((w >>> 18) % 64)
  let e := point s ((w >>> 24) % 64)
  let f := point s ((w >>> 30) % 64)
  let ab := a ||| b
  let de := d ||| e
  (a &&& b) ||| (ab &&& c) ||| (d &&& e) ||| (de &&& f) ||| ((ab ||| c) &&& (de ||| f))

private def disj9Part : Nat → Nat
  | 0 => 0xd28f81002ddcd9eab4dd400212982a3fc7c00d17466e8b16319b6990dff2168c002ba8d000000000000000171f18001ee4eeae6ceb800122687affe3c00e278a4ad6962aeaaae0afff56d0003aaca0000000000000004bf8ff00337b07573a3ec003fec3bda0bc800749f1b1eaa0e9751a730127b8e8001d66100000000000000069e9ec003aaf0a5b1be68003c9c69ce773400aaea2b0691992a2a1a604f57b5000369d20000000000000007ac9c3002dde095a37dd4002978dad258d800dc351b28a7b65991c9d05a2bba800297b10000000000000003b393c001ee50e0f2feb80016b4ebda5b1800ecba003e2fbacec0eee05a7bbe0003c3f0000000000000000717a77ed40044399dab6ce3801031f6a9e963000fd767da2db00043334445d1679c00980000000000000004b7a77cf40030766f83eecb002f0ba6a9eb43005ccaddf80fb000b707114d435d740023000000000000000e5adaa9d0004bb994bf25e7801075ef76b51e0085434791dd20000b7bccd625e79c0100000000000000000cdadaa8d800933666c3b6db40258daf76b59600646a55954d6000338333f40ddd740247000000000000000bab4b376c00994da4bd276540145a7134f6ed00617d685af5900054598f9625d3ac01420000000000000007a4b43b6c00649eab4dd75540298aa2eceed500546ee8b5775000998d55095268f400a9000000000000000353d3b794004aaad6feb59e801165db52d179008514b66fbad0006a64f8f22cae5801050000000000000003b3b347b80054eae6ceb99e40268ba6ed2f960058a4bd6d7ae000ae8a554d533da000aa000000000000000d5c7cdb54000d915955597d80025519db5979008a17b6a7b650006954f82bbaa858019500000000000000096d6dc7a800ae4519164ba6c008661d9f1eae00b2ad6b5af9a000546a8f96f513a0015a000000000000000
  | 1 => 0xd29d00e2599c9dda4b00365545452b374027599647668db400d675d09cfd60025b54542000000000000000d79700e32ee8ee5191003a6e888671ddc0336eeb8a66ddb400e6a5e0acfd74025a369ca0000000000000008cea00cf737b3022fa002ebbfef0cca880361749f0b9eea000751a73422bb801e59d664000000000000000acec0099baafa08ada003a6fc9c0ceb30019eaaea8b4791c00a2a1a6a8a93c037a369d8000000000000000a8ce00b6edded0aab200375697908c39802f9dc350fa8a7800991c9d4aa2b80285a97b40000000000000002c2e007b9ee5e0aa6a0019ed6b60ccb9803b8ecba04be6f800ec0eee0aabb803e03c3f0000000000000000e56566003b30bb99d976c000cc075ed5594003b0fc34701dc0b2c0b7bccd5d5c0026498000000000000000cd65660033b33366dc37c00330f8dad559400b32cea55054c438e038333dd47c0019867000000000000000ba7673000dc3d4dad9564003c4c5a719cdc00cd317d6848d4946704598f94d5c0016c5a000000000000000353737001e30eaad4d63c0007c365d9d9d8003c0f14b64d98dad10a64f8d9968002d4950000000000000008ef2ff00034b3475e2380003fe33e74a3e00047c3d9d3720f245d903721aecb40015e26000000000000000e5cdce00293499b5a7d90000bd3556767a4003b83c15394d569a42059f42afa4002b51d000000000000000bac6c3000dcad0f0a7d90002971da71a4e400cd417dc036f74037d0dda52afa40003f3c0000000000000003e363c000ec1e4a567e900016b2ee75a72400cec2a49366fa646ac0eaa5aefb00016b3a000000000000000d59a990037347399dab6c000cd035beaa6800378cd665da21b34d4303ccd765c0026588000000000000000c79a990033783766f83ec00332f07aeaa6800735cc2cdf803b71cb70733f54dc0019a47000000000000000
  | 2 => 0x3e003b7aca81a4a500e91989571ee7402e6ee89c17493003a647bc0eea5002953ed57060000000000000009600cd36cdcad0550051378aa82d6140346eece82bdd300376037d0dda5003a40ec3f3c000000000000000170019635a94aeae00eb59e512587ac027757916464ad0022bebaae0eff002dedb51247000000000000000d70089a36de8d9440055b5d620a870c025f57e238a6ed002339b6b90dff0028e8b6ba8d0000000000000007b0077af3477075b00b6e23bcdc3bd401eb23775f1b2e002db74d573045001176ba28920000000000000006900aa9d9b9d0b5b00f2627d45479cc02b59a99e52b06001d2b2e1b704f0025f6b945420000000000000003b003b3b9a950e0f00eb40ed574ebd802d3b998a5103e003aded1eee05a002cbe5957410000000000000005300cdb7adea09550055a2dea88d318035bb9ecba1b3e00365991e9d05a003aa85a97b1000000000000000ac00ee6e474b708a0086ee3bcdc0c6803aa6347d3cd6b002db44d54338a003493ad6d58000000000000000ac00ce95a9be90aa008cf5d632b0ca803b196b36cca55001569a63989aa003aa8f6baac0000000000000007a730054f4534ddad9001457c4c5af0cc00dd55157f6849c00d670d594545c0171e289a000000000000000c757004ce3e2375595000d36a8ab719d800d9ec3a1b9e4d8007d107b432d9801659d4650000000000000004b7a00cf70730775e2002e8bfe33b76a003627743d9d3f200075db037114cc01b6c8823000000000000000cdad008d9399337567002f89561bd6764018e99c1695394c0038e30b331e6001b6d56070000000000000007a4b00b6e45649f0a7003702971da72e402ec55417dc0b6c009b7d0dd5508c028eea8390000000000000003b3b007b94654ea5670019896b2eb76e403ae6642a49366c00eeae0ea554cc03ba2a83a000000000000000
  | 3 => 0x4bb9bb8f939000572f3b62bd5400bda52d3b998000b1eaf8ed7d1000000000000000000a2b50e3529ec2157b7974bbb460005b1be6a26fc800bd66d2fba66000b2e9bb9ae6a000000000000000000514f0542979804aa4ceceb56d3000a8b28cd7d8bc004cb9b99793c0007b6a7b65991000000000000000000583ac2dc1a55165ace6ec7a8ec0008ada86ba6fc800c69bb3aaece000d6b5af9a46a000000000000000000942331e0151a95a003b377954344a0067e919887d36002e5e56e3703d00066fa6af9606e004cd36bcea01900000000000000000d6dd4ec3ca340085312f8aa82b0018746eece82b00076cf645f90b700aecb536d5e26000000000000000009799e16f20fb0091749e788807001de5d772e889000db61bb6d4b0b00d765e5966588000000000000000009799c363e837009435adb620a8001de5f57e238a000f943b79eb70700f54dcd359a47000000000000000007973b6b4570d001bd66257c5c50026ceeb9555530009bb59d675d5000459176ba289200000000000000000d1dd8fa3ea07001535a2bea88b0005b5bb9ecba1000af8ed7d1a7b0007b8e9e59d66100000000000000000ecee9d3b34b000da86de78cd0000333b11e3b8fc00091dd2b2c0b7b0093f4a79e659800000000000000000ecee8db3bb3000f80eedb732f000333b196b36cc000954d638e338300b94e9d759a6400000000000000000e6e276cdcbd000da867657c5c0001b8baedcd7140005af5946754590092f493ad6d58000000000000000002e2e795e34e0006a8ad9e87d300039b99793c8f00006fbadad16a6400bbbeae5ad5940000000000000003b003758d4714eae0063d9653078ba401ccd5731ce4bd0018deba0e8e5500135556a8ab0000000000000009600555ccfc2f45100749c76888761c015ccdce32bd6b001c946f047b8f0015d30d6c5a000000000000000
  | 4 => 0xd09090003e0ceeecfcef000322e87affe3c00e278a6e0f8238ea8be0a00000000000000cedcfbe280002aa70f0f0003e0f0e5c3cef0003e3cebda5b1800ecba0b30ac3acec0eee000000000000000f3bf0ee800003f08eb4bb4ec00934372f0b43bc025b07c34342f00e171db3ec3f00094b700000000000000aa619635e52dc00714b47b54004493d370dc3d801350f42c2c3f000fd3f737c37000695d00000000000000559a694f5a574003eb40b3ec009b4cb4bf07c7c0147e0d36c2c300e17c2b5afc3000547b00000000000000956115b2d51ec003b4b0737c00649ceb4d0f4d402b8b06edc3c3005cec3db5743000b98d0000000000000066d8694f6e63400cf0dbbc3c0093773433b6f0c025bfd342d3f800a51b8ec38ed000a7b400000000000000aab58e3529ed0004b0b74c380074ed3c3e6ba0c01c6bf2c12fbc005aaf4fc3f9a0005e6a00000000000000554f3542979a800f0b0b0fc0004bbbc6cfb1ff001175db52d179008517b0ec3ec0006b740000000000000059b58eb51add000707070f800074eecfcef39e002e8ba6ed2f960058aef0fc3bc000be8a0000000000000066dc794aafa28007173775c74300099d976dc70cc001f4cdcc5d3700076749dc9b6d000000000000000000550f3442c2dec404b73774cf0700066dc37cd373000ba4cdccd573000add4d4cd79e00000000000000000022cc780dc1e1cab8eb4bb4ec380007567392f895400e7526e6ee890009d376cf645f0000000000000000002a619605e42de16714b47b5643000b5a7d91788bc00176e5e56e370005d3b6f769b50000000000000000001592690f5817461d59d99e15b1000994bf25e7844005bf76757719000665db61bb6d000000000000000000452415b2d2c2d14c79d99c3539000666c3b6db510007af767757910002cdf943b79e0000000000000000008ad49a31edc1e03
  | 5 => 0x3b73001cc4734fcbd9001c770cc7b04cc00c1731ffc2f49c00f2f0f7b00000000000000554f340003dec4a3b4b0037c47649c5a700348a3f3db06e403c27343fc13b6c00937f0dd0000000000000037d268003c374e9179d00234b9cbfcb4b003c7d054770f74034391e4742ddb400f2f5f0b00000000000000c564140017c2d162cce0037cdfed08ab20034de3fb0c0b9803c1f0bf0c3ea7800911e9d400000000000000f83ac0003a753e5707000f834074ef4e4003b83e32eb76e403ae6642add0f4000ee8f0ea0000000000000037d37c003c3a8eaa0e000f83e0fe0a8f8003be3e3e0ccb9803b8ecba0fb0ec000ec0eee000000000000000f83fc0003bb83f08e76770003c334371d07c000fcfb07c1c1c000f33f1db0cc0d05f04b700000000000000aa43f43dc00029ed58f89002d34d93d370dc000bd350bc3c3c000f8cd2e5334330b5690d000000000000004db8ebd340001653e7607000fc3f4cbd970c0030cc7e0d9dc000c333fc2b48dc142f047b00000000000000954334f2c00015e3ec60f000dcad0c5a7d000023f3de05a7c000c3c3fc1336f42037d0dd000000000000003f62e30f40003cc178f09000dfcd9ceb4d0c00232b870ffe4000f37ce42db1603936b90d00000000000000ced8ebd340002a93bc90f000dfe094f37d0c0023f8db0a5bc000f0bf183ea7b41911e9d000000000000000f3ba0add00003e5cf07770030f33773c137c003ccfbfd1c1d800fc3f1b8e418cd7c107b400000000000000aa8fcc3d00002b5c70f980030eceed3c3e68003c9c67b3c23c00ecf8a64dc361ae425e0a00000000000000c56c35e2800015af07070003f00fbbcdc770000f0375d9d9d8003c0f17b04c1ccbd00b7400000000000000598fccfd0000175b0f0f0000e0be4f4e4e90003e32ee75a72400cec2add0743b4468d0ea000000000000003f63f70a80003da
  | 6 => 0xb77c3f0730700c3392f0bce3b002c1e7ec7443f000c2cf67c3b0b70000000000000000137c0dec2dcab000eeec3f0fb3000c20eef0fcef0003839bf8fcbf0000c38ed7c1a7b400000000000000003fc23c29ed2b5007070fc34044b00e4f91f80f137002e5e56e3703d000f43f4bfc607f0000000000000000137d0fd81fc6100e0e0fc3f04f000f88e1ff0f1300039b99793c8f0000ec3ecbd06b7400000000000000003fc2fc1add1757b0047b7a476091f000dc2dcbf8d0d4002c3b075f333e000370b7f9d00000000000000073c0014f7e740e9ac00ce36cdcad02a000cc3dcbfb006800382f0ff3c1fb00037037d0dd00000000000000bc0003dc34377cc4b007740f0734fd30076dc07ccc7bf001ccdc741fff4f001c9f430f7b0000000000000055400042c3dec4a4b004783e07649f100d9370a8f3db7001e7ec7443fdc300376983f0dd0000000000000037c0010f7c374e9c70099c3509cbfd300f27e0d45477b002777498e4764d0021bf435f0b00000000000000c54001b2d7c2d168c00ce83e0fed0a2008cf70e8fb0cc0039bf8fcbf0f8e00365981e9d400000000000000f80002dc3a753e57000705c34034fec00771d7330f8ba401ccd5731ceef0001ccfbc0f8f0000000000000066c0004fc3e3cabb000b07c0b09b4f400f93f81531fe7402e6ee89c17dd0003f447cd0ff000000000000003f400307f43ff16d00090e01b0cbfec00fb3df112587ac027757916466e000238fbcbf0f00000000000000cec003b3efc3e037000b0bc1b0d0f5c00fb22f1534fbd802d3b998a51b30003ecfd0eff000000000000000f38002b53bfc3154b73004cf07307371d000134fcfb0f40c001d071ff3df0dc000df07b70000000000000022cf7c0001edcabc79d00c3539837372f0003bc565b0bc34003709e472cd3b4000dfb707000000000000008af49c002dc1e17
  | 7 => 0x8ef2ff4e43400075e2382e8bfc00e74a3e2624700000000000000000021aecb536d5c002a63760de40dc9ee5cdce95293000b5a7d91788bc0056767a50e3b000000000000000000f42afa68ceb4001cb2ab0e4816525bac6c336cdc000f0a7d937029400a71a4e6eccd000000000000000000a52afa40ec3c003762e10774377cc3e363c7a8ec000a567e919896800e75a726aece000000000000000000a5aefb13a168003f01d70ab03abd2d59a99e177300099dab6ce38cc005beaa696337000000000000000000ccd765e5966400452c3570d0c0c54c79a99c373700066f83eecb330007aeaa6b437300000000000000000033f54dcd3598008adc7231edc1cabd28f81a26dd000eab4dd755610002a3fc7e55d1000000000000000000ff2168e8b6b800c658e9d36643689171f18631ee000ae6ceb99e520007affe3f16e2000000000000000000fff56d2da3a8004e94dbe2ab82aa24bf8ff8f337000573a3ee2bbfc00bda0bcb2174000000000000000000127b8e9e59d400a2bf063d29cc0b569e9ec99baa0005b1be6a26fc8009ce77359aaa0000000000000000004f57b536a36800d06f01a2869811a7ac9c3b6add0005a37dd62569400ad258dab9dc0000000000000000005a2bbaa85a9400f33a08d532743c53b393c3b9ee0000f2feb80ed6800bda5b1bb8ec0000000000000000005a7bbe3e03c00073950ee83bb83f00079778fb07307003f0fc2bcfecb0002c2c3b075f30003f83f0dfb7b000000000000000001f0c0dedec0ab00e6ee4ec3cb30003a0ec3bcfef000038382f0ff3c0003ec3f05f94b7000000000000000023f23c252de9e0079073f84770f001bf0e07f0dc70026dc383735f30009bbc3f2f5f7000000000000000000f0542d7dc04a00e60e3ecfcbf000da80fc7f0dc0001bb82c3c3f3c0005afc342f547b00000000000000002331f0151ed5e
  | 8 => 0x8ef2ff4e400b34373a0ec2b802f307c28282300d3d000000000000000233ecfc36c0266aa63763de50dc00e5cdce950004993d370dc3d801350ec34341e008fc0000000000000003c2bcac8dc019d5cbaab9e4a56400bac6c336c00ad03a370d4354039d0703c3c2d007170000000000000002f2acac0ec033cb762e1d774374003e363c7a8001e42f2f0b81ec036e07c3c3c2e00f2a0000000000000002f3ecf03a0037a3f01d7eab13a8003ef20f2e400b74cbdab0ec3801c3e0cabc24300d3d0000000000000008f96f0d0ac015a95633570d50cc002dcd0e15800e99ceb4d0f4d402b8d0f778182006ce000000000000000cf2970e0f402adecd8ab9e4e62400cf0affc3400b3773c23eee0802f3fd283cb60009f100000000000000032c38e9e180265aabf463d29cd000cd0dec81800faad3c3e6ba0c01c6de343359c00eaa000000000000000c3c3f5372001dad46f31a2869a800ca0fc382c00ed9f283dd7704039dad3c0daf800351000000000000000f203baa81803b5f33ac8d532750000f0f3c438005eea343eb990c036efd3c31bb800ba0000000000000000f2c3be3e0003f07b95cee83bb8000f0f0f0ec000473bcf8be0eb001335da8bc961008f1000000000000000f8f83e2e40019559bf467d18cd000e0e0e098000faaecfcef39e002e8daf7735960068a000000000000000fcfc3f3d8002eaecdcbbaa8ea2800e565661c3b300099d976dc70cc005ed55941c3b000000000000000000ccd5d5c71e6400540f30b2c2ded14cd65660cb3b00066dc37cd373000dad559494b300000000000000000033dd47d5559800a8ccb83cc0e0e2bba767354cdc000dad9565457c400a719cdccdcd0000000000000000008f94d5d30d6c00954334d2411654e353737585e3000ad4d63d9607c005d9d9d8593c000000000000000000f8d996865ad4005985cced0299171
  | 9 => 0xcd00ce81a0be99f100d9370a8f3dd6003a58cb8c3e000000000000000f1003a682e8f3d3cc0030e4c3672dc70099c3707c77d300b6ee0bcdc37b0026b6074dcd000000000000000c30025e5374dcac5400170d5c0c5ee000601c3b03bbec00771d7330f8dac019494b32ce000000000000000fc00171543b0efecc000bec2e2e2bb000f06c070b74f400b82e83f333e7403e26247c3d000000000000000a4003b13c1733e3f40030df40dcded00090e0370c77ec00be2cb332f07ac026b43735cc000000000000000fc002d2d83b2cfcec00371edc1cab7000f0ac370f075c00be22b3f3c3bd803cb21749f100000000000000058003e3e43d3f1f380027d39cc0f5cd65000cb3b333371d000134fcfb0ec14001c0b2fe000000000000000331dc0075cdc67a8cfb80000ece3fc79a00c3737837373a0002b8fef30bc28002307dcd0000000000000003337400d34de478afc74002dc1cbfd28f00a26ddcd93a37000354979d0b03c00350d7470000000000000003f234008b4bf8dc778e80036437cd171f00631ee4ee2f2f0001ec6b6e0bc3c00360ef8a0000000000000003f37400da0ebca4f94dc003b82bf22d65001c8bb3bbcbd9001c770cc7d0d540080b32fe000000000000000cfd5c0101f2cdad44f300002ded1e3f370018cef1ee8f4d0018653c7ef09d800c1f03f1000000000000000cad980105b14f57b85cc0003b93f12dcd001589be99c5a700348a3f3dd07640182b3c3e000000000000000c52ac020ee3f3d3cf2a8000c3672d179a0023477c77cbda002c3b0dc370ea8034373dcd000000000000000cfd74020b72dcac56c340015c0c5ef07000543d03ddf8dc001553d0ddad1d800d9dc351000000000000000f8d8001643d0f5f30fcc0003753c5e0e000983a0faaf4e4003b83e32ed6764018eaac2a000000000000000f4ec003b83e33a3cf3b8000c3ab3a
  | 10 => 0x1f19615e34ea002f0bc1e87d360003c3c370f8cd00000000000000000374dcd94f58d0014dfe39a8397100e9ee8db3bb03003f0fc2bcfecb00034341a0bef2000000000000000003f8fce78de63003f0a3cccec23f00360f3acec1e40067e018893f3e001a7c2c2c3c3f00000000000000000aef050ed3f3e0001d70fb03bbd2001f09234ef4ee006ce0d8e53278003fe4343f37ce00000000000000000f560e0b73acf0014dbe3ab83aa300e90e1d8bbf0b001bf0e07f0dc7002778182b3ef20000000000000000057b0f0bb2dd2002f01b2c6dc11e00390f3b8ef50e002fe0c0ed3f4e0025bc381f0bf1000000000000000007bb0b05b17f100150eed3bb83f1000dee81b0bb3300c3392f0bce3b00343a58cb8c3e00000000000000000c2cb5b2dce270033ba0ccc2ce3f000f91c270dcdd00c3d67607c5c5003c07e74dc74700000000000000000c365e5374dca002c35d2574254e00e0e09c3b04bb00e4f91f80f13700367a50e3b83c00000000000000000ec3b2bc2f11d0033bb0ec81ed3500f0f0740d0bd400e4d93703d31d001a4e6eccd41700000000000000000ac3b13c1733e0023f50774377ce009090e03d0cdd00fcdf355312d8003fc7e55d174600000000000000000f42d2d83b2cf001cf9d3674368b00f0f0b43d0f0d003cdf2253d3cd00258dab9dc35100000000000000000783e3e43d3f1003f0cd533743c53e003758cec1e42f0003c1647c7e07c001c0d0f33f0000000000000002f0007c34c7c7e3f0000ef813bbd26900ce95a9be091f000dc2dcbf8d0cc00341a0bef20000000000000001f000ac8f8bfb1f0c0039e4e7432dcd006600b0b3bbd30076dc07ccc7de001949cb82fe000000000000000c30015d71f4cdad44000b2c2ded1e0f003740d0f1eea30063d9054c7efd001d8d8fc3f1000000000000000f20016961bc4f57b8000ed03b93f1
  | 11 => 0x3b7a072f400747cef8b0ecb002f000000000000000c3df82c3000b707454d5070f400ab66dc714dedc1c002dad0a1d800dbbce6cf07cf4025800000000000000815955c20003b8bcff420f0f40247ecd49bb6cee2c00ca0db3c2c00d9df243db7704035d00000000000000f88c3b6d000cdd4f2c22cbe180345f3358c953375000c707dcc3800aee518165bb0c00ae00000000000000f8ec3bac000eee0f2c3be3e0003f08baacee83bb80007a737354f45000eadc575557100000000000000000ee84d54ddb60000554d535556a800664c7847436348bd557555c6f20001595759d70a800000000000000007b64d9cdbd10000f8d996865ad400098accf902dd174717a77ed743000b5e2b80e88fc00000000000000005d3f22f235d0000544cd36bcea0001593750dd80dc61e5adaa9d1b1000b567f91f8854000000000000000015394dd6bac0000f4e6296bcc54001cb19b06c81ed15bab4b376c98000f067d93701540000000000000000dc076f744770000a5a62953ed540037619507743770696d6dc7a8ec0005585613b8aa80000000000000000dd376fb646a0000a5aefb13a168000b62e60ab43abd8d29d91e2599000ea6cdb75551000000000000000006e8f9639db60000fff42dedb51000c65499936743603d79798e32ee000449465b9e62000000000000000006edf963aeaa0000fff56d2da3a8008ac8eae2af82aa87ab9b3b69990005a2fdb6255540000000000000000b28afb6ddd100005a722cbe595400f3350c95337430553d1dcbbaee000551565a2eea80000000000000000b3eafbacec000005a7bbe3e03c00083aa0ee83bb83f0a4eaeeed773000a8fa8eceb8fc00000000000000007b6ea2e93510000a8bbbeae5ad400583f427c18cd075acecec99baa000aaf88eb9e7200000000000000000a5595596aaa0000aab97e3da3a800ec1cb3a80ea2a2a
  | 12 => 0x2dad001d8b9dbbc567003c89171f0000000000000081394c00b2e30fbc5e60030ed17073cf198000c3ef172cea002f477f708afa002cbb3ff000000000000000c3eea000711e7348abb80305b17f4f83f400039cd0f5e56566003b30bb3d1d07c000fc370000000000000035705c040ac0b7b3c1dc7c000f49d5c8fb8bec000135ba7673000dc3d43a1d074000d4dd000000000000001e80cc0d07704dd2f1cc7c0007c7eb743f4d740003ced59a99003734733d3a0ec000fd33000000000000002e53a03b05d63073c374dc000f58d4dbc7771c00007569e9ec003aaf0a1f3f0f8000ebce00000000000000316158160aa3ae01f3f8f0000ebf2f0ff0baa800033a2d6506000bb3bbcedc70c00330f800000000000000815055c0b2e0b8bcfdd50c00338efecccb8bec00022b3ef20f00074b74c5e2b000033f3300000000000000c13722c241dd03785aef040013f3e3f63770dc0000de179a0900077c77cef8b0c00332f00000000000000042df820371cb707cff560c0033acfcedc7371c0000ab3bf80f00077f074f3ab0c0033fc30000000000000083eaa2c1711e7304a7bb0800317f1f3bf067d00000f5ca07730030d3ddf2c1574003c4dd00000000000000f884194ddc10dd4f2c1968003c4f5f30fccd500003c5cd0dec0030afaaf1c3e90003cb2e0000000000000094380d96a8230eaf1c2fb0003cb3a3cf3bb0a800033a717a77ed4004433d3a0ec2b80133000000000000003f73a03b0006337140dc34fdc0099559f754dd8cdc00e5adaa9d0004bb3d2f0b43f801170000000000000035715c160002b7b3c360dcfdc01055cb59bb6cadec00bab4b376c009943a2f0b4354035d000000000000001e83ec3d000d4dd2f360dc3ec0346b7619597753740096d6dc7a800ae415150583ec00ae000000000000001fb3ec3e000d4ea2f3ecf03a0037a8b62e6eab53a800
  | 13 => 0xb73c2f0574d00c3d93703c71d00000000000000000c2f74dc3d0dd0040d37b2e883b00137d0774374cb000ee2c2f0dfd000c28e7707c7d000000000000000000c3b6ddc1cdd40083bebe1bc7f4003fc0d433753c59600555ccfc2f41500058174a8af000000000000001fb0000d07f04ff2f0007c34c7c7e8b4000fbc13ffdc7b0077af3477071f000ec2b8ffc30000000000000033e0003b05df7301500034ef8a8b373c0014dfdcc0eb6900aa9d9b9d0b1f000b42fc574f00000000000000316000160ae3bf01f000dcef85743f0c003b6cefc317ac00ee6e474b702a000ec2b8fff0000000000000001fb0003b05dd4372a000e83ec7f7cbc00037c350dcdec7005540e0e2ff5100759d0688af00000000000000f8e001cdfc10ff4f20016961bc4f58b8000f903fd3f44b0077c3707747f100b82e0bcf3300000000000000dc3002f2741f0375100137b2e883b37c0010dfc0dcebcd00aa81909dbbf100f93f09471f00000000000000943001d6b8230fbf100297b2d47073cc00306cc3ef178c00eec3707f70a2008eee0bcff000000000000000f8e002e9741e734a2003ebe1bc7f4f800027c39cd0f57a730054f4534d3a1d000154d4dd000000000000003e80dc000f70ddd150dc0075ca8bb774f7c0003774cbd29d00e2599c9d3a2f000354575d000000000000002e83b4000f7dd0d3f36000db45747c7749c003743707d79700e32ee8ee15150003eca8ae000000000000002ed3b4000eafe0a3f37400da0ebca8be8ec003f82bf8acec0099baafa02a3a0003ecebe00000000000000035715c000aa3aea2a3bc00fa0ebf8fc3fb0000ebab3a1757001ccfe2ff4595001c7628af00000000000000c3e4d800f110ff4cad980105b14f58b8acc0003fd3f43b7a002f447747c5e2002c8b3f3300000000000000c13f200071df037454cc030ee283b37d374003c0dceb
  | 14 => 0x353d3b795a10000000000000000057766e56e1900049366fa6af90000f4e6296bcc54001d919f07981b911d5c7cdb56d200000000000000000515c7456e2e0005d3b6f769b50000f42afa68ceb40009a2ea0b58175647ab9b3b699900000000000000000ad274f6b999000b289bb59d6700004f5625f6b94400d1650592575410653d1dcbbaee0000000000000000031c5f1fbaee000b2e9bb9ae6a00004f57b536a36800816a04e29798158a4eaeeed773000000000000000004eaaba96337000767da2db34d00008893f4a79e6400542f317010ccc548ceaeecf73700000000000000000caaabab4373000addf80fb71c000022b94e9d759800a81c723c2dc1caba8cec2b6edd000000000000000008a3b8bad5d1000ee8b57759b60000aa297aa8f6b800e418e1d426636892c2e2c7b9ee00000000000000000cabbb3b96e20004bd6d7aeeaa0000aab97e3da3a8006c14d3e82ba2aa2009799e16f20fb00150583f8a827000000000000000003b43b0fd6b0f00374dcd94f58d0028eef3dac3d74007973b6b4570d003f0f4254d7cd000000000000000003f83d0f7ddd0000d834ef8a8b3001f0d4777740cb00ecee9d3b34b0003a0ec3f8fd300000000000000000015c160ac2b7b003bce8fdcf59c003fb3bc0aded3500e6e276cdcbd0003a0e4354d7d0000000000000000003ec3d077d4dd003ace83ec7f7c0023f1d435377ce00d60d3ecfcaf40085703c8a282f0000000000000000076fc243fd0ff00aef050ed3f3e0022e60bf43ffdc009709234fe8ff009470bcf620a800000000000000000f9603f3ebf0f00f560e0b73acf0008eaf3efc3ea800d10d3f8fea0f001570a0fe288f00000000000000000afbc1f11eff0007bb0b05b17f1002a0ef93bfc3f400ec0e1d8bbfb000f880fcf732f000000000000000000955c2b2e3b8b00b970b0f73aec001cb3bc0ee2e2b
  | 15 => 0xca07730030d3dd00000000000000af1c0dc00dc357f4841d49d430d59c3c1d5c0034cdad54f34d2400014ecf0aff00307b3700000000000000f7283e00074c3d9c3c20f2741b03731c2cb4001ce272af3760dc0000bfca0fc30020ded900000000000000a73c0e400dc417dc082f74983d0ddf102fa40028f3d3772e90740003cd0f0f3c0010e5ee00000000000000f73c32400ecc2a48342fa6ec2e0eaf1c2fb0003cb3a3f91df0a80003f2f07070003d03dd00000000000000aa1dcdc00d1346ee04c14cdb40d8dfcdc170003b0efe64cf8d7400028bf0f0f00037047300000000000000576a3e0003783d5d0f02f035c6037f4ec3b0002f11d1db3770dc000075353d3b794004aa000000000000000fc34343f008550b72fc2f0006a6e3c360dcfdc01055d959fa79a9b800d5c7cdb54000d90000000000000001c1c1c3f008a93f737c37000695d3c2bcac8dc019d09aaeadb5a574003f3d0b3bc005ae00000000000000f0f76c3c30064643d6d783000ae8ecff420f0f402476e949ba7aba380017c70d37c00ad90000000000000070ddf43c30038ac3db5743000b98dcf2970e0f402ad8ac8eadb6e63400ca0db3c2c00d9d00000000000000af340f6fc00657f48c3f590005d59c3c225f73c0142d56515925756400c707dcc3800aee00000000000000711c31fbc00baaf4fc3f9a0005e6ac3c3f5372001da816a24e2979a800f0b0b0f4000d9d00000000000000aa374f6d500646ee0fc37c0009d8dfcf42d3dc00247e65499976763400d0d0d0f8000aee0000000000000070ddf1f960038aef0fc3bc000be8afcfc3f3d8002ea8ac8eaeaafa2800d557555c6f20000000000000000051ddd5c5d2e00076749dc9b6d0000ccd5d5c71e6400010a24f2c2ded54c757554ce3e0000000000000000070ddd5cd5e2000add4d4cd79e000033dd47d55598008ac8e839c1e1ea8
  | 16 => 0xc757004ce3e2370000000000000001c1c001d0e3ab3df0dc000df07b7331dc0075cdc678acaec0001edebc8cea00cf737b30000000000000000e828002307dfc3df3a00005db737223bc00f7cde64a83f70002dcdcbfa8ce00b6edded0000000000000000e038003d0d7543e837c000b7d9dd2a2bc008fcbfbcf43ae00036777cd2c2e007b9ee5e0000000000000000e838003e0efa80bf2fc000eaeeea2a3bc00fa0ebf87c15d0003bbabf21757001ccfe2ff0000000000000070ddc00c1e23abc2f49c00f2f0f7bcfd5c0101f2cda814a240003ded5c3f3d003bca95ae00000000000000f076403c291c1741366c00e3be0eec5e60030ed17073f919c00383bb1317c70037cdead900000000000000705c403c2e282bc13b6c00937f0ddc52ac020ee3f3d0be2e8003c377ec2cea002f477f7000000000000000c0aa8034373dfcc2fda00070d57338a93c030bf2dd8d42f300015ccc5ef0b000f4190d9d00000000000000a736402ec99417dc0f4000df4d0ddf4e4003bc1530737719c003437707d0d000f82e0aee00000000000000715c403aeee82add0f4000ee8f0eaf4ec003b83e33a0be2ec003c3abf8353737001e30ea000000000000000fc1c1c000f0fd0b70dc0d0f90a6e3c1dc7c000f49d5d85dcef80001714bf8ff00337b07000000000000000dc28280007df131e3a03b05db730133f8fc000de63a2ff063dc0000bf7ac9c3002dde09000000000000000d03c3c000d753328378350b7d9d01f2b8ac000bfb1f37a09d740003cd3b393c001ee50e000000000000000dc3c3c000efa203e2f82e0eaeee01f3f8f0000ebf273950fea80003f23f3707000ef1ee00000000000000f0dddc000f33ce43d4d581e3a0e8ecfdd50c00338ef6e84d8ef80002a33bf80f00077f0700000000000000b0e2bc00073df182e9a2c370d57304f57b0c0032dd2d16f0570c00005e
  | 17 => 0xd1dd8fa3ea07000000000000000001c1c3b0eba30003f83f0dfb7b0003f8fce78de63002a0e39edec2bc002e2e795e34e00000000000000000038383f0f8fc0002fc2f0f96a6e003bce8fdcf59c0015d3ec1a9b97100d10d3f8fea0f000000000000000005f4383e2ba30009bbc3f2f5f700057b0f0bb2dd2002a04f2d7dc15c002e0e3bcef5e000000000000000003bb83c3f37cc0006d783e3aae8e00b970b0f73aec0014d3ec2ba3aa30007ddc3e0ea3700000000000000001c347ecec82b000c2cf67c3b0b700c2cb5b2dce270022ee09ec2debc000ee2c2f0dfd00000000000000000380bafcdc754000c3f59d435d590083f4b73f4dd8002f31d0175654e00d0d0fc2f00fb00000000000000001c7456e2e829000f43f4bfc607f00ec3b2bc2f11d0022ee0bd81fd7400e0e0f43d0fd000000000000000003b8bad5d1744000fc37cdb49d8d00b83e3dc3b2ec001cf1d4276368b3b003b3b9a950e000000000000000dc00343b09e5303e0002f0fbeee01f000dcef85743738003a7bbb83135300cdb7adea090000000000000001c001c3b0eba333e000370b7f9d01f000ac8f8bfb183c002db7e743ecc7005540e0e2ff00000000000000710015cdcec3abf4f001c9f430f7bc30015d71f4cda814000f2c3ded5c0f003b43d095ae00000000000000f7002e7ec98c17483003a6ec3e0eef100297b2d47073f800307b83bb13c700cd83e0ead9000000000000007100347ecec82bdc300376983f0ddf1003a682e8f3d0bc0020b7c377ec8c00eec3707f7000000000000000ce003ab6074dfcf4f002db7415733820034b73f4dd8d400017015ccc5ed000505c2f02ff0000000000000070c015cd5e238aef0001ccfbc0f8ffc00171543b0ef8ac000fbc3e3ea8a000e0ec370f7000000000000000ca803ab43735ccef0002f871cb707a8003e3dc3b2ecec00037c2dc1cab
  | 18 => 0xbcf8be0eb001331f6a9e963000fd7f0f82f80006337544c132fc00099559f754dd8cdc0000000000000000bc6cfb1ff001175ef76b51e00854350941d40002b7bfcf42d2fc001055cb59bb6cadec0000000000000000f86cdb3750035da7134f6ed00617de07c37c000d4ddacb42d13c00346b76195977537400000000000000005494653be000ae61d9f1eae00b2adf07c3bc000d4eaacbc3f1380037a8b62e6eab53a80000000000000000ad4d63d9607c001f4cdcc5d370004b74dd8daf90000544dd3475ea00055855c4f829b861000000000000005595358d36a80061d9d5ccdce0009db4cccd45f0000239cc7d34d5c008a42e439c12de9c00000000000000ad6feb59e854005bf767577190004a56b62baf90000fcf62ded9454004d949fa39a839110000000000000015955597d8a80051dde5d772e0006e5b36339b50000fc2368e896b40009a8ead35a4356400000000000000573a3ee2bbfc00bd629eb2377000b1eba0fb75d0000114d835e78880022df040dedcc0ab00000000000000572f3b62bd54009ce76b59a99000b16958d638e000013760dde795400a0f50a34ccec217000000000000005a37dd62569400ad26ceeb955000b28b7b759b7000055099268faa800735a094776740c9000000000000000f2feb80ed6800bd66d2fba6600003e2fbaeeea0000554d933ea2a80073950d4abbb80e20000000000000022fa0eeebbfc00c68abaa63470009db7a0fb45d000022bace936d5c00a823723c250dc9e00000000000000a8b28cd7d8bc004eb33b11e3b00035795d569a40000a82bfaa8deb4005c3aa39c0a5652500000000000000aab28c77569400861b8baedcd000de836f750370000aa2afa80ec3c00b422e1d434377cc00000000000000aa6a8a99ed6800c69bb3aaece0004bb6efae46a0000aabafe13a168003c01d3e8313abd2
  | 19 => 0x8f4d60c0013c7ee0d9dc000c333f43b4cd8143b04ee8f9cd0c0013c7e3f01d4ef80003d2000000000000004f37d0c0023f8d90e778000b3ef28169594292639d04f2bb0c0023fb1f0fa0b9e400032d0000000000000073c137c003ccfbde1419400b82feb4701cc438203b333c1c7c001cc67a8cfb83cc00023f0000000000000073c23ec003cef37b282680074dcd2cdc203b741b70733c34dc001ce478afc7631c0000bf00000000000000f283dd4002879d2b3c07c00dc7476c883631983d90df30368c0028f8dc778e9d340003cd00000000000000a343eb80014b6e7b3c23c00ecf8a48d4362aec2ee0af3c36d0003cbca4f94dfe280003f200000000000000bcdc770000f0375ed5594003b0fc350041c4bac0b7bfcdc170002f09d5c8fb8bec00013500000000000000f8dc570003d0dda719cdc00cd317de04c14c47404ddac9c170001707eb743f4d740003ce00000000000000bcf8be0000f1335beaa6800378cd6e0f823835c6307fcf42d0002f18d4dbc7771c000075000000000000005c3cef0003e3ce9ce773400aaea2b1094194aa83ae05c7c3f0003e3f2f0ff0baa800033a000000000000008f6fe058ec035ee0d36c2c300e1743b6ef83000c4ee8fb620d0ec03463f0197a7b13b80000000000000000459550b4dc00ad60d9f42c300b2bc3b36f43000d0dd8f2af0c0ec033c8b62e2db74374000000000000000073c23eee0802f3bf281eb60005fdbcfc20fb000b7371141c35f3c002322df740dedcdc000000000000000073433b6f0c025bde342b59c00e56b4781cd600033b333c20ddf3c0247a8f59a34ccecc0000000000000000f283dd7704039daf2c0eefc00557fc883f75000d9dd5101d2683c00b9775a6947767740000000000000000a343eb990c036ebf2c12fbc005aa48f43fae000eeea5141d33f2000ba77955d4abbba800
  | 20 => 0xa30063d9054c7ebf001ccdc741ff48f0018dec30eee510013571e88bb7780004f83bb8e300000000000000a300eb590d475e7b002777498e4748d0022bec3ee0ef3002ded3547474f8003a3bb83b1300000000000000510055b70e88ad710025f74ecb8b6cd00233983f90df30028e8368f8d8bc002d37e437ec00000000000000a2008cf70e8fb0ce003b19cb8efcb470015698239d9a2003aa83e8fbcfc00039c0e7672d000000000000005400751d72a0af61c015ccdce32bdf0001cc47c04ffac00171341707e8b4000fbc13ffdc000000000000005c00be22b3f3c3bd401eb23775f1b30002f875cf7305400133ec2a0b373c0014dfdcc0eb000000000000005c00fb22f1534f9cc02b59a99e52b10001d4bac3bf05c002d3ec15343f0c003b6cefc31700000000000000a8008e2eb3f3f0c6803aa6347d3cdf0002f845cd437a8003e13c1737cbc00037c350dcde000000000000008f4d0018653c7eb04cc00c1731ff43f4dc00e3b0eee454dc0105e28bb77855c0003bb8e3000000000000008f6f0018ed175e70f74034391e4742d6b400e3bee0ecff60020b517474f949c003b83b130000000000000045950034de28ad70ddc0343e2b8b42db3400937f90dcf234020b63f8d8be8e8003e437ec000000000000008ab20034de3fb0c0b300182b3efc81795c0092639d98a2bc020fe3fbcfc3aa0000e7672d00000000000000f8dc001553d0ddaf0cc00dd55157fe04c000df40ddd544c001742a0bb774f7c0003774cb00000000000000f86c003751535d2b3740275996476e0f8000df4dd0dfcf4002d815347c7749c003743707000000000000005494003be2a0ae71ddc0336eeb8a6e0f8000ee8fe0afcf4002d83e3ca8be8ec003f82bf800000000000000a8f8003be3e3e0ceb30019eaaea8b5094000aa83aeaa8b8003f83e3f8fc3fb0000ebab3a
  | 21 => 0x2fe0c0ed3f4e0026dc383735f30002fb83e3beee0004d9070fa28b300150d4fbbb80e300000000000000006a80d8ed3f70001bb82c3c3f3c0006ef8343bc4ee00baf090ed3f7c0001d3ec313bbd200000000000000008135af0e88ab001c25f74ecb8b000c343b7c3b70700c34dcd35ce470028ee31edc1ebc0000000000000000c20eef0fcef000303b19cb8efc00081cd638233b30083ce9f3dce64003fb23c0cece3f000000000000000094751ff0a027001de5d772e889000f8238bfc6b0f00f42d2d82f18d0028eef3dac3d7400000000000000003cdf2253d3cd0026ceeb955553000bc37cdf4ddd0004c133ec2a0b3001f0d4777740cb0000000000000000f88e1ff0f13000333b11e3b8fc000941d4bac2b7b00b83e2fc2f19c003fb3bc0aded350000000000000000f88e3753d3d0001b8baedcd7140007c37c474d4dd00b83e13c1737c0023f1d435377ce
  | _ => 0

def disj9 (i : Nat) : Nat := (disj9Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def cross9Part : Nat → Nat
  | 0 => 0xfdff637e3ff67f7f7fefd77ffdffffd8df8ffdff7fd37dbfffdfdffff7fefafbcff7fffefd3fdff7e7fdfffcffa3bf3ffbbddfaffffbbefe6fffe8efafedff9ffcfeefbeefffff7cfaffffcff7fdffff3fdff3fffffbff3ded3fdbddcffdfbffedff77ffff7b4ff6ff1dff3ffb7fdfbbffffeff7bffff3dcfbffffcf737dfffffddf5ffebfe76ff9fff3f7febfffff77ffaff9bfafdbefffcffff3fbf7fffb7f7fb7fffff7fbdffffafefbffffbf753fcaf6ff7f7ffbf67ffdffffdd4ff4ff7f77f3fd9fffdff7fff7ffb7b7f3fdfffdf7cff7fdddf7fffbbbb83fdbfbbfcfb7fffbbfbefffeee0ff6df7bbffcfeefefe7fffffdff3ffff3fdf7ffffcff7fcfffff7dfdfdffdffffc3afdffffffffffce7f7ff7ffebfe02fd7fdf7fbeff8cbf5ffff7fffff8ffefefeffffff8fefededff7fddccfdffffedfff7f8bb7b7fbffffdfc1afb7efbbfffff0effffffefefffcaffbfbfbffffff85fdedefff7efd0a6fffffffffffe27b7bf7bbfeff0cff7fdf7fffffcfb5fffffffffffa3fefefeffffff8fef6fefdefdbfe0fffafefffffffb3bfbfbbfffffff0afbfefbffffff0efbefeffffffff2ffbfbfbffffff8b7f77ffdffff6b1b7ffffffffff1dddfffdd7ff7f8e3ffdf7dfffffef3afffffffffff5cfbfdfdffffff4ffdff777efff6f43f7ffff77ffdffffdddffffdff77927dbfffdfdffd12fefbfbfffffff8fffffff7efff3afafbffbffbfbd3cfefbfbffffffeceffeefedffbf674affffffffffcfcf7dfdfffffffad77ffffffffffa5ffffbbbfbffbbccfbffffbbffef74feeefefefffbb88feefbeefffff1cfbffffdfffff72ff7ffffffffff2fbfaff7ffff7d36effffdffffffeeebfdfffff7ff651ffffff7ffffcf7f7dfdfffffffad75ffffeddff725f7f7befdffefe91fbffffffffff15defbfff7fffd8ecfffffff7fff679fffffdffffff57dbfdfdfafffb43
  | 1 => 0xf5f7d7fffee43fbfffeff7ffed0ffdf5ff5dfee74fffffdf7dfffff3fbfefeffffffacfffefffffbfbf8ffffffdaffff683ffffffffbfffe0ffff6bf5ffee78beffffffff7ff73ffffffffdffff4fffa7ffffafbd8fffffdedffdc91cffdffffedfff79fff7b7ff7ffd9ef3ffb7fffbffd9beff7fffffbdff2ffffef7f7fff27fddfdffefff52b39fff7ffffffda7f77ffbffbbfe68beffffffff7ff73fffb7fffbfff55f7fbfffffaffdaffffbf777ffed27f7f7ffff77fe9ffffdddfffff5277f3fdbfffdffffff7ffb7f7ffffa3fdf7fffffddf75fffbfbbbbffa43bfcfbffffbbffe6ffeeeeffedfdb9ffcfeefffeffe67fdfffffff7fff1ffffdfffffff53f75fc2dedff5eff3f6fffebfefdffff0b7bf7b3fe7feefb7fdf5fffffeff5fffcffeff7fff7efefcffffffefef4fefdefdbffcf7fafcffefdfffb3fbfbbfafcfff9f7bfefafdfdffbf7befebfeff7ffbbfbfbf3fbfbffeb7d77fedfeff7f3b7ffd7fdfeffff5dfffdd3fe7f9ff7fdf75fffffffbaffff3fdffbfffbbfdfcffffffdffadbffaffafbdfe7efbf3fffffffe6ffeefecfdbf7fdaffff6fefeffff77dfd7ffffffbf77fffe7f7f7fffbffd2df1ff9deffdfdfdedfff7f9ff4b71fff7fdfd3fdb7fffbf7f9fefeffffc7f7fffdf8ff7ffdfffefff5fde7ffeef3ff3f6ffffdefbfbfff79ffafff3fe77dfcff7ff5ffffdff5fffff3fbfdffff5fbffcfffffbfb7f43773fff6ff3b7ffff777fdfffd0dd5fff3fe7ff3fdbbff5ffffff7affffcff7fefffcff7ffcfffff7fbffd3ba3ff7bbfdfbf7f7bbffef7df4ee4fff7ffbbfceeefffefbf6ffdeffffcbf7fff7fcbf7ffdfffdfffdedfcffd7ffd5bffcfdfcffdffdef7f3ff5ffebfccffd7fdf7fbeffafff5fdff6ffbfeeffcfefefbfbfeefededc1ff3fddeefddfffedfdf79ffb707faffcfdef3ffb7efbbfffff8ffcffffcfe3feffff3f8fb7fffffe
  | 2 => 0xbffd3fe1bbffffdfbf7f7fd6bfffdf4ff4ff43ffbfffefffffee3fefffeffffcfd3fffffcff7ffdfffffffbffc3fe0efffff7f7fffffd3ffffff0ff5ff717e7fffffffff5f17ffffeffffcfd3fffffcff7ffcfc5ff7ffcffe3ca3bffbfffeffffbfcbfeffff8ffafccfffffefeffbefc9ffffefeffffcfe3ffffff3fdff7a3fffffdffe3de2ffeffffffffd7f0fffffff8ffafe07fffdbfdfffffdd7fffffeffffcfe3fffffd3fdff781fdffffffdcf543fffffffffffdfd3ffffff73ff93e3fecfff75ffff363fbfffffffffbc8fffffffffffef8ffffdf5ffedcc3effbfff3f7feeb3ffff7ffbff93a2fffefffdffff3e3ffffff7f7ffebcfffffffffffef8fffffbbbfd2b83fbffefffffffbe3ffffeff4ff6cf3bfffdffefeffeb3ffffffbffff3dcffffffcff7fd5cffffffbffd3ec3f7fffffffffe733fffffff4ff6d13ff7f7ffbfffffd3ffffffbffff3dcfffff7cff7fd44f7fff7f5dfe157ffefbdffffffd57ffdfd77ffff36bfe8fff7fffffb6bfbfffffffefd4affdffbfdfdfffaffdfefeef7de27fff4fefffffee3fbfffbbdffffa17effdbfdfffffdd7fffffbefeffea7fffbfffffff785fffff7d7fffffce67fbbffffffffcdfff5ffffdd3fc34fff7fdf75fffcf3fbbffff3ffff2ffffffffcffff3affffebfdfffc91fffffffcffffc7bffaff7ff7dfc1ff7ffffffbfffcbfffffffd7ffff33ff3fef7f3f7f27fdfffdedf7fd1deffdffffedfff79fff7b73ffffdc2f3fdb7fffbf7d0beffffffe7fffcaffefffffffff8fff6f6cfffffd0dfefffafeffffd3bfbb3ff3fffbcc3fffffffffbffd0fffdfffffbfbf4fffefffffffff8fffbffe777ffe367f7f7ffff77fe9ffff9ddffff3f43ff3fdbbff5fff0ff7efffffffff8fffffffffcfffc5ffffffbbbbff2bbfdfbffffbbffe6fffeeecfffff81ffceeefffefbe07fdfffffdbfffc5ffdfffffffffcbff
  | 3 => 0xff3ffd3fdbdffffffbfffdffffffffff4ff6ff5fff7fff7fdfffffffffffbffff3fdffff278f233c5c27f4fffffebff7effffff7ffffbfffffffffaff9ffbfdbefffcffff3fbf7ffff7ffff7ffffffda4cf0f8f8dac3fbfaff7ffff7d7eeffffdffffffffebfdfffff7ff7f7ffffff7ffffdfff7dfdfffffffbf74ca7645457525f7f7befdffefff9fbffffffffff7fdefbfff7fffd9effffffff7fff7fffffffdffffff7f8a54fcdafada431afabffbffffffefef1fbfffffffeeaff06effffbfff8ff1af6fbfefffdfddff7ffffffffff2ffefffffff277d3ff3ffbfeffdfc7dfffffffbff4ff0b7f7fdfffffff2dfbfffbfffeffffcff7fffff8ff12bdfffefff50dfdfffffff7bffcf8fdffffffff7f7fe09feffcefff7f577fffffefffddcfffffffffffcf8cefbfbfeefec6fe3ff3ffdfefffccfefffffbffbf8f307fdffffbffbfe9bffffffbffee8ffcff7ffffff3f0bb7fffffe9537fe7ff7ff7fbfffe3ff7ffffffdff9f50ffb7ffffff994df3fbfffbffb23ffffffffffffcf3fefeffffeb3ffd3fdbdffffff8f3fdffffffffff43b0ff5fff7fff7ecfffffffffff973ff3fdffffffcf237dfffffd425edefff7eff3f6fe97fffffffff7b7ba59bfeffeeff7f577fffffeff5fcd7ffffffffffef8feffffffef4d6fefdefdbffcfff8f6ffffffffbbfbf3a3ffffff9ffbfe9bffffffbffbeb6ffffffffbffbf0bbffffffe95b77ffdffff7f3b7d6bfffffffffddff5597ff7f9ffffd97dfffffffbaff2bffffffffffbf4fdffffffdf5abbffbffbfbdfefef1fbfffffffeeffec66dffbf7fdaff5affffffffff7d5dfffffffbf77fa77ffffffffffebfbca3bffffffffff3fcebffffafeffef0dfbfffe3effbafc9efffeffffebfce7ffffffffffbf2ffffff7d7ffc1f7ffffbbfffd7fc7fffff5ffffff06a7f9fffffff5fcebffffbffffffc7fffffbbfdfcff3affdf
  | 4 => 0xfdffe3ff3fffbdfffffffbffff7ffff8ffaffdffdffefeffffffffff7ffaffffcff7fdffd81f8fb2a3d8f2ffbffc3fdbfbfffff7ffffbfffffffff0ff6ff7ffffdffeffff7ffffffff3ffff3fdf7ff534f73785c53f1fffdffffffffee1dfdfdfffffff19f7ff7fffffff93fffffffffffffafffffffffffff5f8ba5291fffaf00fffeffffffffd36effffdffffffeefbffffffffff6d3ffffff7ffffcf7ffffffffffffaf74fafec5c5f500f7f7fffdffffeb1ffffffffffff1ddffffff7ffff8effffffffffffefbffffffffffff5f8af4fcdafafa00fffff7fefffff47ffffffffffffffffdfffffdfff792fdffffffdffd16fffffffffffffaf53f9f8585f500fffffdffffdfceeffffffffffffbbfff7ff7ffdff735ffffffffffffafffffffffffffbd278f233d5f2700fffffeffffeff99ffffffffffff77fffbfffffffd8ecfffffff7fff679ffffffffffff77da5cfcfafada00fbfbffffffffd3effffffffffffeeefffffffffff675fffffffffffcfff7dfdfffffffad74ca766d5f7700fffffbfffffffcdffffffffffff77ffefffffffffb88feffffffffff1cfbffffdfffff72db1f9fb2afdb00dfd3dffffffffbf7ffffbffffffff4f7ff7f3fe7feffb7fdf5fffffeff7fffdfffffffff30f8fc2a3a3a8fefefefdffdfffefffffcfffffffffbfbffbfefdfffbf7bfefafdfdffbfffffebffffffff2f2f08372f2ff8bffd3ff3ffbfeffdfdfdfffffffbff4ff1fff7fdffffffffffbfffbfffeffffcff7fffff8ba1290fff8f5c7ffe7ffffffff7feffffdfffffffff9ffefff3fe77ffcff7ff5ffffdffdfffff7fffffff44f2fec5c5c52fdedfdfffffff7bffcfdfdffffffff7f7ff5ffeffcefff7fdf7fffffefffdfdffffffffff7038cce2f2f88fedefe3ff3ffdfeffffffefffffbffbf8ffaffdffffbffbfefbffffffbffeffffcff7ffffac2f0b33a3acf8
  | 5 => 0xffd7fffffcef7fffffffffffcffff5ffffff3fc3cffffffff5fffcf3ffffffffffff3fff3afcfc3a3a00cffffe7fffff36fffffffffffff9ffff9ffffff3fc3fffffffff5fff0fffffffffffffcfffc5f3ffc5c5003fffffdfffffec3fffffffffffff0ffff7ff5ffee7cffffffffffffff3fffffffffffffcfff83cccf2f200cfffffff7ffed2fffffffffffff9ffffffdfffff5a77f7fffffffffffffffffffffffff3ff75cf7745450035ffffbfffff2bbffffffffffffe7fffeffffffffc1fffffffffefff07fffffffdbfffc5ffcb53ffcaff00f3ffffffbffe43bffffffffffffe7fffffefffffdb9ffdffffffffff77fffffffff7fff1ff534f77785f00f1ffe5ffeffdffeff9fdfc7fdffffbf97ff7ff7fdffffffffffbfffdffffbffffffdffffff0ba5281f3f2f5cfefed7fffffef7fecfdfd7ffffffffb5ff7ffdfff7ffffffff7ffffdfffdfdffffffffff743acec1c1f42ff7d7ffedffffffbbfffd7fdffffff5ffffff3fe7f9fffffff5ffffffffbffffffdffffff0af4fc1a3a3a4fbffc3ff3ffffff7f7ffffff7ffffff0ff5fff3fe7fffffffff5fffffffeffffcff7fffff81f1fdc5c5c51ffdffe3fe3ffeffffffffd7fffffffff8ffaffdffffdbfdffffffdffffffeffffcff7fffff43f8f8181f43affbffd3fcbf7fffffffffe7fffffffff4ff6ff7ff7f7ffbffffff7ffffffbffff3fdffff75cf7344447535ffebfdfffcdffffffffcfffffffffaff7ff7dfdbff7ffffffbfffdffffffffd7ffffffff278f203d1f27f4ffffdaffffef3ffffffffbffff7ffff6bf5ffeffcbeffffffff7fff7ffffffffdffffdffd81cccf2f2d8c3fbdbfffffeffdfe7ffffbffffffff6ffffffdfdbf7ffbffff7ffffffff77dfd7ffffffbf34ca742d1f37a5bffd3ff3ff7fffdfbffffffffff7ff4ff5fff7ffbbffffffffefff7fffeffffcbf7fff7f8b51fdcaffcb53
  | 6 => 0x2f7dffffffbffffffcffffffffffff7ff0b7fffdfffffff2dfbfffbfffffffffffffffff8fa0030fff8ffceb3ffdffffdffffffcffffffffffffff73b6ffdfff7ffffedfffffffffffd7ffffffffff2780033d5f27f41afeffffffffffffff9fffffffffffbff07fffffffffcff1ff7fffffffdfddff7fffffff44f002cfffcfaf5abbffffffffdfefff9ffffffffffefffe76fffff7fffff5fffffffffff7d5dfffffffbf74c0026d5f77a5ffffff7ec3fffffffffffe733fffffffdffff13fffffffbfffffd3fffffffffffffcfffff5cff3c400f53fffff7fe0efffff7f7fffffd3ffffffdfffff717fffffffffffffd7fffffffffffd7fffff81f5fdc500f51fffd7ffcdf7ffffffffffffcffffff5ffffff0ea7fffffffff5fcebfffffffffffcffffff3afcfc3a003acffffe7ff2effffffffffffff3ffffff9ffffff17e7fffffffff5f17ffffffffffff3fffffc5f3ffc500c53fffffdffd37ff7ffffffffffcfffffff7ff5f3cbfcfffffffffffebfffffffffffff3fffff83cccf200f8cfffffff7ecbf7fffffffffff3ffffffffdfffd17ff7f7ffffffffd7ffffffffffffddffff75cf7745007535ffefffce3fffffffffffffcffffffbffffff0dffffff7ffffafcdfffffffffebfce7ffff3f3f9c37003ffabffd3fe1ffffffffffffffd7ffffff4ff5ff73ffffffffffffff3fffffeffffcfd3fffff8bf1fdcf00cf5ffdffe3de3ffffffffffffffcfffffff8ffafecfffffffffffffddffffffeffffcfe3fffffc3f8fb300fcfaffbffd3fc3ffffffffffffff3fffffff4ff6df3ffffffffffffff3ffffffbffff3dcffff77cf737c0077f5ffeffffffc9dfffffffcffffc7bffbffffffffc1fffffffffbfffcbfffffffffffff3fff2faf283f3f00fcffffeffffd9c3fffffffeffff70ffffbffbfffddcffffffffffffdbffffffffffffffcffac2f0b33f300fc
  | 7 => 0xbffd2df1ff9deffdfdfdedfff7f9ff4b71fff7fdfd3fdb7fffbf7f9fefeffffc7f7fffdf8ff7ffdfffefff5fde7ffeef3ff3f6ffffdefbfbfff79ffafff3fe77dfcff7ff5ffffdff5fffff3fbfdffff5fbffcfffffbfb7f43773fff6ff3b7ffff777fdfffd0dd5fff3fe7ff3fdbbff5ffffff7affffcff7fefffcff7ffcfffff7fbffd3ba3ff7bbfdfbf7f7bbffef7df4ee4fff7ffbbfceeefffefbf6ffdeffffcbf7fff7fcbf7ffdfffdfffdedfcffd7ffd5bffcfdfcffdffdef7f3ff5ffebfccffd7fdf7fbeffafff5fdff6ffbfeeffcfefefbfbfeefededc1ff3fddeefddfffedfdf79ffb707faffcfdef3ffb7efbbfffff8ffcffffcfe3feffff3f8fb7fffffefdff637e3ff67f7f7fefd77ffdffffd8df8ffdff7fd37dbfffdfdffff7fefafbcff7fffefd3fdff7e7fdfffcffa3bf3ffbbddfaffffbbefe6fffe8efafedff9ffcfeefbeefffff7cfaffffcff7fdffff3fdff3fffffbff3ded3fdbddcffdfbffedff77ffff7b4ff6ff1dff3ffb7fdfbbffffeff7bffff3dcfbffffcf737dfffffddf5ffebfe76ff9fff3f7febfffff77ffaff9bfafdbefffcffff3fbf7fffb7f7fb7fffff7fbdffffafefbffffbf753fcaf6ff7f7ffbf67ffdffffdd4ff4ff7f77f3fd9fffdff7fff7ffb7b7f3fdfffdf7cff7fdddf7fffbbbb83fdbfbbfcfb7fffbbfbefffeee0ff6df7bbffcfeefefe7fffffdff3ffff3fdf7ffffcff7fcfffff7ef3ffdfffffffffff8f3fdffffffffff73b0ffffffffff7ecfffffffffffff3fffffffffaf80033cfcaffca77dffffffffeffdfc7dfffffffbff7ff1b7fffffffffffedfffffffffffffffffffffff8ba0011fffaf5cd73ffefff7fffffffff3ffffffffffffbf50ffbfffffffdd4ff3fbffffffff3ffffffffffac000f8f8facf97f7fffdffffffbffd7ffffffffffdfff5597ffff9fffffd7fffffffffffffffffffffff8af000dafafa4f
  | 8 => 0xfffdedf5ffddce1dfdfdedfff7f09f7b77fffffdf83ffb7fffbfffff8ffffffeffffff4fafffffffffff5c5fdefffeefffd066ffffdefbfbfe27bffffffbfef6c3ffffff7ffffcf75fffffffffffa3f5ffffefffff2fb7f7777ffff6e71b7ffff777fdf1dddddffff7ff71d3fdbfffdffffdf3afffffffffff5cffffffdfffff1fffffbbabfffbad0fbf7f7bbffef14feeedffffffb9ecfeefffefffff7cfffffdffffff57dbffffffffff53f7f5dff5ffffcb1dfffffffffff0dd77ffff7ebfe82ff7fffffbeffacbfffffeffffff4ffbfdfdffffff4fefeef7deeffff07efffffefbfbff3bbdfffff9fef782fdffffffdffd16fbefeffffffff2fffffff7efff3afffdedffdfddceedffffedfff7f8bf7b7ff7ffddf435fb7fffbfffff8ff7fffffbdffb8dffef7f7ffffff4dfdffefff76ff09ff7fffffffff737ffbffbbfefd8ccfffffff7fff679fb7fffbfffff73fbfffffafffbc3ffbf777ffef6d72f7ffff77ffdffffdddfffff7f7751fdbfffdffffdf3ffb7f7ffffffbcf7fffffddff735fbfbbbbffbfb9dcfbffffbbffef74eeeeffedffbb364feefffefffff7cfffffff7fff735ffdffffffffff1fbfbddffdfdfc3efdffffffffffceef77ffffffff435d7fffffffffccff5dfdf7bdffb8d77ffffffffffa5efeffadeff6ff0dff7fffffffff73bfebffffffffb88feffffffffff1cfb6fef9fffff72ff7ffffffffff25fc2dedff5eff3f6fffebfefdffff0b7bf7b3fe7feefb7fdf5fffffeff5fffcffeff7fff7efefcffffffefef4fefdefdbffcf7fafcffefdfffb3fbfbbfafcfff9f7bfefafdfdffbf7befebfeff7ffbbfbfbf3fbfbffeb7d77fedfeff7f3b7ffd7fdfeffff5dfffdd3fe7f9ff7fdf75fffffffbaffff3fdffbfffbbfdfcffffffdffadbffaffafbdfe7efbf3fffffffe6ffeefecfdbf7fdaffff6fefeffff77dfd7ffffffbf77fffe7f7f7fff
  | 9 => 0x7ffe7fd2e73ff7fefffffee3fbffff9ffbffb17e7fdfffffff5f17ffffdfffffbe3fdfffffffffcfc5ffffffffcff517fd7fffdfffeffc7fdffff3ff5f3cbfccfff7fffffb6bfbfffdffffefc2fefffefffffbf2feffefcfffce25fffcf7fffeffcbdffff3ffffff09efffdf7ffffafcdfffff7befebfca77ffbffffffbf2fffffbffd3fe15fffeffdffffffd57ffdff4ff5ff72bdfdffdfffffbf2fdfffeffffc7d0affdfcff7ffdffffffffdffc3d41ffdffffdfffeffc7fdffff0ffafecbfefbffbfffffd4fffdffcffffcfc2feffff3fdff7a3ffffffbffd3543dfdffffffffdfd3fffffff4ff6de3fff7fff7ffffb63fffff7bffff3c8fbffffcff7fd5cffffef4fffdffc0dfef7fafcffefc3bfb3fffbffbfc0fffffffffbfffcbfff7fffeffeff1fffbfffff3fff2ffffffdcdff7d9c2ffddfffedfdf70fff737fbffeddcf3ffb7fffbffd9beffdffffeffbf8ffffbfefffffacfffdff777ffef43f7f7fefd77fe90fffdddfdffdf64ff3fdbfffdffffff7fefeffffffacfffdfffff7f7f4fffeffbbbfbf683fdfaffffbbefe0fffeeefeffffb8ffcfeefffeffe67fdffffffdffff4ffff7ffffbffd8ffdfc7fedff42f7bf7fffeffefcbfff1ffbffb3fc2cfeffffff5fffcf3ff7fffeffeff1ffffffffcffff3afffbfbffaff8d3bfefffff3fffceeffeffeffecfc3bffdbffffefefcefffffffd7ffff33ff7fffff7f7f37ff7ffe7ffeed26f7fefffffefbd9ffff9ffbfff3ec3fdfffffff5fff0fffdfffffbfbf4fffffffffcfffc5ffffffcffd7fcc3fffdfffeffdf70ffff3ff5ffea5ccfff7fffffbefd3fffdffffeffbf8fffefffffbfbf8ffffb3ff7ffcd27ffbffffffffcdfffcffdfffdfc37ff77ffffdfffcffffbfb7d3ffff23fd7fffff7f7f37ff7ffebefffd2bbdfff7ffffffda7f7fafbbfffbec1fefffffffefff07ffdb7ffdbfbf45f7dfffffffffcbff
  | 10 => 0x58fbdbffbfffbfefcf0f9bfeffefeef6fc0effffffffaff5affffffffffddcfffffffffffcfacfffffffff4f2ffcffe5bffefff0f2fcffffffbbff33b0ffffffffff7ecfffffffffff6f3fffffffffffef23ffffffff32fd3fe3ffffffdfbd3f7fffffffdf4ff0eef7ffbfffeff3afefbfefffeffffcff7fffffcff1ffdfffffffe8ffe3ff3fffbfffef0ffbfeffeffff8fc0eedfffffefefeaefffffffefee8ffcff7ffffff3f8ff7ffffff471ffeffe7effbfff2f3fefffffff7ffbb50bfafffefffdd4ff3fbffffff6f3ffffffffffffcf3fefefffffa3bfd3fdbfbffefff33ffbfbffffeff4ce0df7bfffdffef8fffffffffff973ff3fdffffffcf73fdffffff0f6cfffffd3ffefff8f6ffffffffbb3ff0b3fbfcfffffff2dfbfffbfffdfef7fbfbfdfffeff32bffffefff94b7d7fffffe7fbfffcbf7fffffffdf5ff09fef7cfffffd97dfffffffbfef0bffffffffffefccffbfbfeff0a5effffff3ff3f6fe97fffffffff7bff07bfbfeffffcff1ff7fffffff5fcd7f3fbfdffffff2ffefffffff35b53ff3ffffff3b7d6bfffffffffd4ff0ddf7ff7ffffff37fdfffffffaff2bcff7fefffcff1ffdfffffffa4bfe3ff3ffe7fffffcbf7fffffffff8ff0dfdfffffb7dfa3ffffffffffee0bbcff7fffeff3f8ff7ffffffb13ffd3fdaf7ffffffe3ff7fffffffff4fd0ff7ffff7ff9b4fffffffffff9237f3fdfffdffcf73fdfffffffff3bfc1bbffffdbbf7d3fc6bfffdceffdff07fbffffbffffefcbeffffbffffffc7fffffbffffdff3fffffff7efe5ec3fff7fef3f7fe633bffffbf9ffbb13effdfffbfffffd3ffffff7f7ffebcfffffffffffdc4ffffdfc7fecce5effbf7fffeffcbdffff1ffbffb0aa7ffeffffff5fcebffff7fffeffcbf7ffffffffcff3afffffbfbff8b9afbffefffff3fcebffffeffeffe0f5bfffdbffffefcbeffffffffd7fcddffff7fffff7f1f7fff
  | 11 => 0xffffefff7fffccfffffffffffffcfffbfffffffffc1afbffffffffff0ef0ebea4bc2fa00fffffffffffffaefefffdefffff0ffffffffffffff3bffffffffffff8affffffffffff1e5a6b6b8ea75f00fffffffffffffaffbfff7ffef7df2fffffffffffffffffdffffffff771fffffffffffff3a69293f3dda300fffffffffffff5ffffffbffffbddcffffffffffff77fffeffffffff364ffffffffffff7df317d593ddf100ffdffffffffff1fde7f7dffefffffbffffffffeffff9fdffffeff7fffb7dfff8fdffffff2aa283cce72ff8ffffffbfbffffffbdbfffffeffdfe7ffffbffffffff6ffffffdfdbf7ffbffff7ffffffff1595c370dd33ad77fffe7f7f7fff7ffcdff7ffffdfffdffffffffffeff37fefffffdfeffc7f7ff3f7fdfff45dddc2b0aca8ffffbffefffffff5fdeffffff3ff3f6fffffffffffff7bffafffbfeffffcff7ff7fffffff414d4c3e3f4fa3fffbffefffffffb7f53ff3ffffff3b7ffffffffffffd4ff5fff7ff7ffffffbffdfffffff8eb2b03d3f8f5ccff7ffdfffffffbffd3ff3ff7fffdfbffffffffff7ff4ff5fff7ffbbffffffffefff7fff8b7ffc153fc557cbf7ffdfffdffffdffe3ff3ffe7fffffeff7fffffffff8ff8ffdfffffb7dffffffffffffa8a0a3cfe3acf8ff3fdff7fffffffdffe3ff3fffbdfffffffbffff7ffff8ffaffdffdffefeffffffffff7ff868e987e3f472ff3fdff3fffffbffbffd3fdaf7fffffffbff7fffffffff4ff4ff7ffff7ff9fffffffffffa61213f3dca3bcffcff7fdffffffffbffc3fdbfbfffff7ffffbfffffffff0ff6ff7ffffdffeffff7fffffff3171593dcf135ffcff7fcfffff7fbfbddffdfdfdfefdffffffffffefef77ffffffff67fd7ffffffffffff5595d663c8f28d77ffffffffffffefeffadeff6ffcfff7ffffffffff7bfebfffffffffcefeffffffffff7f5a6b6986a75572ff7ffffffffffb
  | 12 => 0x7ffefffffd2fffffffffffffdbffffbffbfffbec3fffffffffffff0fff4b6f6c3e3f00f3ffffffffffcffffffffdffded1dffffffffffff7dfffff7fffffd9ef7fffffffffffdbfff597d663c8008dffffffffff77ff5fcaffdffdfff3f6fffebfefdffff2bfffffbfefffffbffff7ffffffff114d433cbf1fa37ffffeffffffffb7f77feffeffff3b7ffd7fdfeffffddfffff7ff7ffff7ffffdffffffff2eb280fc7f2f5cbffffdfffffffffeffcfff7ffddfffcfdfcffdffdefff3ff7ffeffeeffd7ffffffffffff54dcde4bc2f88ffcffffffffffffff7ffebfe76ffdfff3f7febfffff7fffaffbffffffefffeffff7ffffff5b2f2d92bc5573ffdffffeffffffefcfffdefdfffcf7fffeffefdffff3ffffffafefffdf7ffffafdffffff1a6b438ca71ff2ffffffbfbfffffbffd3ff1ffffeffdfffffffffffdff4ff5fff7fdfdffdfffffbf7fdfff85fffc290aca4fcff7ffdffffffffdffc3ff3ffdffffdfffeffdffdffff0ffaffcffefbffbffffffffffdff0e8ea4bc2f8caff3fdff7ffffffffbffd3fdbdfdffffffffdff7fffffff4ff6ff3fff7fff7ffffbfffffff5171663c8f28dffcff7fdffffffffb3ff7ffef7fffbffffffffeffffcffdfffdfd3fff77ffffdffffffff269283f0dd23bc7fffff7f7f7fff7ffebeffff2ffdfff7ffffffffff7fafbbfffbfebfefffffffefff7fff4b6f6c163f4573dfffffffffdfffffffdfffffffc3efdffffffffffceff7fffffffff43fd7fffffffffccf55ddde6bcafa00ffffffffffffaf5fdeffffffffd0e6fffffffffffe27bffffffffff6cffffffffffffcff514d4f3ebf5f00ffffffffffffafb7f77fffffffef1b7ffffffffff1dddffffffffff9f3fffffffffffff3aeb2b0fd7faf00ffffffffffff5fffffbfffffffed1fbffffffffff15feffffffffff9ecffffffffffff7dab7ffc957ff500dbffffffffff53
  | 13 => 0x35bf7fffffffffffffebffffffffffdff0ddffff7ffffff37fdfffffff8e80303f3f8ffcfff3ffffffffffb1bfff7ffef7ffffffebffffffffffffdfd4fffffff7fffb7fffffffffa68013f3dda3bcffff77fffffffffff7ffc1fffffffbfffd7fc7fffffdffffff07fffffffffffffcffffff2fffc0fc003f5fbffffdff3ffffffffffdf543fffffffffffdfd3fffffff7ffffe3fffffff7ffffb63fffff53f3e6000facffffffffffcffffff7ffedec3fffffff3f7feeb3fffffffbffbbb3ffffffffffffff3ffff5b2f2fb0005ff3fffffffffcfffffffdffe15fffeffdffffffd57ffdff7fffff76bffdffffffffff6fffffa5fffc6800fa4ffffffffffffffffffbffcfdaffffffffffffcffffffeffffff0f5bfffffffffffcffffff3797c3f00033bd7fffff7f1f7ffffffdfff15ffffffffffffffd7fffff7ffffff2bdffffdfffffbf2fdfffc5fffc2800cacfffffffffffffff7ffeffd2e73fffffffffffebffffffbffbffb3feffffffffffff3fffff4b6f6c3c004ff3fffffffffffffffffffdf55bdfdffffffffffd7fffffff7fffde3fff7fffffffff6ffffff597d66000f28dffffffff5ffffffff7fffffcf67ffbffffffffcdfffdffffffffc37fff7ffffdfffcffff2eb283fcff00fcffffffffff3ffffdfff7fffef43fffffeff7ffed0ffffdffdffff74fffffffffffffffffacb0b3cff300fcfffffffffffcfffffffbffff683ffffffffbfffe0ffffeffffffff8fffffffffffff77fff87cfd87f30077ff7ffffbffd8fffffffefffd2bbdfff7ffffffda7f7fffbfffffee9fefffffffffff77ff5b6f6d96bf0073ffffffffffdbfffffbfffffcd3ffffffffffffcffffeffffffdfc3fffffffffffffcffff3797c3f0dd00bd7fffff7f7f37fffffdfff7ff1dfffffffffffff7dfff7ffffffffc2fffdfffffbf7f0bffc5fffc2b0a00cfffffffffffcfff
  | 14 => 0x7afabffbffffffefefbfbfffffffeeaffcffffffbfff86e1a60e3e0cfcdfffff7ffffffffffbffefffffff7ffe7ffffffff7feffffdfffffffff9ffefff3fe77ff85b1f70f170cf7dfffff7ffffffff5fbffcfffffbff7b7fe7ff7ff7fbffffbff7ffffffdff9fd9ffb7ffff750945d3e3f2f3ffbfbffffffffffffffffefefffffffffebff7effffff7ffffbfffffffffaff9ffbfdbeff60d45e3e37279ff7ffff7fffffffbdffffafefbffdfdfdffdffffdbffdffffffffffef7f7ff7ffebfecff835575336bd0cbf5ffff7fffffeffefefeffffffefefededff7fddeefdffffedfff7fffb7b7fbffffdff3f507e9ab94d9b0effffffefefffffffbfbfbffffffefdff777efff6ff7f7ffff77ffdffffdddffffdff7fd3789a385dd7fd12fefbfbfffffffefffffff7efffffffffbbbfbffbbddfbffffbbffeffffeeefefefffbffc28eeaae49e671cfbffffdfffffffff7ffffffffffb58ffdfffffffffffcf8fdffffffffff7fe0ffffffffffff5ffffffffff54c01f4ff3fcaffcfacfffffffffb53fff7fffffffffffe3ff7fffffffffdfd0ffffffffff9b4fffffffffae0033f3fcaffcfffff3ffffffff4a5efffffffff3f6fe97fffffffff7bffa7bfffffffffff5ffffffffff51400f3ebf5fa3fffaffffffffffb5b77fffffffff3b7d6bfffffffffddff5ddfffffffffffb7fffffffffae8030fd7faf5cfff5ffffffffff37fd3ff3fffffffffd7fffffffffff4ff0fff7fffffffff3ffffffffff8fc03c3d3fcf5fcff1ffdfffffffecffe3ff3fffffffffcffffffffffff8ff0ffdfffffffffebffffffffff8c02bcfe3fcfaff3f8ff7fffffffb3ffd3fdbfffffffff3ffffffffffff4ff0ff7fffffffffcffffffffff70017f3dcf3bdffcf73fdffffff4d6fffdefffffcfffef7fffffffffbfffbabffffffdffffebfffffffff5a402b8ea75ff2ffff9fffffffff
  | 15 => 0xf7d7fffffeff7fbbffffffffeffff5ffffdd3fe7ffff359970d0e8f2f3bffff3ffffbffffffffcfffffffffffdedf7ff9deffdffffedfff7ffff7b73fffffdff3fc372db0b2d0b8ffffffe7fffffffefffffffffefffbffe777ffff6ff7f7ffff77ffdffff9ddffff3fe7ff34d937d0f170df3efffffffffefffffffffcfffffffffffbbbbff7bbfdfbffffbbffeffffeeecffffffbffc8ee3ae063e077cfffffdbfffffffdfffffffffdffffde7f7dffefffffbffffffffeffff9fdffffeff7fffb389a30dcdcff12befbe3ffffbffeffffffbfbfffff7ffcdff7ffffdfffdffffffffffeff37fefffffdfeff8371f70b2f08cfd5fffe7fffffeffffbffeffffffffafbffffffffd3cfefbfbffffffecefffefffffff6fc86e5a66ebeec00ffffffffffffafffffffffffffaffffeffffffffd36effffdffffffeefbffffffffff6d385b5f75fd7fc00ffffffffffffaff5ffffefffff2ffffffbffbffffccfffffffffffffcffeffefefffff9828eeaaec9eec00fffffffffffffafffffffffffffafffff7fefffff47ffffffffffffffffdfffffdfff79278beba5dd7fc00fffffffffffffafffffff7efff3af7f7ffffffff7b3ffffffffffffffdffffddfff7f8e3759975d3ebf000fffffffffffffcffffffffffffcffffffeffffeff99ffffffffffff77fffbfffffffd8ecf6cd75e3eb7000ffffffffffff77fbfffffafffbc3fdfff7fffffffc3ffffffffffffffffdffffffffff92789a38dddffc00fefbfbfffffff8fffffffffffffafffffbfffffffcdffffffffffff77ffefffffffffb8878eebae5df7400fbffffdfffff72ff7ffffffffff2dfd3dffffffffbf7ffffbffffffff4f7ff7f3fe7feff07d57070e8f0fb7fffdfffffffff7efefcffffffefefefefdffdfffefffffcfffffffffbfbffbfefdfffbf387e90bcdcbf0effffebffffffffbfbfbf3fbfbffe
  | 16 => 0xffeffffffc9dfffffffcffffc7bffbffffffffc1ffff3b7ed0bcfc03afffffffffff3fffbfffff3fff2ffffffdedfffd9deffdffffedfff79fff7b7fffffddef3fd37edbbb6c038ffffffffffffaffffffffffffafffffff777ffef67f7f7ffff77fe9ffffdddffffff67ff37d9b7d5fd401f3ffffffffffaffffffffffffff5ffffffbbbfff6bbfdfbffffbbffe6fffeeeffffffb9ffcaeefaee6bc037cfffffffffff5ffffffffffffdbffffd7fffffcef7fffffffffffcffff5ffffff3fc3cfff37dd70f0e802fbffffffffff3ffffffffcffff3affffffbffbff3bbffffffffffffeefffeffcfffff83fff8ee3ae0e3c03fcffffffffffcfffffffffffffcffffffe7fffff36fffffffffffff9ffff9ffffff3fc3fffcdb3ff0f1401f7ffffffffffcfffffffffcfffc5ffffffdffdffcd7ffffffffffff7dffff7fffffea5ccffd35d75b36802cbfffffffffffafffffffffffffaffbfff7ffffe367fffffffffffedffffdffffffff43fff4d937d0f3c03f3efffffffff8fffffffffffffcfffffffbfffff2bbffffffffffffe7fffeffffffffc1fffcee3ff073c037dfffffdbfffc5ffdfffffffffcbfffadbffefffffffe7efbf3fffffffe6fffeffcffbffff06e5a06cbcecfc7fffdfffffffff7ffffeffffffffff7dedffdfddeffdfbffedff77ffff7b7ff7ffbdff3fd30ecbb3619b8ffffffffbfeffffffeffbffffffffffbf777feff6ff7f7ffbf67ffdffffdddffdff7f7ff37d0b4d53d3fdf3ffbfbffffffffffffffffdfdffffffffbabffbfbbfdfb7fffbbfbeffffeeaffeffffbffcae0f8ee2b2677cff7ffff7ffffffffdffffeffffffffebfbcfbfffffffffff3ffffffffafeffefcffbfffe28eea0ec9cef1cffffebffffffffffffffbfbfffffffffdcfdd7fffffffffffdff7ffffff73ff9febfecffd30d45b363d2cbfffffffbfefffffffffffefeffff
  | 17 => 0xef3ffdfffffffffff8f3fdffffffffff73b0fffffffffb000bb3f1bfafffff3fffffffffffef23ffffffff5afbffffffffffefef1fbfffffffeefffc6effffffff86e0066ebeecfcffddfffffffffffffaffffffffffd73ffefff7fffffffff3ffffffffffffbf50ffbffffff70005f3e3f2fbffff3ffffffffffffcf3fefeffffe8fffbffbfffffffff3ffffffffffffefcaeeffffffe28e00aec9eef1cffebffffffffffffff9fffffffff2f7dffffffbffffffcffffffffffff7ff0b7fffdffffcb700b0f3d0fafffffffffffffffeff32bffffefff95b7ffffffff7fbfffebfffffffffdffff59fff7ffff759005d3ebf2f3fff2bffffffffffffcffffffffff1afeffffffffffffff9fffffffffffbff07fffffffff87f0070f3f0cffdfddff7ffffffffff2ffefffffffa5bff7ffffffffffffebfffffffffffdff8dfffffffb789008dddfff12fee2bbfffffffeffff9fffffffffffffffab83ffffffffffffbe3fffffffeffecf3fffffae0f8ee002effcfffffffffcfffffffffffffcffffffffff7ec3fffffffffffe733fffffffdffff13ffffffd0fcf5003fdf7fffffffffcfffffffffffdc4ffffffd7ffcdf7ffffffffffffcffffff5ffffff0ea7ffff37dd70f000f2fbfffffffcfffffffffffcff3affffffffbfe3bbfffffffffffffebfffffeffcffc3ffbfff8ee3ae0c020ffcffffffff3ffffffffffffffffffffffe7ff2effffffffffffff3ffffff9ffffff17e7fffcdb3ff0c030df7ffffffff3fffffffffffcfc5ffffffffdff557fffffffffffffd7ffffff7ffff3ebfecffd35d75b003d2cbffffffffcafffffffffffffaffffffefffce3fffffffffffffcffffffbffffff0dffffff38feb0fc00ff1effffebfce7ffffffffffbf2fffffffffefd41ffffffffffffffd7ffffffbffffecbfffbf507ebab803db0effffffefc2ffffffffffffafffff
  | 18 => 0xffffdfffffffc3e4cf9f8dfd77d00ff7fffffffff43fd7fffffffffccff5ffff7fffff8fffffffffffffaf5fdeffffffffd0e6c2969eebdbf007bffffffffff6cffffffffffffcff5fffffffffffa3ffffffffffffafb7f77fffffffef193d697757edf00ddffffffffff9f3fffffffffffff3afffffffffff5cffffffffffff5fffffbfffffffed19357d7b97fe700feffffffffff9ecffffffffffff7dfffffdffffff57dbffffffffff53fadbffefffffffe28f1c1b8e8eeec6fffeffcffbffffaffff6fefeffff7fffdfffffffff7ffffeffffffffffe5ffeffdffeff1387c2dc7c7b1997ff7ff7fdffffffffffbfffdffffbffffffdffffffaffffd3fffbffffafbdbffbfffbfe68f0f03bcbe0ecef6fe6fffffffffaffffffffffffffdfdfffffffffffcfffffffffffffefed7fffffef7f64f8f8270f90eefb5ff7ffdfff7ffffffff7ffffdfffdfdfffffffffff4ffffe7f7fdbfff7dedffdfddeffdd0f0ec3d3798bf7b7ff7ffbdff3ffb7fdfbbffffeffffffffbfeffffffeffbffffffffef6ffcffe5bffef4f0f0ec2b13bb3bff3bf3ffffffffff7fdfffffffffff7f7fffffffffffeffbffffffffffbf777feff6ff7a73e3d43329ffffdddffdff7f7ff3fd9fffdff7fff7ffbfbffffffffffffffffdfdffffffffbabffbfbbfdfa333383e3e674feeaffeffffbffcfeefefe7fffffdff7ffff7ffffffffdffffefffffffffdedf5ffddeff9187c6dd577909f7b77fffffdfd3ffb7fffbfffffeffffffeffffffdfafffffffffffff5fdefffeeffff3f642969663d9fe27bffffffbfef7dfffffff7ffffdff5ffffffffffffff5ffffefffffbfb7f7777ffff6ff383d695653e9f1dddddffff7ff7ff3fdbfffdffffff7afffffffffffffffffffdfffff7fffffbbabfffbbfd9253d3b96be614feeedffffffbbfcfeefffeffffffdfffffdffffff7fdbffffffffffff
  | 19 => 0xfff3bfebffffffd12d3c3b868ee1cceffdff4ffbffffbffffefefeffffbffffffdffffffbffffdffffffffff7efe7ee7fff7f672f2d42319ff3fbf9ffbfb7effdfffbffffff7ffffff7f7ffffffffffffffffdfdffffef4fffdffdbffef0f0f42ccbc3bb33fffbffbfcffffffffffbfffdffff7fffeffeff7fffbfffff3fffbffffffdcdff7fddeffdc8ccc1fc7708bf737fbffefdef3ffb7fffbfffffeffdffffeffbfeffffbfeffffffffffdff777ffff67f7a4fcbc270e90fffdddfdffdff7ff3fdbfffdffffff7fefefffffffffffdfffff7f7fdfffeffbbbfbffbbfdf870f03bcbe074feeefefffff9ffcfeefffeffffffdffffffdffffdffff7ffffbffffff5fcaffdffdfff3f2c2941ecbcbfe22bfffffbfefffffbffff7ffffffff5fffcffeff7fff7ffffeffffffffb7f77feffeffff313d683747cdf1dddfffff7ff7ffff7ffffdffffffffaffff3fdffbfffbffffdfffffffffeffcfff7ffddff4cf8f81fc770ceff3ff7ffeffeeffd7fffffffffffff5fdff6ffbfeeffcffffffffffffff7ffebfe76ffdf6b2f2f82b1a773fffaffbffffffefffeffff7fffffffb7f7fb7fffff7ffdffffeffffffffffbfebffffef092d3d3b96bee00feffdfffffff9fcfffffffffffffcffffffffffff5fffffffffffff5fffff7fffffffe7183d7d5653f9f00fdffffff7fff1d3fffffffffffdf7ffffffffffff5fffffffdfffff1ffffdedffffddcefdd8fcedfd77900f7b7ffffffdfc3ffb7fffbfffff8fffffffffffffcffffffffffffffcef6ffffffdbfe0f4f0f4ecebd3b00bfffbffffffff0fffffffffffffaffffffffffffff3fffffffffffffcffff777ffff6f73a7febd673e9f00fdddfffffff77d3fdbfffdffffdf3fffffffffffffcffffffffffff3fffffbbbffffbbdcfa73f3bbebe600feeefffffffbbecfeefffefffff7cffffffffffff77fffffffffffff3
  | 20 => 0xfffbffcbbbfffff3af3c3b800eefceffffff0ffbffffbffffefcbefffffffffffcffffffffffffff3ffffffefffbeb3bffbfff8f0f03803e0fcffeffefccfffffffffffffebffffffffffffff3fffffffffffff3fffffffff7fe2ffefffe4fcfc240390ffffdfffff07fffffffffffffd7fffffffffffff3fffffdfffff7c1fdfffffeffdee7fff7f672f6d64019ff3fbfffffb17effdfffffffffd7fffffffffffebfffffffffffffc5fffffff7ffc1fffffff13d7c3fc00ff1ddffffff07fffffffffffffcffffffbffffffc7fffffbffffdff3ffffffffffdf543fffffdd3f3ec0037dcffff7ffffe3fffffff7ffffb63fffffffffffbc8fffffffffffffcffffff7ffedec3fffff6f2f2fc001bff3fffbffbbb3ffffffffffffff3ffffff7f7ffebcfffffffffffffcfffffffdffe15fffeff91d7d6dc037d0df7fffff76bffdffffffffff6ffffffffffefd4affdffffffffffffffffffbffeffcfbbff3af3c3b8e800fceffffffcfc3bfffbffffefefcefffffffffffff3fffffffffffff3ffffefffbffbff83fff8f0f03bc800fcffeffeffffb8ffffffffffffeeffffffffffffffcfffffffffffffcfffffff7fffff43ffe4fcfc270c00ffffdfffffdfe4ffffffffffffffffffffffffffffcfffdfffff7f7f4fffffefffeed26f7f672f6d663c00f3fbffffffbee7fdfffffffffffffffffffffffff5ffffffffffffff5fffff7fffffcf67ff37fe8374fc00ffdffffffffc37fff7ffffdfffcffffbffff3ffff2fffffffffffff3ffffdfff7fffef43ffb4fcbc37cc00ffffdffdffff74ffffffffffffffffffefeffffffacfffffffffffffcfffffffbffff683fff87cfc3bcc0077ffeffffffff8fffffffffffff77ffffffffdffff4ffff7ffffbffd8fffffffefffd2bbdf6b2f6faabc0073fffbfffffee9fefffffffffff77fffb7fffbfff55f7ffffffffffdbff
  | 21 => 0xfa3fffbffbffffffa003383e3eefcfffece0ffffffffffef8fffffffffffff3ffffffffffffff3ffffffffb2ffbfebffffffd92c013b96bee1cfeff4eeffffffffffffaffffffffffffffffffffffffff5ffffffffffec7feffffffdfffdc800c1fcf70bbffbf307fffffffffffedffffffffffffcffffffffffffbf0bffffffff4f6ffffffdbffef4f000ecebd3bb3bfff3b3fffffffffffedfffffffffffef7fffffffffffff2bffffffff58ffdffffffffff6cc0383fcff0eeff7fe0ffffffffffff5fffffffffffddcfffffffffffcfacfffffffffb53fff7ffffffffb7003f43f2dffffffdfd0ffffffffff9b4fffffffffffb23ffffffffffffff3ffffffff4a5efffffffff3f6c0029eebdbfe27bffa7bfffffffffff5ffffffffff5fcd7ffffffffffffaffffffffffb5b77fffffffff393c017757edf1dddff5ddfffffffffffb7fffffffffaff2bffffffffffff5ffffffffff
  | _ => 0

def cross9 (i : Nat) : Nat := (cross9Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def disj14Part : Nat → Nat
  | 0 => 0x3983fd0758001de3d7403ecd400450ff4de20f4005551ff3a0f87c035e378742e0dd009900000000000000ee41edcfec002651f8b82d0f000aa07b72b50f800e3a3b2ec0bcf401a53d78037cea0046000000000000003dbc3a935c001dd39783b90d00046f0ea0fde3800aa84ee3ff053c035dcb7bb8172e0066000000000000002f6c2df3b0002aade8b8ad3e000a8b0b70b5e3800e3acb52db0f3802aacebbb83f2400a800000000000000c3ba753cc800176c3c375673c00dde9d4de2d1400551f0bc2e5bc401d6f38346e3cd009900000000000000c3d79abcf400399c343bb933000665e6ae592e8008a8f0cc35e3c80279f343b917ce006600000000000000fc7e436e2c00275e4f474270c00ddf90dd0af04005d3bd2f8e5ad401c43c6c2ec8f2004300000000000000d4d7c2f930003aafcb4742fc800985f0bd083c8008cfe7dd24f3a8029accac6ecb31009800000000000000b6743760edf480083d755653d9c00d0dd5ea716a6000bd2f8e5ad4c8002d6c2ce87a1800000000000000005a5a576eedf480064f9b943320f00695de7de13430008525c75ed4fc0015581b7cea2c000000000000000097d51ee1b3af400929757ed69b800547b54836a2c000e7dd24f3aa80008eaf6ce9354a000000000000000052d2def9b3af4006cb9b9d3e24a004b7be592ea5000087d57573aba00044999b7f248f000000000000000039bbb8175a43800396c2e3884e500eee0bd69a5b90005ee37d842f5400f316d59299f100000000000000002dafa2961e6b80039783b90d04500be8aeadedb5100058e2bae55f5400fa6ba907e6a50000000000000000eb29ed3b9091400de8ece1e8b7a00a7b43969a59f000eb5a598e29ac00c696d7b211c30000000000000000ed6de1da319d400de8b8ad3e24a00b7872a5ed953000685e9abd99ac00caabab4f248f0000000000000000
  | 1 => 0xeb00000fd891cee1f8ec0008c7bb307b43960a41f7253b7a50002cbfa13796c0009933b500000000000000ed40000e3c9decf1f8b8000f04baa07872a50d813e1a387e9000dcbf0e3aeb8000e62fea0000000000000037c00020ef36e7183d740013d9c1dd0dd0ea716821d3cdb3a0031609d68fef40013f4a5b000000000000001ac00032ef36d3664f98003320fee605d07de134369285b1f003170cf745d980032e8fae00000000000000ecc0001e2ff4347e4f440030d90ddb90dd0ae06a459278bea001d6c916f8e84003e358da00000000000000d4c0003d3768399f86cc0028fe0735e0ab0918a78864f6c970022b7261f874c00293f47500000000000000fb00003ec2d2d76e7370003319cdde9d0de0d10a6551fd0f8003d2c9d6f7070003dc529900000000000000d700003dc36b399fb3b0003f247665e60e502e2508a8f60d4003e37279fb3b0003eca566000000000000003983fd000053dde3d6c023c00f5430ff4bd60003f7651ff3708c005f413796c3b00033b5000000000000002d83e3c0007fdcf3d7803d00045460f8fead00013e9a18f2b0fc005f1e3aeb834c002fea00000000000000c3ba750002c2d76c3c2ec24030ff3e9d4bd6001a7741f0b83d0c03f1e1f382d7b000f3b500000000000000c1ee634003c2f47c3c3b940020feeb98dead0034369270bc3a5c03f116f2c3ab4c00a3ea00000000000000fc7e434001f4275e4ecec240390f3f90db0f003e4741bd2b4d0c00fde13c74378c003c4500000000000000d4d7c2c003ac3aafcacec3c03f0b05f0bb090027c865e7d9758003a2a0ccb4f78c00ccb000000000000000fe3e740001f4a75e73b3940020feef9d0ef000343692bd0fcf5000fde53d383b70002c4600000000000000d717dc0003af7aafe3b3bc0024aa85f70e50002508aae70d45f003a2bace3b3b70008fa800000000000000
  | 2 => 0x2caf82961e681cd003c3c38c4e0470000f0fecff8b880002bae55f571c0028e987e3f47200000000000000ec6dc1da319c28a000ccc1fcb70b80000307ecddcf1a000e9abd99ae0a0028ebcf21ccb800000000000000393bb81742439dc003c3f80d0e5470000ff0df1b93640003cfe173575d00171593dcf13500000000000000eb29ec3b80914aa000f0ec3e37ab800003b0df19f735000ecbb3b1aeaa001717f314c3b80000000000000000343fc15e3fcd1114017ec54b405d0ff00073e829df4ff00e093e0b5e8fc02c293f4a5b0000000000000000181fd35e3fd1e2c4039d0d04546607f000e3b436ba07f0070d3f0c5f45c0183f2e8fae0000000000000000151ee0f7c36b183c017ed3d0c1d547b00036a2c8cff0d004f3cac2daa3c02ce94f525b000000000000000012defcf7c353a40c039d3320fee4b7b0002ea500aa80d00573cbf0fb51c01b7fcea3ae000000000000000029ed3cd881ceec3800e1e0f0bb3a7b40009a59f725f070098e0db3a1f38017b289f3b500000000000000002de1dc3d81ecfc3800ad3320baab787000ed953e1a70700abdcdb30ef2c02b4fc6a3ea00000000000000002fc3d61e7c1cf3c40342cc4b045bf0f000eceacd9a58f00af95e4b1ef8c02acbe358da00000000000000002dc1ef2d9c265dc800c1e8f70b3b70700098ddcf25bb20098e24bda13c40378c923c4500000000000000003bfc174253dde3d0037c0d0b445eff0000df0ae5555f000ef1724b5ef70006e3dc529900000000000000002dec2fc19ca65df000ac3f24baab7b0000ef153e3abb000bb2f0bda53d003b70e82c460000000000000097c00001f4ef6b113d740007cbc1d047b5480682c8cf37dd2000e8c2da2fef40007f1a5b0000000000000052c0000df4ef53a2cf98000f04fee0b7be590e8100aa07d57000e8f0fb15d98000ee2fae00000000000000
  | 3 => 0xb6753aa1ed688009355d5b97fe300d4ea537755f9000be24c364d03400000000000000008955e9daf599005a9add3b92934006c99d9fd6bf2006b74636555bd00087d4d37591240000000000000000648a766d5a6600b6750de14ddc80091d756cd553c00d4375ea76a8e000932f8eba64c8000000000000000089f5c1d5f534005a58cde54ddc8004cf9b8d3d24d006337e7deeb520008325c73a64d8000000000000000034faaaaea489004e4eba8ee5288006b2e6e2a8da7003aeabdb9aee9000be2b4d8624740000000000000000995f6b7a5199004d4ee2da212f4006e2767eea9b8003b8b9aaa9eae00068deaaf99a880000000000000000ee259595aa6400b1b3753b9292400b6aeae368ada00cdd4bd49a5370006d9b7d8e2bac0000000000000000668f6779526600a5a7635a32b6400b6babb53e24a009d8de8dedb53000689a38dd9bac0000000000000000ee2a9aa6a88a001882dd075853d1e003801fcd4f5460000e760f43f6750001f07c7c5c5f0015c370dd33ad00000000000000a6412dc1ec9ca610007c2dc7c7b1900001b707c1f93f000ec0bcf4bda5003c00fc7a3c470000000000000035b43a815e2b8d1001417b854e50500000ff73fc19ec0003ff053f075d003ffc153fc5570000000000000027642de1b11d6a00007c6dd6b7a1800000b773dc393f0002db0f390eaa003ffc3d35cf1800000000000000429a553ccac2d360001f9673f0fee0000e76d15a76510004375fc7f0f70001d773cdf3ad0000000000000083d51aa0f7432910003d7b93f0715000055936a788ec000c35e3cb72790003fc954ff15700000000000000585a436e2df40340038f8270f90ee0000e0ff07e46d30005c75ed4fce5001c1f4cf23c070000000000000050d2c2f933ac12a0038f83fcbf0a80000e093ca7c0ef00057573aba0ba001cdf4f31cca800000000000000
  | 4 => 0x37f43fc0033f6a09295d5fc03f218d0ff037001c11ffcfd0d30401043a000000000000008aa1fdcf00ce4c0f4c3ec0012f70a6e2e6e2c01bab030fb0db002c3f45cfd37d0c030ea000000000000000cea36f4b00cec4c3b9cd0002c1cfec1c2ee1c030dc3e734bd60019e425d0783d8803d3c10000000000000073cc27790073f5c1edc1c003c1ccfc1c3bad0020dceb707ead00352c1a507c3ab803d30e00000000000000f3381aa60083aaecefc3c003bc38afc9cdc3c03f038bf0f707001fc39a68d4927401241a00000000000000ec2f8fb300ecc8fc7dc1c001dc075dcecec1c0370c3f707b0f003dcc25932b4d8800d9c100000000000000bc3f4b7300bc35fb3bfc0002935aafe1d1dc003f238eff0730001bd375ef04c37001243a00000000000000668f737c0066c4fe3dcc0001dc875dd3b3ac0024dcef730ef000352c3a930fcfb000d9c500000000000000bdcaa2ac00892a4e42fecee4002052f2743ecbc00d10bfb9ea0bc00dcf3f2f80f8f401c4000000000000003df5c01535001fb403774fec0027137fa8350f000ee0dddedd0f800eb23d0b40dcf401e1000000000000003dfaa82e24002a0f4c3ed2a00030a6e2767eea8009030fb0eab3c00dcfcfd3ae0b38029a00000000000000cea1d5c5fa004c35b43773b0003a2b6babb53e000a8d0dd0dde3800eb24d937d0f3802b200000000000000cea2ba8ea80088c3bbb83cd8001dcc341ddb93c0037eee073655400364f0e41365c0003d00000000000000534c37784f00f1c3b9cd3458000fec1c376cf1400cde734de2de000415d07c2ebb4c03ce0000000000000073c415554f0055fc7f82af2c00255f85cdc394c0037fe0a707744003ecbe24c364d0002500000000000000981fcbf2f10033fc7dc1e50c00075dcf4740fc400cdf707d0afc800c1f932f8eba6401c400000000000000bc35c1d1f1001f
  | 5 => 0xefc0ec12ca056f0027c2b1bcd13bf0000bb2aedcfbf000ef2f0c9c400000000000000bdc001d4f4341f0037742fc0f4271b7003b43f24feeddd0000ef353eb23d000dd2f0fde100000000000000bdc002aca4892a5a80000fd8d3d3e2cd9c0007cf32e0b746360543d27507f4d000d0343f0000000000000034ca74001f37a54d40000e242ff0f2f274000bcbcd10b8b9aa09c2ed8a38fea000dccb1e000000000000003f3594002f345ab180000fd8d25f237ee80008cdff30dd4bd40a4377613d9b70002cffe10000000000000037cf64001337f5a580000e3cf67c337fa8000f04fee0d8de8d0d813e92389a3000dcff12000000000000003f3a98002c0baa37c00021ff2bad19355c0017fe315d0ea037715c11eccee0d00111043d000000000000008b51fc00ffcb5337c000215f1dcf191d74001553c0dd0370ea72a8281fc373a0032e0bce000000000000008bf1d400ff445f1ac000315f1dc3e4cf98003d24dce603707de2b4243a8371f0032f08cf0000000000000044f2b800ac8baa0f400012e52bb0d6b2e40028da77330ea0db92ec1b44cee370022f076100000000000000cb536c0053cbf1ecc0001e3f683cdf85cc0014fe037be0a707645f838878e49001d1341c00000000000000d81f8c00a3d8f2ecc000141fdc0cfdcf44003c530cdb707d0aeca8cc1a507ea0014ecb0e00000000000000fc358400a3745afb00003fc2439dcfb1d000173e337eee0730551b9364fe04c001d1343d00000000000000534f70005c53f1fb00003542d1cfedd370003d13ccde730de0de08e415d30f800362cbce0000000000000077c550005c7455b6413fc000fca7113d5c1fc00f31d04ff5370003d1ff3f24c0740034250000000000000009f5e81f003d1f4e42fec0002ca052f2e422c00bff30bfbbdb0002ff453f2b408c00fde1000000000000003dff683b003d35
  | 6 => 0x4a42decee42c804002941ecbcbfe20000a7b0bc2f6cf0005c07cf4fce500000000000000000ae82f353d2fb4013741ecf4271001683747cdf1d00005dd07c379f3000b40dcf4fde1000000000000000005e81f353d1f0a481ed2a12f50a002969eea9baa0000007bb3ec36cf0001f70f3b0cba000000000000000002fecfface8c35b43761b2366a0001697756ada1800000dd73f439f300037d0f3b0eb2000000000000000001fdcfface4c4298cd345ac1c3e0001f8df170dce0000e76de19e4350004373b4fd0cf000000000000000008366d4f73a5414ea29c2503b0d00036faa3d07730000baba9ee9b88000c3ae5cf731c00000000000000000c1fb28fd3f25858c1e50ddc0340038f81fc770ce0000e0ffcbdc43f0005c73a64d8c500000000000000000acae3f1bc2fa4a7435a32b4382003cbc37cad0b80000f0decf74f92000a38dd9bae1200000000000000000f8fb3a2ecc84e0eb80ec128a05002f2f82b1a7730000bf0bb2e9bcc000fcfe2f0756500000000000000000fe3f8f49933b133743b82925a2003e3f43e2dab80000fd0df137771000b4dd3b3aeb200000000000000000f737c5866c4001add3cdac3d3e40c019fd3f032e6b74000555bd27580f00375c1303f0000000000000070c0026d4f73a5000ee2dc2503f0f430027ee3d0cd13b8b000a9eaed8a70f00af9cec31e00000000000000f33001958f705a0033753cdac25f283c02e360e0ff3cdd40009a53776170900d8e0ff3e10000000000000073c003794373f50027635c3ec27c383c03b53320fee9d8d000edb53e92709008ddcff31200000000000000f33002a68c83aa001ac3ef2dfc0346cc0183d4ff02e6b0f000745fc2ff87200374d0342500000000000000343002e3f1bc2f0037436f2cf4271b4c02c368ed0f3dd0d00098f74f613d000d8e24fde100000000000000bc30037351bc35
  | 7 => 0x3dbc3a935c001dd395c1db8540007f0ea037714003ec00000000000000cb5ddc153500374b53d7ca3f00f32f6c2df3b0002aade8dccdd680038b0b70377140033f00000000000000ce9ddc153500388ea32b0ffa00cc3dbc0dd15c000df1d7436ccd40045f0370eaf2800c1f00000000000000c5ef6c2b0a00cb4f51d5c53f00533af83ba3b0003a8fab373abe80098e0ee0eac3c00ddc00000000000000ceaf6c2b350098cea1d5c5fa004cc3d79abcf400399c341ddb93c00375e6a711340000ec00000000000000f341dd95450037d25c3cfaca00c3c3d5ccf454000bbc1c376cf1400cd5733d483e80080f00000000000000f1c36e6bca00cbf2f414d0ca004f5a5a576eedf480064d9d9653f9300695d637715e500000000000000000155c1d5470340034faeac5c5b50052d2def9b3af4006c99d9fd6bf2004b7b6113407c00000000000000000449ddd5535c50060a8fceafaea002dafa2961e6b800395c1db854e100be8a727655f900000000000000000fa49c98565f5005b1397b22f5b00ed6de1da319d400de8dccdd6b7200b787327655dd00000000000000000ca89c9c525c500ae2f0b37aaae002dadc1d41e5dc001d7436ccd43400b707daaeca8e00000000000000000f0eb6a4bc25a005f1195952f5400ee6dcde54d9c800dd8ece1e877900b7373979a9de00000000000000000357436288a3800adaf2b3b51ad00b436776eecf4000a7eeac260e9f00d9ddbdd90767000000000000000002c3033bc9a2c00b5ff6b4141b50095975679b2a6400b6aeae368ada005d59b591aa74000000000000000008eb2b3be118f00eaac6c7a52ea00fa7bbaaba968800fa62e23a8be600eeea8ce8afb900000000000000000397435949a3400995f6b7a519900e8eba38a33bb000fab373abe9a800ae8ecaacdeaa00000000000000000caab6acb254a00ee259595aa6400
  | 8 => 0x1ac00032ef36d3664d9c0013f932e605d037715c12d30000000000000045ddc00135c52f44f2fc00c5c52f2f4000315d1dcefdd8ec002877983b037097929c2c2500000000000000c5f6c0020acac58fa32800538ff435800032ee36773a7ee80020e9ff3d0dd0dd90743741000000000000008eb280021b8ff4c5f36c0041c5353ac00023bb2bbdcfa62c0028be670e0ea0ce82f81b6400000000000000cb76c0021bc575cb536c0053cbf1d700003dc36b399fb1d000173e3375e60710340780ec00000000000000fb1d000174f537da4cf000f8dac3d700003543cd4bbdd370003d13ccd5730d403e20c80f00000000000000f52f0003c85acbfac4d000f8704f2d83e3c0007fdcf3d5c01fc00f1070f8f7270003d39a000000000000003ac9c1c400353a1f139437001ff2fa43bb8000f8a743ae2c23800eef00eee8ce0003bf64000000000000003d7403bc003c453dff683b003d353dbc0dc0021dcdf1d6c2e1c007543f0370df003c2c2500000000000000c5f6f42800cac54f53474b004ff13af83b80033b3a8faa2e23803eab0e0ee0ce00383f6400000000000000ceb6f43c00cfb0cea36f4b00cec4c1ee634003c2f47c3c1dd6403033fb98d727001e539200000000000000f2c1c9c400f13af13c1f8500f13ac3d5ccc003c14bbc1c2ee1c030dc35733b590025c82500000000000000f1c2f62800f2c5f2fc2c7a00f2c5fe3e740001f4a75e71d1d4003933ff9d0730001e53d3000000000000003d1c1dd0003407b5cfe3c400b53fd717dc0003af7aafe1d1dc003f2385f707100007c0ef00000000000000ce1d1dd000c538ea8cf0f800eaccee41edcfec002651f8dc0dc7c003b07b73370540033f000000000000003d5c01d47000072daf283f35003cfa43bb8ba8002743af343a8e800dc0eeecea0fc00ddc000000000000003d6c02e8fa00433df5c01535001f
  | 9 => 0xee2dcc25419c865000f0ec3d3798b00003b0fe1dec3f00000000000000003c3e60c83847000f233cf4ad3cb436742ec0f4271003e3d43329fff0000fd0f13677d300000000000000003033f0f82c44000fe3c4c4b53f9517543982a67a2003e3f43e2dab80000f503e2748e300000000000000003233f3348fb8000cf0f8f8eaccfa3bb82b8168a5400333383e3e6740000ce0cf3b9bec00000000000000003c3d90f83447000fe3f8f4993300181fd35e3fd1e2c4019fc54f106607f000715c12ff0000000000000045c01c1535c52f445002cf3f4fa3003437535e365d335402e3484d543d0dd00092f43f61000000000000008e80303e1b8ff44f50034b134ff10012defcf7c353a40c019fd3f032e4b7b0003407c0ef0000000000000051c01d5545f12f70f000eacaf28f002de1dc3d81ecfc3800cdd3f033bb787000655dd31a00000000000000f2c009c545f13aa32003378fa3f80017567cf6c27b383c02e360e0ff35d590001aa7486100000000000000a28033be8ba3f4f2f0007a42f2c5002ba3883bc3bccc2c033ab290cdcae8e000cdeaad9800000000000000f2c02acbc752daf33001958f705a002dec2fc19ca65df000cc173733bb7b0000751dd33f000000000000003d001dd0703407ad80033cf4ad3c003bb82b81f8a74fa003383e1acdceee0000cf2aaddc000000000000003d002ee0f81843bdc001d4f4341f52c0000df4ef53a2cd9c0007cf32e0b7b6110403c0ef0000000000000015ddc00075352f30f8fc003a3a8fed40000e3c9decf1f8dc0007c733b07873270541d31a000000000000003ac9c00065353a2f2f08002f2ff89580000df4e67b337ee80008cdff30d59b590a834861000000000000002eb280009b2ff43afc6c00123ac5e8c0000a38fbbcc3af34000e8acdc0e8ecaa0dc2ad98000000000000003aeb4000e71ada3f3594002f345a
  | 10 => 0xeb29cd355891c00dd8ece1e877900000000000000000d37a598a2d9800f596d62288f200278f2339532700ed6dc1d41d9dc00dd8b8ad3d24900000000000000000507e9ab94d9800f0ebaa4bc2aa00af2a0a26ac8b004d4e625e2526c00672765663d9c0000000000000000078beaa59d6c8005a6b6a8aa75a00f535958585740047469a9ce52b0006b2e6e2a8da700000000000000000f6c975822b70005b6665969b5500da5c6c7a52da00b1b2753ecad2400a7eeac260e9f000000000000000007d9b7d0e07fc00a69293b299a30075cf6741417500a5a6635e2ef6400a7fab943320f00000000000000000789a385dd7fc00aaa2a34fe6af00f53a9a84848100fabbb82b9a43800fa62e23a8be600000000000000000aeeb2c862e6400f316d59299f100534f6778535300e8eba28a3b6b800fa73b393e2460000000000000000028eeaae49e6400fa6ba907e6a500db1a9aa2ac8b00258363461c765c3003c0374d4d5470000f8d0dc37f9200000000000000002283cce72ff8000394372f1ff25a429b8ba8f88340031c1b8e8eeec0000c6e0fc3b6fc00000000000000001c037cfa3c07000ae82f353d2f18980dd15e1dc1e003838dcd47546000007ff2bc243f00000000000000001ddc2b0aca8f0002d6cf3f4fa31ad81ba3b33b1280031f1bbebeaa8000006ec3f836fc00000000000000001ddc3f35cfa80002fecfface8c42d0ccf457c143a0001f8df170dce0000e593ea5c02f000000000000000001de6bcaf28f00083ceacaf28fc16dc1d41d81ccf0003cedf17098b00003a7ec9dec1a000000000000000003ea4bc2f2ca000c0b378fa3f881a6635c2ec27430002bd673e0fff0000f8de1767792000000000000000002a3cfc7a3f8000c1f8585f13ac0eba2883b43bcc0003f3bb2b06740000caecdfb9b88000000000000000003e987c7f172000c1fb28fd3f2
  | 11 => 0xfb3a740002d2d76e71d1d4003933f000000000000000fd04c350013437f71515d000f13d75cf7344007535d715cc0003cd4bbdd3b3ac0024dce000000000000000d30d45b003d2cbf53b3a6000aacefac8b0a8008a8aeb01ed0fd8000ee1f8dc0dc7c003b0000000000000003b74d034d0002f3795c1d055003d278f203d1f00f44742decce40030b2f2743ecbc00d100000000000000037dd20f0e802da1b6f42a8bf00d33af4d4103a004f9583564df4003b337fa8350f000ee000000000000000359970d0e802f32eb2837cee00ec3af8b82a28008afa83b90b98001fc3af343a8e800dc0000000000000002eefa0e8bc03dc378742e0dd009937c554151f00552f6c0df15c000efdd8b8ad3d0008a000000000000000c372db0b2c038fc5fbb82b0a00ce8fa22a0eac00a80f4c3652e400307672765663c00d1000000000000000cdb3ae0b1401d64b6f6c2a3f00d3c5f1d5c5c5001f35b43772ec00373a7fab9433000ee0000000000000004d937d0f1401f38eb2b03f2e00ecc5f2ba8484002a3af83aa3b8003dcfa73b393e000640000000000000008ee3ae063c037ccb7bb8172e0066cb52ba8aac00a2d4d782bd3400399f85cdc394c0037000000000000000f6c45161c00039f85cdd85710037d81cccf2f200c3d4d5c0f514000bbdcf4740fc400cd000000000000000d35d24b36802caf4ec6e4bc200cbf834c4d0f2004f5a9a553ecad2c0064d9d9653f930000000000000000085b4d355d134005595d55155f10074ca764545750097d51aa1f76b0009355d5b97fe300000000000000000f6c45161c13000ab5ddc9575f5008a54fcdafada0097d50ce157cd40091d756cd553c00000000000000000d35d24b36ac000a5ef6c694a5a008af4d4d0fa700052d0ccf557cd4004cf9b8d3d24d00000000000000000835575336bd00055d99a6bcaaa0070f8b8aaa88a00
  | 12 => 0x12c2fd37ec13a6cc0183d4ff02e00000000000000087d00171c1303b54c01d4571f42f703000e2f2f88f002dc1de3d9c2cfdc800c1d4f703b00000000000000078700235d1340ef8c009c561f43aac200333a3acf80017427d36e43b3b4c02c368ed0f3000000000000000759005822bf2e1ac80338e93acf4f830007252f8c5002b838a3bf83ccf8c0302bc9a0dc00000000000000028e00ae89ecb1cf8c02acbe358dafc300191a3745a0029ec3fc091ceedf000cc173733b000000000000000fb000331d1342ff70015d154f13d2780033c5c27f40006dc1cc12f70b6f0027c2b1bcd1000000000000000f70004f3e2c2da5b002ea2bc5ad3fac000d0f8704f0017543dc2e67b3b7003b43f24fee000000000000000750005d3e3f2f3ae003373ecafecfac000a8a88a8a003bb82b82d39fcfa003383e1acdc000000000000000ae000ee2b2cbdcf70006e3dc529977c001545c745597c11ec000ef6b113d5c1fc00f31d00000000000000037d4507000303b2fddc0d400351f0af4fc1a003a4f4742dec0002f70b2f2e422c00bff300000000000000037d9708000f2e11b6643bc001ff13afc6c3a003ac5fa83b90000d39fc3ae2c23800eef00000000000000002eeb208c00efe03796c3b00033b537cf64390037f5e8c3a38000fbbcc3af38390004eec00000000000000028eea0ec00ef1c3aeb834c002fea3f3a9826000baa37f437400336e7183d5d56403931d000000000000000cdb0d3040104378fdddc1400c51f81f1fdc500c51f0f4c36400126f07672e6c24019ff3000000000000000cdb37d0c030de14b66643c004ff1c5f36f4100c535ecee434003f4347e4dcdc2403903f00000000000000078b49254013416f8c8c9c400f43af43f8f8100f43ad4d5c0c003cc0bbdcecec1c0370c3000000000000000d359758003d2c1f4f4f60800f8c5f83c4c7200f8c5
  | 13 => 0x27640de15d1dce10007c6dd5779090000000000000000002db0b2d0b8f003ffc290aca4f0001290fff8f5c0a481652e526d06002969663d9fe20000000000000000001f70f170cf7000d4c3e3f4fa30002fec5c5c52f35b43760ee36671001695653e9f1d00000000000000000037d0f170df30032b03d3f8f5c0001fdc5c5c51f32f03aa1bb2bad00013d3b96be6140000000000000000003ae063e077c003ffc153fc5570001fdcaffcb5350d0c0f517cc03a0038f81fc770ce000000000000000000575336bd0cb001cde4bc2f88f0008cce2f2f88fec6dc1d41d9c0cf000ccc1fc7708b000000000000000000e9ab94d9b0e0028ea4bc2f8ca000f0b33a3acf8a4a6435e2ef4343003cbc270e90ff000000000000000000a385dd7fd120020a3cfe3acf8000f8f8181f43ae8eb828a3b683cc0030f03bcbe074000000000000000000eaae49e671c0028e987e3f472000f8fb2a3d8f2eb29cc354091cee000f0ec3d3798b000000000000000000ecbb3619b8f00171663c8f28d000f233c5c27f44706981cc12b309002f2f82b1a773000000000000000000d45e3e37279002f2d92bc5573000cf0f8f8dac3b132743ec2d2572003e3d43329fff000000000000000000b4d53d3fdf3001213f3dca3bc000f7344447535fa3bb82b82439dc00333383e3e674000000000000000000f8ee2b2677c00171593dcf135000f73785c53f100242de1fd1dee1938004dd7f7319000000000000000cb70030511042f8fc01c1535c51f8ba0010fff8f5c000c2cd2e50de0f4f000e0e8d3bb3000000000000000cb70090e2d0fa14b40243e1b4ff18fa0030b538ff400303ba1bb3baf092c013a969ac1c0000000000000008ee00e0a3e0bdc8fc02c293f4a5b8bf001c5ff445f00181ba3bb3b93c68c03193e24eec00000000000000086e0060e3e0cfc45c0183f2e8fae44f0028eac8baa
  | 14 => 0x3cbf82971c001dd00000000000000fe0a707744003ec5ee0d36550001df85cdd857100375813c7f23300f3ec6dc1fb30002aa00000000000000b7073077440033feb54d33590002acc9cddc5310038ac2f0b33f200cc3cbdc1d51c000df00000000000000f707d0afc800c1f5373aeb96c034ef4ec6e4bc200cb5c11c5d1330053f8fb83ab30003a800000000000000ee0ec0accc00ddcaecfaeeab80298ccac6ecb310098ec25c5d1f2004c35b53a815e6b80000000000000000d4ea537755f90005ee0d365511400ab5ddc9575f5000b51d5da3f5b00a7652de1b19d4000000000000000094b7137755dd000eb54d3359124008e9ddcd535c5008aa5291ffaae0035b50dc15e5dc0000000000000000d4375ea76a8e0005373aeb96e4800a5ef6c694a5a000b51d5d53f54001898cdd55e5dc00000000000000006337e7deeb520000371f7396f580055d99a6bcaaa00545292ae2c0b000d0eba96442b800000000000000003aeabdb9aee90005ee37d842f54005b6665969b55005b53477a135b004f4cecdaa10d4000000000000000033b33939accf000eb5a598e29ac004a2667be114f00aeaf2b3b52ae00b2f13ba1b3bb00000000000000000c4ee4ea47eaa000aecfaeeaba88008eaf6ce9354a008aa5d5d5fa64005ada9babb3bb000000000000000006a6ec6ccfb1300086c5a66ebaac0044999b7f248f0064aabaaea88a004242decce42f50a002941ecbcbfe200000000000000000057070e8f0fb000d433cbf1fa30008fc2a3a3a8f4d40e0ce240de0f000f42ccbc3bb3000000000000000000e90bcdcbf0e002b438ca71ff2000f08372f2ff895811641f4e66b1001683747cdf1d000000000000000000970d0e8f2f3003280fc7f2f5c0004fc1a3a3a4f5a82990b98d393c0031c1b8e8eeec0000000000000000005a06cbcecfc0015c370dd33ad000a742d1f37a5
  | 15 => 0xb500003ec2f677300000000000000d9d0ed0e13436927d0b4003d3fdf3ae320003ecafecf5cab00084812afa00002b836bbdc00000000000000eee0ce0cf311aa8ae0f8002b2677cfb3b0003eca566db4ab000ac8ba235813fc0007fcd10000000000000004ff5370003d1ff1ff0d07400141f2fddc0d400351f0b51d41f001f530d02fec0002fd0f000000000000000bfbbdb0002ff451ff3708c005f411b6643bc001ff11f53443b001ff183f4374003c2e7100000000000000d0dd537001e51d3f0b41354013037a3c1dcd400f11f81f43dc500f11f434e76400102f070000000000000039d9bdb002e7741f0b83d0c03f1e1534267bc0053f1f1fc2f4100f1353cbdc1c0025c0df00000000000000f707b0f003dcc2553737d88035b41f4f4f60800f8c55c134773005cf1f8fb838003b83a800000000000000ee0e80e003b8f64aecb2c8c02aea0ccb4f78c00ccb0ec2f4f7300ecc43d3dcc00025dcdf00000000000000f730ef000352c3a5303cfb0035b4ff53b3a6000aace5f4292ac000ba2fa3bb80003bb3a800000000000000eee0ce000313eb8ae0f8ee002aeb8ce3b3b70008fa8ee8ab2ac008a880d02fec6440010f000000000000000bfb9ea0bc00dcf1ff3a0f87c035e1b6f42a8bf00d31f51d4153f0053358377475c001d3000000000000000dddedd0f800eb21d9370dc7c03532eb2837cee00ec1f52902e2c00a2c36dcdf45c000ef00000000000000b7372b5ee800c3ad07c1bbb4c038ff1c3ba6bca00cea3a82a2e8c00a8434e765ce4003070000000000000039d99eab14005c3f0bc2e5bc401d653436eaa8f00d3f1f415c5c5001f81b6777cec0037300000000000000d9ddedde100069270983d5fc401f3a282b37fce00ecf1f83a8484002ac2fbbaa8b8003dc00000000000000eeeaceccf800aa8a0ec2ee68c037cf343b917ce0066d3583aaa8c00a2
  | 16 => 0x313ba0bbc3af000000000000000c4ee00047eaa9dca0e00eea8ec3dca3c02ce94f525b83f001d5cf705f001a9ba8bbc393c000000000000006a6e000cfb136b880e0066e8ee0fc51c01b7fcea3ae70f002ae8c83aa001ac3d71e7c11e000000000000006b0f000745fc2ff07f0037551141f54c01d4571f42f541002e3335ca3003743571e741d300000000000000dd0d00098f74f615d900d8c2f5f41ac80338e93acf45c100373135cf1000efc16402fd0f000000000000003bf0000bb2aedcf5f000ef1724b5e5b002ea2bc5ad35f4001d43c54530037741742765d300000000000000ddd0000ef353eb25d000dd1735f53ae003373ecafec5f4002ac2c0ba2a7400001fc9dee10000000000000004b71370541d13f3b74d000d0342f2fddc00075351f0ba528003f2f5c4f40000ee40de0f0000000000000003b33930ac0ff053b7a50002cbfa11b6640009b1ff12faf2800132ff4b2c00001b8fbaf00000000000000004ee4ea07c2a9dc2eefa000bccbdc2fef40007f1a5b0bf5d4003f345f5ac0000bb8fb93c000000000000000a6ec6c0f8136b806e5a000bcecfc15d98000ee2fae34fab8002c0baa58c0003e2ff413600000000000000690d607705e42d385b4d001d1343754dcc00171f42f743acc00c1f42fec4000351d9c0ef00000000000000b707307989dcc25d37a50022d9b81f4f4c00282f8c5ac2f080053acf4b480003e2ef437300000000000000d90db0d907647417d9b700207fde1acb0800293acf4f43f4c0041f435f8c0002b3b683dc00000000000000ee0a80e88fb8b64aeeb20022e6760f874c00293f475d81f4c0053d8f1ef000035419dcef00000000000000b7302b0ee152c3ad30ec003619b8ff53b0003c8aaceaf8a2000ac8ba84f00001ec126f070000000000000039d09e0b12a65c3fd0f8003d2c9d65b2f0002bc5ad3f5c5d000c4741f
  | 17 => 0x83d695653e9f00d0dd5dd717670003d0b4d5ed4fc002c3030fc7a2c0081f5e9c5c5b500000000000000000929697756ada00545955936a74000659975d3aba0008eb2b0fd358f008aa4fcdafaea000000000000000009253d3b96be600c4ea4ee47fb9000ae2f8ee6b46400297c3c947a34008955e9daf5990000000000000000068b1f1bbebea006a64c66cf5bb00086c5a66ebaac004495d77315c300648a766d5a66000802dec6442fd0e000000000000000000a7b0bc2f6cf0001f07c7c5c5f000d433cbf1fa30002d42f3f1fa3358137415c764d10000000000000000005dd07c379f3000370dc7c5f53003280fc7f2f5c0001d41f3f1f5383650de05d81ce10000000000000000001b7769de83f000c1bbb4d938f0003fc694af24f0004291fcfa35c424a565ce502d06000000000000000000a7bb16e76c30004375fc7f0f700014f3e8f53a300083ec5c5f12f81b43760eec26710000000000000000005dd717671d300083d5fc7f1f30002b0fd4fa35c00043dc5c5f11f82f13aa0bb43ad00000000000000000004ee47fb99ec000c2ee68e637c0003fc954ff15700043ddacfd3531898c1d51e5c01e000000000000000000e0ffcbdc43f0001f7396f584f001cde4bc2f88f0002c6e3335ca358da83ab33b8128000000000000000000c0eccfb86fc0005a66ebaacb8001cdf4f31cca8000acee3f2ec8c0d0eb816402b90d000000000000000000bf0bb2e9bcc0003cfe173575d002f2d92bc55730003d3f83c5bf34f0cec1a810d60a0000000000000000003b0bb0cff0f000ecbb3b1aeaa002f2fb2344fb0000f233cf8aecc00252de0fd81ee10000000000000094b7000755dd13ff0700335c1302fa3c01cd545f11f83a0011fcfa35c000cecdce501e0f0000000000000033b30009accff05f070098e0db3a1534027be8b53f1a3a0033b43a3f4
  | 18 => 0x292c2fa894004330ea0fbb3c00bcc4ee3ff053c035d4b6f6c163f00734b53d7ca3f00f30000000000000004e0f4ecea800b030b30b3b3c00f0fcb52db0f3802aa4a2f6c3e3500b08ea32b0ffa00cc000000000000000c183cedf14008ba7343b6de000435d07c1bbb4c038ff183d663c8008d238c233d4f00f400000000000000043036faa3c00731a6ab593a8008ccf0cc35e3c8027953436d968f0073d25c3cfaca00c300000000000000083c2bd673c00ffc9d4fd4d140075170983d5fc401f3a28293f3cd00bc71cc3745450035000000000000000c243f3bb280074eee0ce6cf400364a0ec2ee68c037cf303d593cd0035534c37784f00f1000000000000000dc8ccc1fc4008bb707307fc800c3f932ecbba640185347c3e48c20047ac2f0b33f1003c000000000000000a4fcbc270c00ffd90df0df04007d33d0b4d5ed401e12c3033ccf20044b43fcbc1c1003f000000000000000b4bcbc37c800b85d09f093c8008e3659975d3a802b28cb0b3cf3100b8e82cccf2f200cc000000000000000f870f03bc80074ee0ac0eccc00becae2f8ee6b40164387c3d84f20047981fcbf2f100330000000000000000c7838dcd475006334e76de19e0000371f7396f58005595d663c8f2005442566d1f57000000000000000009187c6dd57790094371b7769de000932ecbba649800257c3c684a380089a5291ff5ad00000000000000000642969663d9f002959a7bb16e70008525c75ed4fc00114c0f3cba1c0034faeac5c5b5000000000000000006c2969eea9ba000b7ba593aa6c00087d57573aba000400d4f3e354f0060a8fceafaea00000000000000000292c2fa894a5003a8ababa9ee900058e2bae55f54005a6b6986a755005b1397b22f5b000000000000000004e0f4ecea93a0033833a3a9ccf000685e9abd99ac004a2b6b8e254f00ae2f0b37aaae00
  | 19 => 0xa73e0003329fffc9d0fd0d11277517d0b4003d3fdf3a6120003dca3bc75cf7000447535000000000000000fa330003e3e674eee0ce0cf1b9364ae0f8002b2677cf3170003dcf135534f70005c53f10000000000000002d2c03ec00b5430b8bbab0002ff8a18f2b0fc005f1e1a6b438c001ff21f139437001ff200000000000000012d3c3b800ee1c04ee4ee0003b9fc2e2f80ec00ede42d7c00fc003c4709f5e81f003d1f000000000000000115416dc007505d0370ff003c283f4373ff08030b4f85fffc2800ca4f0b51d5cf004f530000000000000009293d3b803ea18c0ee0ee003839fc8ec3ae0c020eb88ebffc3c00cf188aa1fdcf00ce4c00000000000000081c3d6dc030d0d54335590025c82fd05c35b003d2cba1c3fc6800f24f82f43cda00f24f00000000000000043036d64010ff33989bab002e778270bc3a5c03f11652436b8c0053f2f13c1f8500f13a0000000000000001c7c3c1c007047b707f0f003dcc1a5072bab8035b0ef0e8ea4800f8ca5c1387b3005cf2000000000000000f8b0f03803e0b8ae0ec0e003b8f9828ceaaec02ae18c8a8ebcc00ccb8ec2f8fb300ecc80000000000000001d3c3ec0007547e730ff00019e4355303cfb0035b4ff517166000f28d5743537c0057f1000000000000000672f2d40019ff339d0bf0002e77c3bd0fcf5000fde5192c2fb0001c43b5cfe3c400b53f0000000000000006e2f2fc001bab01b70b500026c8cfe70d45f003a2ba4a2f2fb0004fb0ea8cf0f800eacc000000000000000fa33338003eab8eee0ce0001bb774ae0f8ee002aeb8c61717f000c3b8668f737c0066c40000000000000000f0f42ccbc00b303b33b30bc00f0f3b2ec0bcf401a5196c03bcba00432daf283f35003c000000000000000357c0374d400470dd4fd40f4007711d9370dc7c0353269283f0dd00bc1743543d1f00f1
  | 20 => 0x4f000ec2b13bb333b0000bb0cff0fbb000bb2f0bda519002fb0b81c43ad80033cf4ad3c00000000000000035003f40d0d547cdd0000df1377715d000dd1735f53a60013f3dca3bc5740037c1c57f10000000000000002c294000bcbfe20b7ba590a82c0cf07d57000e8f0fb114d4000bf1fa330f8fc003a3a8f0000000000000000f0f4000bc3bb303833a309c0ff0a387e9000dcbf0e1a6b4000a71ff22f2f08002f2ff800000000000000013d680007cdf1d0459559068348e335997000e8f2f32eb280007f2f5c0af4fc003a3a4f00000000000000028f1c000e8eeec0a64c660f43b67406e5a000bcecfc1595c000dd33ad34ca74001f37a50000000000000009187c00157790990370b7729c283fc372d0032d0b8f85ffc0010aca4f8ba12800ff8f5c000000000000000642940023d9fe2205907bb16c36c385b1f003170cf7414d40023f4fa344f2fc00c5c52f00000000000000083d680013e9f1dd0dd0dd717431d34d937003170df38eb280013f8f5c81f1fc00c5c51f0000000000000009253c0016be614c0ea0ee43f819ec8ee3a0023e077c8b7fc0013fc5578b51fc00ffcb530000000000000004cf8c003c770ce4303e093ca5c02f835570036bd0cb54dcc003c2f88f7038cc00f2f88f000000000000000dc8cc003c7708bb707307ec9dcc1a507e90014d9b0ef0e8c003c2f8caac2f0800a3acf8000000000000000a4fc80030e90ff990df0de0764792789a3001d7fd12a8a08003e3acf8f43f8c0081f43a000000000000000f870c003cbe074ae0ac0eccfb8b8828eea0009e671cf868c003e3f472d81f8c00a3d8f2000000000000000dd0f0003d3798ba7303b0de19e435d30ec003619b8ff5170003c8f28d278f20005c27f40000000000000006b2f0002b1a7731a60b503a2688ccf60d4003e372795b2f0002bc5573da4cf000f8dac3
  | 21 => 0x2c0029ec94b542207b000b3ec36cf07f0070d3f0c5f41400c3e3f4fa3445002cf3f4fa30000000000000001140177454d505d0dd00073f439f34d900d0d3f0f538e80303d3f8f5c0b5001cf3f4f53000000000000000400029ee3d0fe20b7b0003aa6c0cf80d00573cbf0fb51400f3e8f53a370f000eacaf28f00000000000000043000ece3d0bb33383000a9ccff0a70700abdcdb30e52402b8e8753f2a32003378fa3f800000000000000083c017753e0f1d545900036a748e3709005d3cbf2f3a28030fd4fa35c82f000dacaf24f00000000000000040c031bb2b0eec6a64000cf5bb67480e0066e8ee0fc51801773cdf3ad70c0026d4f73a500000000000000034403c34c4d0479d0d000ecf74f92589008dd5f5f12a88023cfe3acf85c1003b3235cf200000000000000068c0303bcbe0ec6a0e000ccfb86fc8620066eb4ece414401f4cf23c07343002e3f1bc2f
  | _ => 0

def disj14 (i : Nat) : Nat := (disj14Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def cross14Part : Nat → Nat
  | 0 => 0xffff77ffffffffffff77fffffffffffdddbfdffbfffffefdcdfffeffffad980165bd4f5fffffcfd3bfffffffff77dffffbffffff37fffffeffffffddfffffffffffffccdfffbfff33ddc0175ddc67fffffc3defffffffffffcffffffffffffe93feffffffffff27fefffbfffffffb6ffffefff5eec03ba3eb3affffff0abfbfffffffffffffffffff7ff393fbffffffffffe7ffffffffdfffcf6ffff7ff31eec01b6dde27bffffe0dfdfffffffffcfffffffffffffddfffffffffffffdbfffffffffffff65ff7fffdfa2b80285a97b5ffffeedd3fff7fdfffffcffffffffffffe6bfffefeffffff3ffffffffffffff9afeffffbcfd7c037a369dafffffde2bffeffeffdf89f7fffeffffffddffffffffffffe7fffffffffffffe33fffffdfff234028b6bf8dfffeffd37ff7fffffff99fffffffffffff6ffffffffffffe7fffffffffeffbe1bfffff7fcfd74025b76dcadffffdf2ffdffffffffffffcdcffdfffffffffebffffffffffffcffffffffffff037fdffaf2afac0ec033cfffbffffff7ffccffffffffed3efbfffffffffcbfbffffffffff3ffffffffffff9b5fbfffc2bfae8dc019dfffffffffeffd65ffffffffcfcfffffffffffffcffffffffffffcffffffffffff46fdfff8f96f5d3ac015aff6ff7fff7ffd5effffffffff3ffffffffffffccdf7fffffffff3ffffffffffffb6d7f7fccd7f5e79c0198ddffffffdfdfd54fffffffffeefffffffffffffebfffffffffffecffbffffffffec0fffefafbbe3e0003f0ffffffffbfffbf0fffffffffeefffffffffffff23fefffffffffe2feeffffffffeaaffeffffd7f3da002eafffffffffffbeaafffffffff3ffffffffffffffffffffffffffffcfffffffffff7d1fff732fb8e9e580265fbfffefdfffdeb5fffffffff3ffffffffffffff32fbffffffffff3fffffffffff79ebfbf33fd4fdd740267eeffffffefefeab
  | 1 => 0xffffffdffffbffffff7ffffffefffffdfdffdffbfffffefdedfdfaff732d9869659d465fbfffefdebfdfffffffffdffffbfffffd7ffdf7fefbfffffffdfff7ffffffddfffffbfbf33dd47d5559867eedffeffefefebfffffffffeffffdfff7fdffdfffbff7fffffeffff3fdfbf6ff7dfff0ffa52afa40ec3f3cbff3ffdffc3fffffffffffffffefbfdf7fdffdaff3ffffffffffffcffff7f7ff7bfff9fff42afa68ceb51d7ffbffdffe7fffdffdfdff7fffeffffffffffffbffdfbffffff7fffcfefdff77ffbfff8fff2168e8b6ba8deffcfbffffe3feffffffdfbffffffffffffffffefeffffff7ffffffeffeffbfbbfefff6bcfd76525a369cadffffff2ffdaffeffffffbfffffdfffbffff7fffffffdffffffbffff3fbebfbffff7fff45a2bbaa85a97b1fbffcfff7ffd3fdffffffffbfffefdffffffaffefcffffffffbfffffbf7fffffffeffffa4f57b536a369d2f7ff3ffafffebfeff77ffffffffffffddffffffffffffddbdffdffbfffff4dbedfffeffffa0016965bd4f5ffcfcefffbfffffff77ffffffffffffdcfffdf7feffffddfffdfff7fffff4d7fffffbfffff0017d557b8efffccfbffeffffffffcfffffffffffffb7fffffffffffffdbffffffffffffa7bffff7fffdfa003aa85a97b5fffacbff7fff7fdffcfffffffffffffb4ffffffbffdfffffffffffffffffb57fffbfffdfff003ae8f6baadffd8ebfffff7fefff8fdff7fffeffffb7fffffffffffffffffffffffffffb377ffffffdfff0028e8b6bf8dfff8ebfffff7fffff9fffffffffffffdbfffffffffffffffffffffffffefdb7fbfffff7fcf0025e5b76dcadfec37f3ffdffffffc9ffbfffffdfff37fff7ffffffffe7fffffffffffffb7bffffffffd5f003ae8fabfb1fffa0bffffff7fffff9ffffffffffdf1bfffeffffcfffe7fffffffffff7f9bbffffffffb4f0035f6bb6dd2f7ef07fffffefff
  | 2 => 0xfffffdfbfffffffffffffffffbfefbfff7ff7fffceefdff7bfffeff8ffff56d2da3aacaeffcfffbffe3ffbdfffffeffffffffffffffffffefbfbffffff7fffcfefdff6fffffbf8f33f54dcd359a47eefcffffefe3ebfffffffffbfffeffffffffbffffeffdfffffbbfeff3fbeffbffffbfff05a7bbe3e03c3f0fbffcfffbffc3ffffffffffffff3f7fffffeffffffffdffffffbffff3bbeffbfffdffff4127b8e9e59d661fbffcefdfffd3ffbefffffffffffff5ffffffffffffe77ffffeffff3fdd3fefffffff4ff00aefb53ed7f3e3f73fffffd3fffff5ffffffffffffb5fffffffbff3f577ffffffffcff5d3fffffffffbff00eefb6bcef51d1dbffffffefffffbeffffffffffffdbffffffffffffe7ffffffffffffd6bffffff7fdfff0096f5d3ad6d5a956ff7fff7fffdef5ffffffffffff99fffffffffdf75fffffffffffff767ffffffff7f7f00d7f5e79e6598553fffffdfdfd7fcfffffffffffff77fffffffffffffdbfffffffffffb9effffffdffff700fb8e9e59d665aabffefdfffdfffcfffffffffffff66fffffffffefbfaffffffffffffaddffffffffbfbf00fd4fdd759a67aaffffffefefebfd7ffffffffffffeeffffffffffff7affffff7fffcf6edff7fffffff8f00f56dedb7bacfcefcffffffe3fffc7ffffefffffff77ffffffffffff7bffffffffffff2cdffefffffffbf00f74dcd35de478affffffffeffff7bffffffffffff5fffffffffffffbdbfffffbffff3b3effbffffffff4007bbebe5bd7f1f3bfcffffffd3ff4bffffffffff3f57ffffefffffffbdffffffffffffb1efffffffffff7007f8fde79de63a2fffffffffdffffff7ff7efffbffffdff7ff7ffdffffdfffeffffffffff5ffdff7f5fff8f94d5d30d6c5aff6ff5ffd7fffdefffffffdfff7ffffdff7df7ffdf7ffffffdffffbfffffdffdffff4f7fccd5d5c71e6498ddeffdffd3dfd7f
  | 3 => 0xffffffffcecffeffffffffffebffe7dbf3eae00f2affffffff46afeffffffffffed6bfeffffffffffbffdaffffffffff3ffffffffffffcffff5dbdbd979008f1ffffffffbd1effffeffffffded7fdffbffffffbffd75fffeffffc74ff7ffffffffffffffe7cabea6300d3dffffefff45df7fffffffffffd7ffffffff7fffdffcdeffffffff773ffffffffffff8fff75feabe963008fdffffffff35dff7ffffffffffef7ffffffffffffdfc75fffffeffbaafffffffffffffebffdef77359e00eaafffffffeaaafffbffffffffffebfffffffffefffef3afffffffffbbfffffffffffff33ffdaf77b596006ceffffdfffbaebfffffffffffffbbfffefffbffefffe2bfffffffffddfffffffffffffd7ffad3d8daf900351ffeffffddd1fffdffffffffffd7ffffffffff7fff7c5fffffffffddffffefffffff713fdaa3fcfed500746ffdfffffdb6ffdfffffffffffbbfffffffffffff7e8bfffffffdfff7ffffffffdffffdfffffdfddfdffbfdfffeffedffd6ffff8d996865ad495ffbffeffdbffff5fff7ff5efffbf7ffff7ffffffeffffdfffeffffffffff7fdff7ff97ff239cc7d34d5c66bfeffeffe5fffffffffffffffeffeffffffbfeffffff7fffffeeeff3fdfbfeffeefff4ffa5aefb13a16b3abff3ffeffd3fffefffffffffffbf7f7ffffffbffffff7fffffeffff3fddbfefff7fff4ff21aecb536d5e26bff3ff3ffd3fffffffffffffffefbfffffffffeffbffffffffffffbfdffffffffbf5ebfdf82bbaa85a9595ffbfefff7aff7f5ffffffffffeffeffffffffffefeffffffffffeffbfffffffffe6fdefb8f96f513a1695aff6ff7faf7befdef7dfdff77ffcfbfffffffffeffbf7ffffff7ffffff7fffff7fbfffb5ffc2368e896b58ddffefffffed7ffdf7ffffff7ffcfffffffffffffdf77ffffff7ffffff7effbffbfff7f7fccd765e5966588ddfffff3dfdfd7f
  | 4 => 0xfff6ffffffffffffe7ffffffffffe7403e6eecfc3fdfb76fffffff4ffffaefffbefff7fbfe3f7fffd3ffffffedffffffffffffe7ffffffffffd6403a58ebbc3efd794ff6ffffbffffeefffffffffffff3bbbffeffffffffafffffffffffffafffffffffffd803cb61749f1fffea3fffddfff7fffbbfffffffffffff47fdfffdffffffafffffffffffff8fffffffffbfac03eb43735ccffff83fffffffbffffd7fffffffffffdc73ffffefeffff9ffffffffffffffcffffffffff7ac027f57f37ceefdf97fffffff8ffff57ffdf7ffefefdcfbffffe3fffff9affef7ffffffffaffffffffff7bc026b6377dcdffffa2fbfffff3ffff77ffffffffffffc77ffffcfffffff9ffffffffffff3fffffffffffbd803dbb9fcbf1fbeafbffffffff4ff7bbffefbfff7fbff0ffffffd3fffff8ffffffff7fff3affeeffffffbdc03eb2377df1fffba3ffffffff7ff7fbfffffffffffff07fffffdfffffff66ddffffffffff77ffffffffded54009cbb2fefffdddc4fff3fffffffd7fffffffffffffcbecffffffffff73feffffffffff577f77ffffaf1dc00dddd357fffffd4dfffdfffffffd7fffffffffffffcd777fffffffffeefffffffffffff93fffffffd6764018ebbc3efd7f7dd6ffffbfffffffb7fffffffffffff0efeffffffffff3ffffffffffffd93fdfffffa73e402ecdd417ffbfff74ffffdfffffffb7ffffffffffffd077f7fffffffffcffffffffffffefbffffffffdbd803b8ecba0ffffffacffbfffefffffe3ffbfffffffffee83fffbffffffffffffffffffffbefffffffffda880361749f1fffffae9fddfff7fffffebffffffffffffe7d3ffdfffffff98fbffffffffffefbfffffff7bffc0336eef8afffffe3afffffefffffed3fb7ffffffffffe2bffbfffffff99ef7fffffffffbeffffffff7bea8036377dcdffffb63bfffff3fffffedffffffffffffff71ffcffff
  | 5 => 0x69fdffbfbfffbf5fffffffffffff00277b59abbef2b16bffffffffffb5ffffffffffffff0ffbffffffefff7affffffffffdf5afffff7ffffdf0027cfeb9dd753b28fffffffffffd5ffffffffffffff37fffffffff7fffffffffdfff7ffffffffdffffdff5d9d9d8593c0f1fffeffedffd6ffffeffffff5ff5fdffbffeffdbffff5ffffffddfffffffffdfffdf7feffdad559494b32cefffddddffbe3ffffffdfffffffefffedffbffcffffbffffff7feffffffffffffff77ffffad1d8d8d9dc351ffeeffedff7cffdffffffff5ffffffffffcff73ff7fffffff7fefffffffefdfffd77f6fdaa1dcdcd5d1346ffdfdffdfff9fdffffdfffffffeffffdffdffe7f7fefffffffffffeffeffffffbfefffffe75a726aecec2adfbfeffeefff4fffffeff7befff7ebff3ffeffd3fffefffefffffffff7ffffffffbbffffe74a3e26247c3ddfbfefff77ff4fffffefffbefff7fbff3f77ffd3ffffffffffff7f7ffffdffffffbbff37576a3e1623783dff7fefffffdf37ffdffffffffffbf7fffff7ffcdfdfffffffeffbfffffffffffbfefffffd6767258eaac2afd7f7ff6feefafbffffff7fefffffffffffaefebeffffffffdfbfffffffffffffffffbfe7affe3f16e278aefdff7bfffeff8fffff7ffdb7fbefeffcfffbffe3ffbffffffef7ffffffffefffffffffb7aeaa6b43735ccefdfb6fbfffff0fffff7ffdf7ffefeffcffffffc3effffffffffbfffeffffffffbffffefbda5b1bb8ecba0fbeffbffffbfff0ffffbfbefbfff3fbffcfffbffc3fffffbffffffff7fffffffeeffffffbda0bcb21749f1fbeffbfffddfff4ffffbffefbfff7fbff4ffdfffd3ffff76ff7efffbffffddffffffffffe7c01dccdcf33ffff4cffffffdfffff9cffd7ffffffffc3f7fff7fffffff65ffddffffffffddffffffffffdec01949cbb2fefff05ddffff3fffffddffffffffffffcfbbffcffffff
  | 6 => 0xfdffffddffb7fbffffffdffffdff5ed55941c3b0fcff7ddddfbff2bffffffffffdffdfffdffffffcafff7ffef7f77effdbfdffffffff77ffffa719cdccdcd317ffb7fffddffddffffffffd7ffffffff6ffdfff77ffdffdfffffdffbffbfdfffffffbff3f56767a50e3b83cfd7f7ff6bff7bfffdffffffffffbf7dffffbfdefff7ffefffffeffdffdffffff7fdfffffa71a4e6eccd417dfbfefffdffd4fffffefffbefff7fbf73ffdff53ffdfffffffff7f7ffffffffffffbfff75da8bc961348f1fffffbfffddef77feffffffdff7fdffbffffdfbdddf5fffffeffbffffffffffffffffbfedaf773596a268affffdffefaebfebfffffffff7fbfffefffbfeeffafbbf7ffffef7f7cfffffffffffbfff75beaa6963378cd7fffb6fbffdff3fffffffefffffdfdfffffffffcfdfffffffbf7fffffffefffffff7f7fd2a3fc7e55d1746eedff77ffffff8fffff7ffdf7ffefeffcfff7ffe3feffffdfebfbfffaffffffffbffffef9ce77359aaaea2b7fbfffefeefffafffffffffbfffbffffbffefffebfffbffffffffffdffffffff7ffffdfad258dab9dc351fbeffbfdff7fff4ffffbffefbfff7f3ffcfff7ffd3fff5ffffffffffffbdffffffffffff003dbd9793c8f17b6fffffffdeffff8ffffffdff7fd59bffffffbffff5edffffffffffffeeffffffffffff00377b596b36cea55fdffffbebfffffffffffffffffecfffbffeffffbffafffffffffffffaffffffffffff003d8daf9dc351fa8ffffdff7fffdfafffffffffffff33fffff7fff7fffaffffffffffffeafffffff7f7fd003fcfed5d1746ee8ffffffffffdfffffffffffffffe67ffffffff7fefd5ffffff7ffcffbdffffffffffff003fe7d773f8cd6e5ffffffffff7ffcffffefffffdf4dbfffffffdffffd2fffbf7fffffffaffffffffffff003fc7e75dd7476e8fff7ffffffdfffffffffffffffc77ffff7fff7fff
  | 7 => 0xfffffcfffffffff5e7003b8beb2efffff27fefffbfffffffb6ffffefffffffb3fefffffffffff0abfbffffffffffffffffff75e7002f8bfe3bfffffe7ffffffffdfffcf6ffff7fff7ffcb7fffff7fbffffe0dfdffffffffffffffffffff5e2002e8bff33fffefe3efffdffffffeef2ffff7fffffffb7fffffffffffff0dfdfffffffff3fffffffffa5670019897f3efffffe7fffffffdfffffa6ffffefffffffb7fffffff7ff7ff0fbfbfffffffffcffffffffdbdb003a6fc9c6fffff3ffffffffffffff9afeffffbfffff53fbfeffafffffde2bffeffeffffffffffffffdbda002e3bcdc3fffffebfffffffffffbedbf7fff7ffffff5ffffffffffff7570ffdfdffffffffffed3efbbdb7ddd7d80135fffffffff3ffffffffffff9b5fbffffffffeffeb7bdfffffffffeffd65ffffffffff3fff99dbf6de780107fffffffff3ffffffffffffb6d7f7ffffffffffe65dfddffffffdfdfd54fffffffffeefffeefcefb9e402e8fffffffffe2feeffffffffeaaffeffffffffff7abfffffffffffffbeaafffffffff3ffff66fc3fedb402f8ffffffffff3fffffffffff79ebfbffffffffffd9aefeeffffffefefeabfffffffff77fffeef8beecb002f0ffffffff773ffffffff7ff71cffbfffffffffffbbffffffffffffefcabffffffeff37f7777fa3eeeb802f3fffffffff77ffffffffeff75df7b7fffffffffddfffffffff7dfdedcbffffffff7eddfddfab7dd7754039dfffffffffddfffffffff7f9b7fdddfffffffffebfffffffffdf7f777cdfffffffffddfffdadbd6765401c5fffffffffddffffeffffffd67dfffffffffffff6ffff77ffdf7f7ffd4efffffffbdeefeeaf6feb99ec036efffffffffeefffffffffbfeeafeeeffffffffffebffffffffefbfbbbf2ffffffffdeffffae6cebd9e40278ffffffffff3fffefffffffebaffefffffffffffbbffffddfffffffbea3
  | 8 => 0xfffffffffffefbb5a7d91788bd35fffffffffffcffff7f7ff7bfff9fffdeffbebfeffbd7ffbffdffe7fffdffffffeff7ff7775e2382e8bfe33fffefefefffdfffdffeeff7dff7b7f7ffffffffff7fbfffff3dfdedefffffffff7fdffddf0a7d93702971dff7fffffffff7fffbf7f77df7f9ddffeffbfbffffbffffbffdf7e777effffffffbfeffeea567e919896b2effffffffefffbfdfffffbeefbfeeeffffff7fefffff7ff7ffefbfbbbfbffffffffbfffef5b1be6a26fc9c6fffffffbfffffbf7fffffffeffffadfffffffbbeffaf7ff3ffafffebfefffbffffffff7f5b1ab6e23bcdc3ffefffffbffffff7ffbbfbf7fff73dffffffffffffbf7ff37ffffdcdffff77ffffffffffee0077dd7730f8ffddfffdfff7fffff4d7fffffbfffffdd7ffffffeffffccfbffeffffffff377f7ffff7ffaf0063d9657c7effddfffffffffffff4dfeffffefffffddffffffffffffc5dffffbffffffffafffffffffff500b82e8bff33ffea3efefffdffffff23ffffff7ffffeefffffffffffff3777ffdfffffff3fffffffffffa500e919897f3efffe7fffffffffdff66fffffffeffffeeffffffffff7fd1dfefffbffffffcfffffffffffee00ddf5d632b8fffffffffffffffffb57fffbfffdfff297ffdffbfffffd8ebfffff7feffffaffffffffffdb00b6ee3bcdc3ffeabffffffffffffda3fbf7fff7fffd7ffffffffffffef37ffffdfdffffc9ffbfffffdf5f00dde2debf8dffe7fffffffffffffb7bffffffffdff2bbffefffffffffa0bffffff7fffff9ffffffffff5b00f6e27fcdc7ffe7fffffffffff7f9bbffffffffbdf57bffffffffbf7ef07fffffefffffff77dffffbff77dd000d37fcfbffffddfffffffffffffccdfffbfffffffc7df7ffefffffffc3deffffffff7f377ffff7ffaf4d0019657c7effffddfffffffffff6fd8dfffefffffffd7ffffffffffdffcefbbfffff
  | 9 => 0xfffbffeff7ff37573a3ee2bbfec3ffefffffbfffffbffffaff7dff7b77ffffffffffff7fbff7f7dfdedefffbffffb7fdffdd5a37dd6256978dbffffffffffff7ffebff7fdf7fdddff7ffffefffffff7ffefdf7f777effbffffffffffdf5a1bd66257c5c5bffffffffffff7f6effffffffdff9dffffffffffffbf77f3df7f7fe7df7ffffffbbeffee0f2feb80ed6b4efffffffbfffffbfbffffbfefbfeeafffffffffbfffbffffdfefbfbabfbf5ffffffffffff00e7f91f88fd37577ffffffffcff5d3fffffffffbfff4ffffffffffbf1dbffffffeffffffaffffffffffff00e7d93703d71da73fffffffff7fdc0fffffffffdfff5ffffffffffff377fffdfff7fffff5ffffffffffff00dbf6de78cd075fffffffffffff767ffffffff7f7fccfffffffffddf553fffffdfdfd7fcfffffffffffff00fc3fedb732f8faffffffffffffaddffffffffbfbf33fffffffffeefaaffffffefefebffaffffffffffff00dbd67657c5c5af3ffffffffffff68ffffffffdfffcfffffffffffffd57ffdf7f7fffdf3fffffffffffff006cebd9e53278faffffffffffff4bdffffffffffefffffffffffffff6e9dfffffffbffb4bffffffffff3f003f3fe2bffecbbdffffffffffffb1efffffffffff713fffffffffff7a2fffffffffdfff3bffffffffffef002febc0ed7f4ebdffffffffffff03efffffffffffe5fffffffffffff73bfdfffffffbfffffffffdfff7ff99d976dc70cc07ffffffdffffbfffffdffdffff4f7fffdff7f7dffddfddeffdffd3dfd7fffffffdffffbff66dc37cd3730f8fffffffdfff7ffffffddfffffbfbffffddfdf7ffeefeedffeffefefebffffff7feffffffdad9565457c4c5ffffdfefdff7fffefdffddfff5fffffdff7f7fffdfff76ffdf7d7fffdfff7f7f7ffff7ffae4c63d9653078fffffffdfff7ffeff6dfeffffafeffffdfffffffeffffddffffebfbffb
  | 10 => 0xffffffeff37f77ffffbfefbffffbffffbfbfb74ffdfffffaff751f7b7fbffffff7dd7f7fbfffe7dfdedcb5ffffffeff37f77fffebfefbf32fbffffffff773ffffffff6ff71cb7b7fffffffffd9aefeeffff7dededcabffefefbfe9bffbfffffffffe33fdfefffffdfb3ffefffb5ff79a6bbdffffffffdfebbfffefefbffeef7e29fffffeffbaafffffffffffffcbeffffffbfbeaaffef7fdffdea2a7ffbffffffffbf6bfafdffbffadffed1afffffff7eddfddffffdff7de97fdffbfffffddcff7ffefff7d991fdddfffbfefefe97fdffffefdf7f777c5fffffff7eddfddfeffdff7d613fdfffffffffd17dfffdfff7f9b6fdddfffffffdfebbfffffefbdf7f77689fffffffbdeefeeffffeffbed6bfefffffffffecffbfbfeffafec0eeeeffffffbffbc3ffffbfdfefbbbbbf0fffffffbdeefeeefffeff9ed23fefffffffffe2feeefffffbfeaafeeefffffffff7abffffddffefbfbbaa2fffff7feffffffeadc57555710d8ffffdfeddff7dfffdfdffdfff9fdffffdfffffffeffffdffdffe7f7fefff7f7f7dfff5ffad4d63d9607c36ffffffdffffbff7ff6ffeffff6fffffffffffdffdff7f9fffffdbffff7ffffffff7f7fffb5e2b80e88fd33fffefef6f7fcfdff7fefffffdf37ffdffffffffffbf7fffff7ffcdfdfffffffffffff5ffa567e919887d36fffffffffffcff5f7ffffffffeafffdffffffffffbf7fb7ffeffabfff7ffffffff7f7fff99dab6ce38cd03fffffff7f7fdfdffffbffbf7d7f7ffffffffffffddfddff77ffdfdfd7fffffffeff7ff7766f83eecb332f0ffffffff7f7ffffffff6ff7dfb7b7fffffffffffeefeeffff7dededebffffffff7fdffddeab4dd75561298fffffffffff7dfffdfff7fdb7fdddfffffffdffbffffffefbdf7f777effffffffbfeffeeae6ceb99e52268ffffffffffffeeefffffbfefafeeefffffffff7fbffffddffefbfbbbfb
  | 11 => 0xffc9ffbfffffdfff37fff7fffffffde5bfffbffff3fbea7bffff7fff4ff2bbefefbfff5fbfa0bff7ffd3fdfff8ffffffff7fdf1afeeeffffc7ffe2bfffbffffff7f9a3fbf7fff73df57bffffffffbf7ef07ffffdcdffffff77dffffbffffff37fffffefffffdddbfdffbfffffefccdfdfaff7fbffc69f5fdef7fbfffc3d2bfdfffffff66ddffffffffdf76ff7ffdffffffd95dfffffff7fdddc0fef1ffbffdfd5f7fffdfffdefbcb2c7fef7fffff73fefffffffbdf567f77dddfffffcdefdff7fffefdfd49fff5fffffdfd5f7fffdfff76ffcd257fffdfff7f377ffff7ffffff63ddfffffffffdddbfdffbfffbf6fd8dffbeffeffffd6bf5fffffff9fdced3bffbf7ffffffeff7ff77f7ff382fbbfffbfffefe3efffdfffdffecf27dff7b7f7ffcb7fffff7fbffffe0dfdedeffffefcebffffffbfff7d93fdfffbfffff7a7feffefffd7b7d56bbff9ffffeffa7bffffbffffbfb0e7e7ffffffffc3f7fdffddfff7d937dfffbdff7fce7fffff7fffbf7f74df7f9ddffeffa7bffffbffffbfd077e777efffff3cfbfeffeeffefe93befff7efffff27fefffbfdfffffa6efbfeeefffffb3fefffff7ff7ff0abfbbbfbffff98fbffffffffffe6bfffefefffffe3ffffffeffeffbe1afefff6bfff7e53fb7efdadffffde2bfdaffeffff99ef7ffffffffbb6fefffff7ffffe6b77ffffffeffb61bf7fff3ffff7e5ffbfffdfdfff7570ffcfdffffffffffed3efbfffffffffcbfbffffffffff3cbfdffffffff991ebfdfefbfeeede97bdffbfefff7aff565ffffffffcecffeffffffffffcbeffffffffffcefbfffffffff46adefbeffffff7ad6bfaff6ff7faf7bed5afffeffffc74ff7fffbfefeffcff7fffbfffef47fffffffaffb44dd77feffffff7fd6ffeff6f77fff5dfc5effffffff773ffffffbfefef8cdf7fffffff7f37dfdffffbffb34d7f7ffffffffffe65dfddff77ffdfdfc54
  | 12 => 0xd5ffffff7ffcff99fffffffffdf75bfffff7ffffff665fbffbfff7f7fccf7fdefbffddf453ffff3dfdfd7fc7ffffefffffff66fffffffffefb7affffff7fffcf2cdff6fffffbf8f33ff6ffdf7feef8afcffffefe3ebfd2fffbf7ffffffdaffffff7fdfdf2b3fefffffffdf668fbf7bfffdf5fcff7fdffbfffdfc57ffdf3f7d7fdf17bfbffbfffdffaefffffdff7ffe7affffff7fffcf4adff7bffffff8fffff7ffdf7ffef4e9cffffffe3ffb4bffffffffff3f57ffffefffffffbdbfffffbffff3b1effbfffdffff412ffbffe7bdff7a2bfcefdfffd3ff69fdffbfbfffbf5bfffffeffffcf9cf7fffbffffffb069ffdffef7ffb4ffffffffffffbd07f3ffedffef7f7affffffffffdf5afffff67fdfcfad3ffffffffff7b28ffffffffdff94ffffffffffffbd17f3df7f7fe7df3bffffffffffef0f7ffffbffffffbdbfffffbffff303eefbefffbeff45affbffefbfff773bfcfffbbfd3f7ff76ff7efffbffffd9f7ff7ffdffffd9ffeffffffffff48fdff7f5fffef94f7d7ff7dfeff4335ffd7fffdeff65ffddffffffffd9f7ff7ffdffffd57fddfffffff7f01ddffef1ffbffd5f7f7fffdfffdcf31fec7fef7fff377f7ffff7ffff4dffddffffffffddbdffdffbfffbf4dbedffbeffeffd9bfff5fffffff85ceffbbffbf7ff377f7ffff7ffef4cffddf77efeffddfffdfff7ffeff4d7effffafefffdd7ffffffeffffc4dbffebfbffbffc6ffffeffffdffa7fdffdfffbff7da7ffeffff3fdfb36ff7dfff0ffff2afbfbefff3fbfe2e3dffc3ffffffcdefbffffffbffa7fdffdfffbffff67f7feffefffd794ff6bbff9ffff2afbfbffffbffff2ab9ffe7ffffff8fdff7fffeffffb4ffffffbffdfbffffff7fffcfefdb177ffbfff8fff217fedf7bfefefd8ebffffe3fefff9affef7fffffffdafefefffff7ffeabff77ffffffefda2fbf7fff3fffd77dffbfffdfdfec37f3ffcfdff
  | 13 => 0xfffeffeff7fb77f7ffbfefbbfffbf7fafefefffd3fddbfeeff75ff4b7b7feffdbedff7fbff3f73dfd2defffdefefbdffbefbfdf7fdffdaff3fdfff7f5febfcfffd7b7ff6bbf79fffdeffbebfeffbd7dfbfb9fde7ff7dfefffff6eddfddfff7dd77dfffbde77fffeefdff3fdfbf6f77df7d0ddffaefbfbefff3fbf73ffdf74377cfbfffff7bdeefeeffefebbbefff7ef7fffffeeeff3fdfb7efbeefbf4eefffeff7befff7e3ff3ffefbd3bbfaf7ffffef7f7cfffffbfefefbfdf77ffffff777fdfd7effb6fbf7d7f3ffff7fdefbffddfddff77f3dfcfd7fdfffffef77ff77fffebfefbffefbfbfffff77f7fcfefdfb6fb7dfb707ffff6ffdf7feefeefcff7dedc1ebfffdfdbf7fdfeddfeffdff7d7b7fdfbffefff7ff7cfeedff77fdb7fd8dffff7fedf7bfefeffcfbd77f637efffbfbdfbfefdeeefffeff9ef7bfefbfff7ff7fffce6fdff7bfefafe8effff7ffdb7fbefefdcffebbfa3bfbfffbffeff7ff377fffbfeebffffbfdefbfbfbffff1bbeffaff7ddf7b47bffbffe7bdff7fbff4e7dfded2fffffdfebfbfffafdffffffaffefcffff7fbfbeffffab7f9ffdefee7ffadfffffffbbeffaf5ff3ffadffeb7efbffffb7fdffddffbfdff7dfffddbdbfffff9fdff3fbebfb7ddf7fdd4ff7bbefefbfff5f3ffcfdf7f753ed7ffffffbbeffeeff7feffbefffeefdfffffbbfeff3fbeefbafefbeee0ffffbfbefbfff3fbbfcfefbbb83f38efffffffffbf775ffffffbfffffe77ffffeffff3f9d3fefff7fff4ff21feffdbedff7f2a73ff3ffd3ffffcdffffdffbffbf75ffffffbfffffd67f7f7feffeff953f7df6fffb3ff31ffffffffff7f28ffff3fecfffbf3effff7fdffffea5effbffefff7fe77ffffeffff3f4937efffefff4ffa5fefffbefff7f3f33ffeffd3ffff35fffffffff5ffa5effbdfe9ff3f577ffffffffcff493ffffffffeafff4ffffffffffbf1db7ffeffabfff7
  | 14 => 0xd79f00e33eeceeffffefbfffffffffffe3ffffffeffffffe3afffffefffffed3fb7ffffffffffe2bffbfffc79f00c373f837ffff3fffffffffffffe7fffffffffffffc3bfffffbfffffcdffffffefeffffe31ffeffffd79a00e3777c77ffffbeffffffffffffe6b77fffffffffb63bfffff3fffffedffffffffffffff71ffcffff171f00635ef4eeffffebffffffffffffe7ffffffff6ffffe2bfffffefffffedfffffffffffdffe3bffbfffbef6fc7a800be4ffffffffffebfffffffffffcefbfffffffff46afeffffffffffed6bfeffffffffffbffda8ef6ff4ec00b34fffffffffffffffffffffffcffffffffffff45ff7ffbfffffdffd5f7fbffffffffdffe9ebef2ff6e400b74fffffffffffffffffbfffef47fffffffefff45df7fffffffffffd7ffffffff7fffdffcdef5faffed400473fffffffff8fff7fffffff7f37dfdffffffff35dff7ffffffffffef7ffffffffffffdfc75ededec99800faaffffffffffebfffffffbfbeaaffefffffffeaaafffbffffffffffebfffffffffefffef3acdedee8d800b33fffffffffffffffffffffffbbfffbdfffdff38ebffffffffffffddffffeffffbfefffe3f3e363f7ac001e4fffffffffd7ffffffffffffcffffdff7ffff47bfefffffffffffd7ffffff7ffffffbffd2353f3f794004eabfffffdffc7f7ffffffffff3ffff7fffffffaf9effffffffffffef7ff7fbffffffbffd71fdffffddffb7fbffdff7df7ffdf7dfffffddfbfafff77ddddfbef0b7bffdff7f7dffddfddefbdfec2ded7fefffffddfbfbbffffd7ffdf7fefbfeffffddffb7febdfddddffbe3fbffffddfdf7ffeefeedffabfcfefebffef7f77effdbfdfbdff7ff77dddfefdfdfefddf77ffeb5ffddd7f5dffefdff7d7ff7dfef76ff5f7d77ffdeff7f7f7dfff5ffbfffffddfdfd7ffffdfddfdffbfd7bf6ffedff96ffefeffffff5ff5fd7f9fdeff9bffbf5
  | 15 => 0x7ac9c3b6adde09ffbfdff7dfffddbffffffffffff7ffebff7fdf7fdddff7ffffefffffff7ffefdf7f777ef3b393c3b9ee50eff7feffbefffeefffffffbfffffbfbffffbfefbfeeafffffffffbfffbffffdfefbfbabfbbe00775ccfc3f4ffddffffffffffffd9ffeffffffffff4cffffffdfffff9cffd7ffffffffc3f7fff7fffffed00661cbbb3bbffddffffffffffffd57fddfffffffff05ddffff3fffffddffffffffffffcfbbffcffffffbe00cf36cdcad0ffb7ffffffffffffdbfffffffffffff36fffdfffdffff2afffbffffffffe2e3ffff7ffffed00ce95a9be99ffb7fffffffffffff77ffffffffffff95ff7bbffbffff2bfffffffffffffaabfffefffffd70099e3777c77fffaffffffffffffeabff77fffffffffa2fbfffff3ffff77ffffffffffffc77ffffcffff170019635ef4eeff6fffffffffffffffffffffffff6ff6b7bffffffeffff77fffffffffffd4dffffffbfff7b00ffaf377f07ff3affeeffffffffe2bfffbffffffffba3ffffffff7ff7fbfffffffffffff07fffffdfff3b003f3b9ef50eff2ffffbffffffffe7fffffffffffbf2fbffffffffeff7fbfffffffffffd50fffffffbffed65001cbbb3bbffff77ffffffffffffd95dfffffffffdddc4fff3fffffffd7fffffffffffffcbecfffffffa770054fdd3ddffff577f77ffffffffcdefdff7fffffffd4dfffdfffffffd7fffffffffffffcd777fffffcffa00cf737b37ffff3eefbffffbfffffebffffffffffffcfb7dff7b7ffffcffffffffffffffe3dfdedeffedcd0095a9be99ffffddfffffffffffffb7ffffffffffb7d56bbffbfffffffafffffffffffffb9e7effffffacf00b6edded9ffffdd77dffffdffffcfffffffffffffff75df7fdddfffffafffffffffffffdd77f777ef3f3f007b9ee5eeffffebbbeffffefffff3ffffffffffffffaeefbfeeeffffff3fffffffffffffeabfbbbfb
  | 16 => 0x363f7acec1e4afffffffffffffe7ffffffffffff4bb7ffffefffeffafffffffffffff3f37ffffffbffff003f3f795e34eaadffffdffdff7f5fffffffffffff4b7ffffffffeffffcffffffffffff5dbffffffbffff7009f99e17f34fbbdffffffffffff5bfffff7ffffff6e5ffffffffff7ffcffffefffffdf4dbfffffffdffff009f91e27ddcddfaffffffffffff2b3fefffffffdf6e8fff7ffffffdfffffffffffffffc77ffff7fff7fff00e9ee9dbbbf0b5fffffffffffff9cf7fffbffffffb16bffffffffffb5ffffffffffffff0ffbffffffefff00f9f3b6bddf0d5afffff7ffffdfad3ffffffffff7b28fffffffffffd5ffffffffffffff37fffffffff7ff8e76774cc3c334ffff7ffffffeffffdfffeffffffffff7fdff7ff97ffbfffdfd77dfe7fbfeffeffe5fffffcd65660cb3b333ffff7ffffffeffffffffddffffffbdfddddffff3fffffffdfdf7ffefffefffebfcffffbf3e363758cec1e4ffffffddffffffffdfffefffffffdff6ffefeffceffffffffd7ffffffffc7fffff3bffff353737585e30eabfffffddfdfd7fffffffdffffbff7ff6ffeffff6fffffffffffdffdff7f9fffffdbffff7d58f89a16d34d9fffffffffeffbf7ffffff7ffffff7fffff7fbfffb5fffffffedfeff9ddffefffffed7ffdc79a99c3737837ffffbfefbffffbfffffff77fffffffffb6fb7dff737ffffefffffffefefffff7dfdcdeffd28f81a26ddcd9ffffdff7dffffdffffefffffffdffedfff7fdf7fdddffffffedfffffffffeffd77f777ef171f18631ee4eeffffeffbeffffefffff7ffffffef6fffffbfefbfeeeffffffffb7fffffffdffebbfbbbfb4bf8ff8f337b077fffbfeebffffbffefffffbfffffbffffaff7dff7b77ffffffffffff7fbff7f7dfdedeff69c9ce95a9be09ffbffff7fffffffff7fffbffffffb7fb7ff7bbffbf9ff7ffffeffffffffffabfffefe7ff
  | 17 => 0xfefffff6cdcfddffffdff7de97fdefffffeffcdf7fffbfff7f037ddddffbffffbfc3fffff7bffdf77777ccfefffffecdcffdfbffffff7fc7dfefffffeffcdf7ffebfffff467ddffeffffff7fd6ffef76ff5f7f77fd4ebfffff7bcecfeeffffeffbed6bfefffffffffcefbfdff7ffbf46afeeeffffffffed6bfefff7ffefbfbbbd2ffffffffde35ffbfffffdffc7f7ffffffffff3cbfd7bfeffefad1effefeffffffded7fd7fbfdfffbbff971e565661c3b30bbffffffdffffdffdfffffddfbfaffff7ddddfbff2bffffffffffdffdfffdffffffcafff7fba767354cdc3d4ffffffff77ffffefdfdfefddf77fffb7fffddffddffffffffd7ffffffff6ffdfff77ffdf8ef2ff4e434b34ffffbfefbffffbfffbfffeffffffffffeeff75ff7b7bfffffdffdff7fbffff77dfdedeffe5cdce95293499fffffffffeffbfdfffffdffbfeffff7b7ff7bbf7bffffffffeffeffbdfdfffbffdefff7dbac6c336cdcad0ffffdff7dffffdefffffeffdff7fffbfff7fdf7ddddffbffffbffffffff7bffdf77777cf3e363c7a8ec1e4ffffeffbeffffefffffffffeffbfdff7ffbfefbfeeeffffffffeffffefff7ffefbfbbbfad59a99e1773473fffffffffbfff77ffffff777fdfd7fffb6fbffdff3fffffffefffffdfdfffffffffcfdff151f19615e34eabfffffdffdff7f7ffffff7ffffff6fffffbffffef6fffffffefffffdf5fbdfffffbdbff769e9ec99baaf0afffffffbffffeffff7fbfbeffffab7fbfffefeefffafffffffffbfffbffffbffefffebff49e9ee8db3bb037fffffeffffffffff7fffbffffffb5fbfdfffffbff37ffffffffffff7faffbfbfeffcfbf00f6ff4ec3cb3477ffffffffffffe7ffffffffffff9dbfffff7fff7ff23ffffdffdff7faa7ffffffdfffff00edee8db3bb3377ffffffffffffdeffffffffffffb57ffdfffffbfff33ffffffffffffa8ffffbfeffffbf
  | 18 => 0xffffecffbfffffffffe93fefffffffff727beffebefd7f7d96feefafbfffffb3fefffffffffff0abebefffefffeedffbffbff7ff393fbfffffffff7a7feffeffbd7f7cd6fffb3fff7ffcb7fffff7fbefffe0cecfffbfffffffeff7ff77ffff3eefbffffbffffbcbfbffffdfffff8e97ddf7b7fbffcebf7fdff7fbfffe3d3dedeffffffecffbfffffffffe6bfffefeffffff37beffffef7fdfd92fee7ffbfffff53fbfeffafdffbda29ffef7effffc3f7fdffddffffdd77dffffdffbfcdbfdfdff7ffefff65df7fdddfffbfabefffffdffffecd53f777edffff3cfbfeffeeffffebbbeffffefffff1bfffeffbfbfeffacefbeeeefffffe3ffbffffffbfdee83bbbbf3dfff99ef77ff77ffff3eefbffffbffffe6b77fffffffffb43b7dff737ffffcdffffffefeffffe31fdcdeffffdf81f7fdfeddffffdd77dffffdffffc7ffffffdffedffe31df7fdddffffe8edfffffffffefdd37f777efffff91f7fffffffbffd67f7fdfdfffffc7ffffffdffedfbe19fffdf5ffff7e5ffbfffdfd77ffdd277d7fdfffbf18fbfefdeeffffebbbeffffeffffe3ffffffef6ffffe2aefbfeeeffffed3fb7fffffffdffe2bfbbbfbffffffff773ffffffffffff8fff7ffffbfb7b349fdfffffbff351ef77feffffffded7fdffbffffdfbddc75fffeffefc34b77ffffbfefbffffbfffbfffef47fffffffeeff45df7b7bfffffdffd5f7fbffff77dfdedc9efdefefbde93efbfffffffffcbfbfdfffffdff3beffff7b7ff79a47bffffffffeffeb7bdfdfffbffdeffd25fdfffffdfb3ffbfffffffffccdf7dfffffdff3befff77dffdfb2c7b7bfffffffffe65dfddffbffededed14fffffeffbaafffffffffffff23fefefffbf9ea2feeffffdffeaaabfebfffffffff7abfffefffbfeeffae2aefffffdff3bfbfffffffffff32fbfefffffdfb3ffebdffddff38ebfbffffffffffd9aefeefffbbfefefe2b
  | 19 => 0xfbffffb7fdffddffbfdff7dfffddbdbfffff9fdff3fbebfb7ddf7fdd4ff7bbefefbfff5f3ffcfdf7f753ed7ffffffbbeffeeff7feffbefffeefdfffffbbfeff3fbeefbafefbeee0ffffbfbefbfff3fbbfcfefbbb83f3ff65ffddffffffffdcfffdf7fefffed57fddffb7fefff055dffbe3fffffdd7ffffffefffeccbbffcffffbfbf367f7edff3feff4dffddffffffffd9ffefffffffdff4cfefeffceffff9cffd7ffffffffc1d7fff3bfffffff2fffffffff7ffe2ffffbbfffff7ca3efefffd3fdfb723ff77ff4ffffaefffbefff7fbfe3777ffd3ffffbf36ff7fdffffeff67fbffefff7ff7da7ffeffff3fdfb66fffefff4ffffaefffbefff7f3fc1d7effd3fffffff2fffffffff7ffdafefefffff7ffcabffefffffffff5a3fb77fd77fef96fff7ff7ffeff6337fff5dfddeffcdefbffffffbffb4ffffffbffdfef77ffdffbffefff957f7bbebbdfff297ffdffbffffed8abffeef7fafff9affef7ffffffff8fffffffffbfbeabff77f7fcfefdf82fbfffff0ffff57ffdf7ffefefdc73ffffc3effff1fbffbfffdffef6cfffdff7ffefbffffff7fffcf6fd697bffffff8ffff57ffdf7ffefefd4dbffffe3ffbfff8ffffffff7fff3affeefffffffde0bfbfbffff1fbeaa3fffddfff4ff7bbffefbfff7fbff07fdfffd3ffffc9efbfbfff9bff37fff7ffffffffe77ffbffffffb7f95bf7bbffbf9ff2bbffefffffffffa0bfffefe7ffffe9ffbfbfffbfdf1bfffeffffcfffe77ffbffffffb7f91bdffef7ffbdf57bffffffffbf5ef03fedffef7f7f39ffffffffefff2ffffbfffffffde5bfffbffff3fbe2fbefffbeff4ff7bbffefbfff7fb950fffbbfd3f7efff66ddfbfbbfffff37fffffeffffffd95dffffffbdfddcc4fff3fffffffc7df7ffefffefffc3ccffffbfffff73feffffffffff577f77ffffffbdcdafdfd3f7ffeefd4dff7cffdffffd6bf5ffffffffffcd533ff7ff
  | 20 => 0x49fdff9fbbff3f57ffffefffffff9cf7fffbffffffb16bfdfffffbff313fffffffffff7a0ffbfbfeffcfbf7affffffffffdf5afffff7ffffdfad3fffff9fdff3b28ffbfdff7fff45affbffefbfff7f33fcfff7ffd3fffdffffddffb7fbffdff7df7ffdf7dfffffddfbfafff77ddddfbef0b7bffdff7f7dffddfddefbdfec2ded7fefffffddfbfbbffffd7ffdf7fefbfeffffddffb7febdfddddffbe3fbffffddfdf7ffeefeedffabfcfefebffef7f77effdbfdfbdff7ff77dddfefdfdfefddf77ffeb5ffddd7f5dffefdff7d7ff7dfef76ff5f7d77ffdeff7f7f7dfff5ffbfffffddfdfd7ffffdfddfdffbfd7bf6ffedff96ffefeffffff5ff5fd7f9fdeff9bffbf5fffeffeff7fb77f7ffbfefbbfffbf7fafefefffd3fddbfeeff75ff4b7b7feffdbedff7fbff3f73dfd2defffdefefbdffbefbfdf7fdffdaff3fdfff7f5febfcfffd7b7ff6bbf79fffdeffbebfeffbd7dfbfb9fde7ff7dfefffff6eddfddfff7dd77dfffbde77fffeefdff3fdfbf6f77df7d0ddffaefbfbefff3fbf73ffdf74377cfbfffff7bdeefeeffefebbbefff7ef7fffffeeeff3fdfb7efbeefbf4eefffeff7befff7e3ff3ffefbd3bbfaf7ffffef7f7cfffffbfefefbfdf77ffffff777fdfd7effb6fbf7d7f3ffff7fdefbffddfddff77f3dfcfd7fdfffffef77ff77fffebfefbffefbfbfffff77f7fcfefdfb6fb7dfb707ffff6ffdf7feefeefcff7dedc1ebfffdfdbf7fdfeddfeffdff7d7b7fdfbffefff7ff7cfeedff77fdb7fd8dffff7fedf7bfefeffcfbd77f637efffbfbdfbfefdeeefffeff9ef7bfefbfff7ff7fffce6fdff7bfefafe8effff7ffdb7fbefefdcffebbfa3bfbfffbffeff7ff377fffbfeebffffbfdefbfbfbffff1bbeffaff7ddf7b47bffbffe7bdff7fbff4e7dfded2fffffdfebfbfffafdffffffaffefcffff7fbfbeffffab7f9ffdefee7ffadfffffffbbeffaf5ff3ffadffeb7e
  | 21 => 0xe5fffffdffbffbb5fffffffbff3f567f7f5febfcff153f7ff6bff7bfff4ffffffffffbf1cbfffbfdefff7fbafffffeffdffdf0ffff7fdfffffa73fffeefdff3fdc0fefffdffd4ffa5fefffbefff7f3773ffdff53ffdfe5fffffdffbffb99fffffffffdf75effffdffbfeff347dffdfbef7b7bccfffffffffddf543fbffededed7fcdffffdffbffbf66fffffffffefbdafffffdffbffea55fddfffbebfbf33fffffffffeefa8fffbbfefefebfbafffffeffdffddaffffff7fdfdfa73fffeffdff7fd68fffffd7fddff8ffffff7ff7ffe956ff5f7f77ffde35fffffffff5ffadffffdffdff7f5dbffffffffbfd4b6effefff9effef8ffffffdff7fd59bfdfffbbffbf5d2fffbf7ffffffeafffffff7f7fd2a3fefff7ff7cf6e8ff77ffffff8fffff7ffdf7ffefc67cfff7ffe3fef15bfbffb7ff4ffadffffdffdff7f5bfffff7ffffff4a5fffbffffef6ffcffffefffffdf4dbdfffffbdbff7
  | _ => 0

def cross14 (i : Nat) : Nat := (cross14Part (i / 16) >>> (344 * (i % 16))) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
def disj (s : Bool) (i : Nat) : Nat := if s then disj14 i else disj9 i
def cross (s : Bool) (i : Nat) : Nat := if s then cross14 i else cross9 i
def rootOpts (s : Bool) (i : Nat) : Nat := (2^344-1) ^^^ twoHits s (pos0 i)

def tables : EC.Tables := ⟨row, point, disj, cross⟩
def init (xs : List Nat) : EC.State :=
  { rem := fun s => if s then 0xfffc3ef80fafa00 else 0x15f55fdd75f5f00
    opts := fun s => xs.foldl (fun m i => m &&& rootOpts s i) (2^344-1) }
def search : Nat → Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel+1, ra, rb, oa, ob, c =>
    let tag := c % 128
    if tag = 0 then none
    else if tag ≤ 60 then
      let p := tag - 1
      if ra.testBit p then
        EC.branches (fun i k => search fuel (ra ^^^ (ra &&& row false i)) rb
          (oa &&& disj false i) (ob &&& cross false i) k) 344 (oa &&& point false p) (c / 128)
      else none
    else if tag ≤ 120 then
      let p := tag - 61
      if rb.testBit p then
        EC.branches (fun i k => search fuel ra (rb ^^^ (rb &&& row true i))
          (oa &&& cross true i) (ob &&& disj true i) k) 344 (ob &&& point true p) (c / 128)
      else none
    else none

def check (xs : List Nat) (c : Nat) : Bool :=
  let s := init xs
  search 13 (s.rem false) (s.rem true) (s.opts false) (s.opts true) c == some 0

end PlaneData

namespace PlaneCases

def factorCode (k : Nat) : Nat :=
  (0x8ca07b88d5b47775415421252663c1366955e4a67ecc15467142548017783727899149e9b2e925500252f2dacd2517a404d545579a9de886262cc57547c28c34ab245342a6641339cf4543815952d2b462543e4fb383f02031a171334c43d2e1426495e4e243c90983279b592e146c495e4567a0ec46dca3a2052687ba35653921475e0236a294532b6c0fdf8951d0327afc7126cc8055c4f5f8a52c28c1f218532475304fb383f02004dd04db30c3800454136e1d4d43d41703f144410f245c19c5110094ae0eaf30a9c4b37551fcad18321f5601b8ace42a7920c55a545a3114fc2356c582b50839057898129e8ab216f40a8c7a1f861bd0d129b5612d7e2524c042f425bc8b058f5433c6a40c532450ad4acff3c1b5562b9f40d006d83aac5733129b4fcab9f40c2a3e5ac194f4d04cdcd4eb6a2442b2f2da7d6310124bca2b17e2982a384136e1d4d1d4d506dc1443dfb2f460c962650491d42b286538491d5f9222c91729b4388260538132447185bd0201215706f84d38c00a92b6e0c8a7a0ec36c253d38b11d07b7923031499906b17e5028c3807b792303001156b0c53d38c00496b6e0c8a048edf8e249d35c81437af28e91048edf8a56bd14c07a0dac6a902724c0ce2d622442b2331a0db706301ea7ab10c458123862246374e38842245263529d87310b70954b42038b8dd90c444c433f37643117d1dc38dd314b800856e98a5d11090edbb2e4d44400436ecb93511139e9b25490c09d8a320879a13b7701d186b694ece01035c15a53b38840bb05704ec4c7a20c15c13b00a04b308704ece26e76879a33b38041b25f85ceddc3b0db813b3b3d8c0b2ad88cec4c4b3a2de0b577d014bab74a55cb0145bba52957090eea6bb87275f4770e2dcc557128f96f0a45d5cb0055bc2917577712ce81b68d5ce24b76881a3577d1e8822068d5dd8443a889a357770f8368b68d5cb00e54a2e175738838b2c885d5ddc3b0db193b571310ce8b788d5c00855b98a2357090ed6e9a88d5dd4850e54cc4bb4b540a01156c04ed282e3643d013b4bcb81b6e404e46e0e4a597017d040e8516755e54776c13851018f1b918b614404f11f2bb70510139540b8b611404e3502e2e8450138cadb05216c04e12b6c9485b01131ddb04e97404e26e0e32e5d01380c0aecb97404026e4633a5d01385402252684044c77262daad0112a04a0a9ab404e2102832ead01129e95656ab404027a6595aad01129cca12971404027a2f4f1c501900c098b64e404032f26371390100ca1b0524e40401286c949390139041b04ea5404f06e5487a95013c00caedca5404e2106c14a950138041b252a5404e06e0daea950143cae24af290b4e00c6c95a95013c00c9ce2a5405003b0db3aad012c1cc22dca0c050e0c892bcad4a38041b25ea0c04c87a0dab6ab012c205521eaac04b0735b08aab01380409ad2aac04b0035b252ab012c0315294aac052d1f5a15c2d19950f93e1e67c09092b571385b19991e9565416c64f04b55882931900205b252a4c0403304633895193805262cb2b464008598b38ad194b014992c64464e20e2e4f1911999038a0a94e4642530282a53919951115c1b4e4642528282bd391900cc098c24e464012f4f9519f02421b9d0b90f52508105713a9519401115c1ba5465003e0db0a95193892d6820a5465f4363a4b19c53420f96c22a5464f0445788a9519091e95e56a5464e20e2632295194b10d5c11a0c64b0815485a831913540fc4f56c0c4f30262895b034b8c0993156c0c4ea0264c55b034b0cc993156c0c4ca3264c55b033e540b8a91040ce5502e2dc41033e490b81b6e40c4e73264c5b903900c0fc4f65c0e40a0262e457039528d5c1b2f40e8c3b512e845013c01cd2d2a0404f00334d01af0138034cf0a6bced2d1f0d2f4d903139cdb1292a40d2e036c4b0a9034b0f822c1a0c644e68464c559033dd40b8205640cb0a39608159039528d5c4d1440e3c68462f45103421a1e02190b5cf71f6c15051033854172541440cf63031ab679033d8c15c5e9e40ce0305e97a7903002817a5e9e40e3830263c912d700cc1186c67c0cf83057136930339039b051a4c0cf0302aab693033e1995620a4c0cf83b6c8829303391997220a4c0c012826a21af1912a815d2c29c0d2c056c4b0a70300ca118486bc64e03098b2ca7030028262cb29c0ce32b6c0aca703384adb22b29c0ce3502e0817703a30ed44205dc0cb11f5108177034b8c15c4d9740c4ea0571365d034b0cd5c4d9740c4ca3571365d03139a118af9740c4aa0571465d0309281d0519735c4aa0551565d034b99956209740cb0a3558825d034b8edb2209740ce0302ab2e5d0300280aacb9740cc8a30d2ade73b8f039b04f4c40e3c680d2f531038f1996e204c40e8c680e1d57702001a17b3c4c40c2b523f135ced70128c99316840ce02f9894da103380bcab2e6840c4f285713549032c01d44baa04052c0d5519e233b2d035549f88cecb51f0d2f54903a30ed6e205240cb11f5b8814903a32043869564040268463d5af3b004c09acf5240cb5240d2e54903005416e5e4940c80865a0ae81198f03518696a40e3c0d31a35b903438c2083f9735c00a326cb9a903380bca32e6a40cf62f31ab281033d99856aca040ce22f31aee81033899856bba040c4a3e5ba928103128f944bba040cb51f3f06dc1034b014992c7040ce32b260adc10338838b93c7040d2e0e262aead034b0156851ab40d2c05262e6ad03139e55254ab40cf60526342ad033c0149ed0ab40c4a3b5ba4aad03139cd6869a240c2a7377d44a8d7390bcb8b7a240c02792a4d9af19388cd685ea240c02a35a17a89034380de1512a35e380e4f14dfcd73d8bcb8aca240d09285515c5719009e4d8cfa240ce22f2e2ee8903128ed44bba240c742f5ba628903128ed6ea4a240e40683f06da30338cac98166bc64e4680d4c5a3033919a522068c0ce1300d9b1a30338998412e68c0ce20e26559a3033c00cd34468c0cf8685706e950339039b04fa540c04a05a1569503391a034bda540c04a0262f69503391996e20a540cf83e0db7295033c00caadca540cf6036c15295033903a24519b35ce00d6c95295033d99840aca540ce20e6c14e950338039b253a540ce266102ee95033911c35537b35ce20e263829503130f5b12949c0ddc730d1adaf3b2d00db12c49c0c4c6694ab527032c0c252ad49c0cc80a512b6790100ca1b05e49c0ddc03461adaf3b0119a52d049c0d2c3d0d4c5bf032d1cc35316fc0cb403464c5bf032c1ce52206fc0ce3300d179bf03384c0365e6fc0ce130268a1bf034b0355c4daac0cb40d57236ab0312a81553129c0d2c3d0d2f6ab032d1cc34bdaac0cb403462f6ab032c1cd6e20aac0cf63d0d352ab03380349ad4aac0c047927b52ab03750c0fc4f60d34ec307b93d834d3b0c1de5560d350e3026495e4d72c282581e59405d4a0262e42d4d75214d4b710535f4775c54c4061231ddded910534ec4777b64414d7511d68a210534ec497806db94d231ddee1b6e534ec477b86db94d2301dee8d6e535f4073f145b94d3b04dee516e53508077b945b94d9500d424d6bc05080778155b94d0a9b8fca982d348ca0570460b4d43840d4af82d34e04b0daf29519232055c1b8ad348c810d2be2b4d0aa0498af8ad34f00528b32ad03750c118b724535d4a00d2e4914d761dc3adc30cedca812eb643f3b4381de0d92a535f40750945794d750c0fc4d61d352d1f5a1bc3d01200c0fd0561d35fa735a1bc414b1d2817b050c535d8a355950314d2128deeab1153484a3782bc454d7291cfcd911535ca85352f4454d3c1255715115348c7957c54454d3c11d5f1511535d8a355920454d438c1ee4d595342aa07b935654d7d039425159535d8a028859654d7611d44205953474816c85a134d00a05b04884d3400816c922134d770cd5c8d25535ca30462f4954d7628d562025534f63057414954d05a815d0525534e0305ec14954d002817b0525535f4a35503cad4d388cdeec12b53402a37bb04ad4d7628d56162b535f405509457d4d0092543055f5350e3e194157d4d3812465055f5342a3e514157d4d0012545055f5340249464557d4d1d2157b151153400855ec54ad4da303942515640d00056c13dfd4d3b039b04f7f534ec680d2f5fd4d2028d68207f534ec665b881fd4d3c01caadc7f534e0102ab6dfd4d3d81db0547f5368c0e50aaca7032d00d18bfaac04e02f5e959fd4d380bcaabe7f534ec456c03e154d009e5b86188cec007d6c95293033b1996e1685534f6076c122154d001f4d33c6a40cf00537b0e154d00d48fcc130c45d40c461ad993b380bd7a4a8553404792ab32ab037701db05144535ca106c145114d751a034b944535ca6e0d2e5114d3c1a1661f8052c006e5bc15114d72999722244534b4795787eab032d1f434afaac0c802f7830d254d72999721849534f11d37879a101a411d3c0f564450e3e08c15bd4d3812423056f534f63e82861bd4d42549e03f0fb5d0868784943ed7a31cd706911404f00728b72014d38040a2db80534f63b6d88a014d424ae283f0fb5ce0335a95a014d380bd725680534e03326afa014d0028c9abe80534e02f28afa014d4381cd4b5875342a775a1a61d4d091dcd4b787535ca7d0e364cb3b7292518325f535d40a46b70c33b7528038b530cece04708b6e1d4d1d0bd04c38753400a05a986233b95014b68d7040ce0335a92a1d4d95215d0690fb5dca305a155154d728c098bd45535d83354951154d1d039b3094553402665e425154d1d0bd6f0e455341668463ada53b210cdeea94a535f405352dd294d770ed3e1f6bcede8680d2ad3b3b770edb21f4ecec840750af6154da30ed44bc0fc0c024977b6d294d00915eedb4a53402495a455294d1d04d7b154a535d83354921294d1d0bd7afc4a534742f5bc01294d3b0c1de4d63534ec687806d8d4d771dcd41b63535dc07352358d4d72840d48d63535dc77260c98d4d3892e24bc0fd2874a008c158d4d1d0414505635340281264558d4d400ec37156353474810dc558d4d1d0411b1563534e22f781598d4d009e62a5663534f00734c298d4d42015e04f715352e3b0daf2ad0342015de517153402453f415c54d0090cfd0971535083b07c25c54d009e4910971534c80c54236ab013200d1cb5aac052d245c1343119420415c6985d34246e3f2a6174d421a15c1185d352c0a26acaad012104142af85d3484105728a174d009f5b054a4c0ce26e5a05a174d009f6285499b5cf06e5485a174d2004cfcdc85d35083e08b72174d38841b04885d34e0106c922174d3804cdebc85d34800e50b02174d381b81ec085d34e00e37b02174d90281704d16c04e2665e062174d38839b04a85d34e00e6c92a174d00214aebca4c64e2660b2fa174d0119a58cc49c0c807a103029519091b9e0a949d35f46855045274d091b9deab49d34803077b05274d009b9dec149d35f43b08b71274d001b96afc49d35d86855861274d0090ddee249d34808577881bf4d2003918fc6fd348079103f1bf4d770f91a186fd34e2437b889bf4d380409b006fd34e04308c39bf4d770f8368a6fd35dc475706d4f4da31a170750fc09d847548814f4d7d0ed6e2053d35d845558814f4d090f96f0a53d34243b5bc394f4d0010d6f0e53d35dc3b0db194f4d058f5b1494940d0810551a61f4d09204d4a987d350868550461f4d2d0291ab2ab404841050aae1f4d2004d1cbca546484305420a1f4d38840d4c187d34b4790eacaad011d04144c187d35083b08b721f4d72829b2614a4ec008134b021f4d380c16a4a87d3402796e12a1f4d0090d42be87d34c8055c2366d193810c64be87d3480850e2f293192005118bca4c64e04308b7a1f4d009a1688a87d366473282dc571a13a155d292946a8c730e2dc911a0128098b9a7c0c74a05a87e9f0342490b8b60fc6800a05a94e9f034247cc6b60fc6816a0262b69f03931cca02b61c68f1240e979871a129cd70559b4684e795794a6d1a0a9ccc6b69e468f00328b729f037e8313cab2b53c048631ae6791a3d850c6ad9e468747d0db729f03059ccc6c29e468027d31b0a791a09281e2b329d3c16865717a791a7e831549f2b53cf0680ec85ab02420fa581e67c6a4c73280599f1a1d4bd1a1667c68032f461219f1a931cc384867c68012f469219f1a901e43a4867c680279364f9ab03091cd7055a4c6804855c156931a1e21438bda4c682473282f6931a01214a0bda4c68f0490eab6931a3c050aaada4c68f0495587a931a231e55e1ea4c68f0475787a931a420f9721ea4c69083b5e87a931a1d2157a1ea4c6816855714a931a0a9e55e52a4c6800855e94a931a200bdde9262d344a86574b0a71a12a19553129c68f630262b69f033805262cb29c68008698b2ca71a0021662ce29c69ca6608a498b4d3c0c09eada7c0ce2490e32e5d1a438f83acb97468e0490eb2e5d1a0092518ce974682a3e46b3a5d1a001251ace9746800852ab3a5d1a0012652cb4846880088aa498b4d72820de9262d36643b5b8ad211a930ec2ccf4846800495ad25211a1c8516894a7c64243b5ed25211a0010d7b4948468163e60d25211a3c00caace9c4688403474c5a31a420fa521e68c690e3076acca54f3804e625268c68e32f0d121a31a9300d1c4868c6a407a0d921a31a384bc364868c6804865a156951a2100d1cbda54687813472f6951a38925681ea5468f0495487a951a420f96e1ea5468f0455787a951a3c00caac2a5468f6135714a951a3804d7a52a5468e2490d2ea951a438f836baa5468e0490daea951a3804caabaa5469083e5b07e951a211e95e1fa5468f0445787e951a091e95e53a5468243e5ba42951a3c00c9cc6a5468787a0db1a951a38820a4c6a5469dc194f2aca74f770f836c553d34b01494ab5271a3b1a1ee1b62d35003e0dc558b4d77065549f29d3e4c44550a1271a770513cb329d3c73505c0a129012c031573649c68243b94b49271a0010e52d249c68b00c54ce1271a3c1a1561fa7c0c1668462b29f03091ccc6b7a0c68048531ade831a75280980f62d3424732daf6831a01214b6bda0c68f8685506e9f033e1a034aba7c0ce20d31b06831a720c16a5345d3cb0735b85a831a03281e2c129d3d0e085797a831a3804d7a5ea0c680c8578b70a74f72030d6c04a53ce0495a8a2831a3810d7a28a0c69fa0a33ab1294f2c1cc1ec3a0c68243e5ba62831a38820bcc6a0c6872791431a831a420ee521e6ac68748594879ab1a0021652526ac68f03d0ecd9ab1a009e4a5366ac68e01426cb9ab1a002149d2e6ac68e0430ecb9ab1a090ed1f2e6ac68004347cb9ab1a090ee52906ac68004394a41ab1a3c00c9d386ac68e208294e1ab1a231e836ada7c68f00328b0a9f1a3890d701fa7c6874865a87e9f1a211e9561fa7c68f0445587e9f1a1e1e43ac3a7c68f03d0eb0e9f1a009e4a4c3a7c68e0145a94e9f1a002196a53a7c6800855b14e9f1a091e95653a7c68e20a6094e9f1a009e98253a7c6802796114e9f1a380509abba7c680085272ee9f1a3810c3abba7c68243b47aee9f1a0010d1ebba7c6800455aa429f1a090ed6e90a7c6800435ba429f1a3c00c9cc5a7c68787a0db169f1a1e0211ec5a7c68e208293169f1a1c82120c5a7c68007d2bb6df94e7d1dcd4b60fd38e26d5c414314e731e8a2db0c538f06d55c20314e7d1f4624e59538f00537c198b4d3c12c64ad84d38f04b558d2134e420ed7e3484d38243e5cc194f4d7d1dc62b629d39f47718939774e7d1dc62b729538e04b19415774e7d1dc38b736539cc33472d4954e730cd18b62553816736c420954e009f5b10825538007d6cc20954e0592d510552538004b5bc15494e0012d6b095253800435ec194f4d090ed7b0653d35cc335a139154e730cc98b645539cc0a27b6d154e009b5690845538740d6cc21154e0599a10ac45538802f3f4198b4d00999750945539cc2f282dd154e0112d68a285d39d886288d1654e7611d1e3459538e24b5a0d2174e3c12d523485d3908385f8d2174e3804d7e6c85d38e4665b062174e1e1e9b21885d38e2665d062174e38831b04a85d39d8a30eab4954e38031b24a85d38e40834b22174e7601ca2c252539d807479b18b4e7601d445262d39d80734a418b4e0112dde8d6fd39cc440d209bf4e091cdde576fd3804857795dbf4e7d0e1041e6fd38e24b0d3c9bf4e231ddded90f538e0132bbc9bf4e011e4aefc6fd39cc7a26861bf4e731e49c186fd39d87327061bf4e760f51e186fd39cc0827229bf4e7600c9c8a6fd39e84418a35654e1d0bd7b0645535f40d551a52b4e091b5e0a94ad3812473a419af572003118fc6fd382a3d77b652b4e2004d1cf26fd39d845192b52b4e009b5dec14ad39d847548d12b4e7d0ed6e344ad39d845558d12b4e7d0e172344ad3802456c3c92b4e950e11a2b7040c04665cbf12b4e760f464c34ad3802667930d2b4e7299972184853804665bbf92b4e73020d2c54ad39d80334b152b4e0090ddee04ad387213783812b4e1c821fce04ad39e814541354f4e7311438b553d39e813551394f4e7d035544e53d39cc470d2d94f4e090f905066fd35e8445506d4f4e7d031544f53d39f43d0e2dd4f4e7310c38b753d39e8440d2ad4f4e7d031505153d39cc440d2e54f4e7d0289ead53d39d81427ab54f4e761143aad53d39cc0a27b054f4e7611d521e53d39f43b5b8794f4e76115561e53d39f4385c8794f4e73020a2c253d39d80328b094f4e7d0ed6c1f53d39d8445587d4f4e730289ac353d39d83d0eb0d4f4e090ed6f0c53d3800435bc314f4e730209cc553d39d803273154f4e200222a9062d38e44518ad6234e42035546988d39d48518939774e211cc62b788d39d40c35235874e750291a6c61d39d47a0d9b18b4e751e43a6c61d38e2475a0d2234e048ed995649c0c123e9f261bf03420ed6e3488d3874855b8d2234e090e17b0a53d34123b67a4aad03002156e6c88d39d40c262898b4e048ee0ce04ecec243841439bf4d048edf8e04ad384a385ca4aad03048fa0c8a6fd34123e833154f4d048f9870a53d34123e7e251bf4d049ccd4c388d3878791930e234e3c0f464c388d39d4475a2883d4e7521462b729538728518aee234e00214d2bb88d38e043192ee234e090ed44bb88d380043512ee234e090e1730e53d34123b61c314f4e048ed870e53d34243b5ba92234e0010d6ea488d3824385cc314f4e048ed86a488d38e40834b16234e3c00cd2c588d39d408479b18b4e38820d8c588d38720852316234e3890d701f8dd38f0445587e374e1e1e43ac38dd38f03d0eb0e374e009e4a4c38dd39083b5b07e374e1d2156c1f8dd381238853813b3b048e1a494aac04e20a6094e374e009e982538dd3802796114e374e380509abb8dd380085272ee374e3810c3abb8dd387814462de374e0010d1ebb8dd381238873154f4d090ed6e908dd3800435ba42374e0091168918dd38123b61a42374e048e1fce04ad381238863154f4e3c00c9cc58dd38787a0db16374e1e0211ec58dd3812384831a951a048e120c58dd381238483169f1a >>> (54*k)) &&& 0x3fffffffffffff

def indices (w : Nat) : List Nat :=
  [w % 512, (w >>> 9) % 512, (w >>> 18) % 512, (w >>> 27) % 512,
    (w >>> 36) % 512, (w >>> 45) % 512]

def factor (k : Nat) : List Nat := (indices (factorCode k)).map PlaneData.rootRow

end PlaneCases

namespace PlaneCases

private def payload : Nat → Nat
  | 0 => 0x49c78f4c9d13b9dd323778dbb72042bfb53df7f76e414fbee9922348dd75b8a5284cb936def5d41d1bd397305176886f0cef4e65d1a8495ddcd32f06f20511431aeeee7be56f4123972d877bcce2298f1bb1a74ca5512f43a29053ee50934e9dfc6c924f67713c69f4f1cd2f1e14efec908132163dd98965db871cb1a36243c7c26174fc7295e37664a9939d15e2978c0b5ab73aa07ca938860a732265da34ba7432995b219d2a6f6e4454a9684db7c4305398d2b8d3a9e0d243f1a460bb2254b232104ab8b5bb753d644996dda46f14bade951a4938c8265c6e6dbafea7d99a911b7f16e8e4748d2e4f5a9cb9952275350c4992a52b1b1a541cd0f3423c791c434b924230ea15f7098a23bc6731628ba6184c8f3123300a2a9ae0c9d89373178851f1830525b855309e698525329255eba850e5974e8128d2e34c18d5349a92b98c8d3919b96d2ee6bd479c914d245ed7453adccd6fcccd45a75e7d72cc9999ba7ee5eeeb3e8505dbd50549472af52c665229e62542f1a48a2840817a040a5035974b8719952a264d96972172ef8b244d08f4a3cea5bc3c4b55a34c8d566790d1684db567b772149931a0bd905b21b225d0734a64833307d18d7314b282a446a972ed1509f12d51db977343664b8d768ca8c4850d8c86362c7739218d4dac628657a199286173b2a3231a3e5e3999645fe3ca56b33cdaa7997650ff0873531e777518dc68dddc4908d6f3254b72294ccb972e5dbd19b8d65c2ff424306b26450a202896eb2429f16e1456339a541af1e52a5cc2a5d19f992e523917fbc9414f6b7934cca0c7cd0a0c79902940d68a5419900a43b3811142895fdbcf84943d69dfdbb997342c926dc1924a323bb991ebce563c1831e3e780a93225dc9793c2f2943925d1a37a4dfd9d24a394de746cdc1cb99d7af639127750db7ef5d95b364642253abc6d103795bb337e0c50b52e46ece97b04a0d747749bb25991d9da46ee48d35c6fce370a5225d29529249e792eb7414e972692a5e393535ca978f171c78eed32732348c17e94c412b35f989d1a9bf77754e2dd04a9076a72e1baf256e9548f243cd32e7975ebb828a75182548d9788cad6474521243c7933a36a1a5a34946e0dca173624fb7c6286891a3c7e31ee78cbd65f16c16d5093bf7068a4e4ae89be2868b1845013187c52150a79252e645a52bcd993a84b6eef094d1f66dcd1750450203fbf26e64a469b52b7a2d2edef952e68ab3977db95e1ccbb22868a8f2fcd0b92668a17325dbb9bf8c98a1e48a395ed7149f13295fc64fc2064e505fe17c61b50e4521bdbf6b241bc653f1c5015a03325cb97590c5f7a5dd5f7b26de9729b5a5e0ec619d386c14314152a7451f50a196c72cd074c123966648cee6e84ee5ee977337a2a64f2ddb6673a939b91df74ddfba3d012ca2d5f31e805dc41506521645073cb28a7319acb931a4455ca4d358b16449ec3a372506a4c59112447d41e34e8aea3c65222a79e3266c89f35af05d4cbd02f508c7ddbeb4589402ea52124d06e25526521a6c5d3a830f93164d78d73b9af2a576ea0cac45924e310e523897b453ac9e21a8d7f572484ab254d3a1a5db2e2a2244af2a3ef2953724dcc58a88b16a4697e58f5ddb92d7952453ab95e2e8b5438a9e2b9725a6
  | 1 => 0x2948fe628d1dec3491d4048ca76fbbc271a48c8c64805d2dc6904a46747931ae72dcd68061f5e3d3294e755a43a28eaf5bc07f314348994e80a8c62dcd465388d09c424cb9249d8af6bb370b12a654b911a571994ef70162ca48972a760d738491952304bbf8e6156f263535080672646d4f4bd4462f4122363c57a648242a749a142a70a1271d2a130e8c25bd4f1c7cb8a9d7ce8dca3467774125ad3f18d05d9377770a38e7274ed06eea5be4d3a3b4ca08dba452dde31f5b97b048b8def778c828e3e7924f1935274cbe3666bbf1a34b5fad4f2ec867729d98692cd92f342980ea73792672e3d2eeea7ce5d3293a9c69ddb8d4c97ca124a513b16bca546978b3464248bb1c5d2f8a3a49349629f1d393285236790a97684e45dc7ce663152efede94ae4b9376a4693c059dba4d38c2e83597224d0b4648d037e7b056d434f1e6d98f2c9e4d459de86c9a723c69a01880b9342d196e937ea6cc120897728734b168d34a8d26778cd4a72fe7d2362a4686c991bbbeea7df766c1ad0ee93924771e6d2c9c7971a16930523652a348e68d4c912810a792df6295f77bdd188c4b218a51a7289d48b562c9ab244cd1b163c6cc5332a738d339129d7ca8be230fa01aa13a14e579b7324f99b6e6b82d192718935cd02346af2dd422af49a9265ca152b1d4a9b902999214a94b2e4739cde770d649011f065aa99d7e4a1a52bb46cc48ba08dbf1cb4e30ba3e7e2e4b99e39cacd8eec6c78f832dadf9b42f1ae4c9229a359d8baef9c3cbcc93b18c64b4f824902a366d6265489173a74e7bb2decbcb2d1a2a54e5bb33c53bb7736cc46d0a96b465cc8cdf266de64cb76f71ba753b65e5cd26978debe5b5bb738f262c865da4a6639e97ef8f42c68cbebc636cbc4776cc142e2d42857a142869dfbf82339c69d92152dd8afcb29cd3e1444e299d5ba343339f5e91b8eb46e6662bf21becbf39aafa1838dd95224e56f776de36853cccbcdab5bb97a46ec4cff4dfd648a1b88621185099f49972cc1254f9b5f725f0188189f48b75e3149098918b714eb98ca73508f672ddc0a97eb2c4c81a5d20d143fac81acb13716bd31116a2e179c28baf466898c3ae462814251a13235cebbf978541a2c4b167af80c174eee21634d1434cc91b6edc7af285d48d19c37636495c893a5c98f14d11893a81a0d24339ad2acd6ab146a963685051aa2e4a35b9196a0977e4f39031a19522449a3bc92142e2c6b914e4fdcb8a4a3514a0ea1272798d405c9a325b85a71a3d48fbb30699249935db864a8968bc6a8b8a64921acd06da72451f1bb078a1a354121e4c6b2e434563cbcc5239234bb272e56a1bb96f4ea5aee6ea6c92a03664e8a2ed6ee5bd3a96bb828511e0dd3d115dce9bc9c7a272834a8c36c84ab3e9ca39159462f67c8e97a7436dd15338f06ec850fbb89cb7622501a428e8dddb4c52814776b3cd71cd32faf8e39ce5b8a3a2533252879e5c989373f1e24f7a12eece2a454e6c14f86b4b4276243508a1e7712f3c11bc4b40868cebb75cd1432b851bbd242952829df91de35cbfbee6d95e3109537efa0a0afc60a39671a1b2a924484b6e2d9dcb8f4cd69e6be90db7dbd35e32f825eb95d65b1291ba5f403062fe32e7749c3d69bd9c4d39cd1bb5fcde24e0bb7efcbcb785496aa6e1d26745624c48c9d36a0c8b6a2c51969232e227cf9b54083c0c68297a413884a114646626e29bf72645cdc2a37b6c28bce8a22331f3c7895dc6a2b9f36a31325
  | 2 => 0xbfb676fbd91a916f9b9e3979b26e4c82634e974b923a8c7991b30d9f2e76646914b6dd95af32fbdb860c33229624e8f04c42d144e93239e641231a66f7e4ddd98b070937069495269f7c62b34b97c2951ccde55ee1245299322962ef44da18d2e462ed4b12041b8cb9573b28aa6a75caa34bbc66f271466b271238d2641332e506c1e529ef22779a514d4a935b8c58941b1299ba565ed3e5495c185cb8d1bbb1629d8c49273710a5642b9931b7194eee3d40f28e49b9bbcc5994b705972a33b8c125d88a14b5a9d28e55f6ec825cc252a4cc96d452632d69e0bbc0a156bc15dde18cbb22249a9bc65ca276ead34ebe50b8d91325649d749177372763eb337f693328eb1e8efa0c746fb733cb8ca939aa50d74372535265eb1a507b1494e36b914064b5e3e5b5a573852a1b3a994b450631922566c726962424e49b928267092bf046724e64b7332363cb8275f573232041451a4992af191230c8cc1c1a8f73195b98c325b590768efa8554c69576463ed7d326cdb07e05724d97643771b6b7dbee4c99037128d5a02a653379876475908246e41bb1e21e76eddbe993206e3d3296edd014974d30946ad0153299bf328350f326350134b1ae75b89905c1866e7213b17dcea839b72ed10a1e7ce5f3da3c6b923cdbb92f7051536972dc283e75c913849217948c6349795c73cc6ddbe2458c48b78a14867b6096d6e6f32779abc4a57c9c1b86a1a5b852fc4bd4ce978c7b5a98c6292376eb3928051a2885ab9123c934126909d73838a4272d00c3e4859f4231b8d4d219d39d2a60d679903246de5a0c7cc52553967534cbe5b9f19795fe7828cbe7b0b922e49ca192a72dfa72f370a9232d3dd8850a4c8e4c941711f6472efd3379b66e96825dc683310c4cd25eeef4a5e5c544a20b97f1e5dd278f197275f0a3824a040a468b27c07934c9d0732a2d48d5ec70379d82fb7e7c718fbf7051d246930c262d0ebb8510112a458892ec84a840c56a96a546c619ad935e62a9a15f94d296ac599332ac90f482d328433b1d112d052556a05ab52487dc98acb992874ca4628492347911dfe3c6e6d6282f5ddbc57a13a5698bb84d213434690c5776e2b42d5ade56bf1f3b97254c952d0abc12e94be674589c44d4202635249e39b1b99196e2914832a040d5991259b66e40529a0bb1b1dea8de34b423d037629b1298d46a63a5829d2ddcf18a1f8d38a643058a26316a9bbbae0d42e49ab12d79124290f99dce461d283fc2112a55c9eb3314c9170a5122d05b33652f9b6e510eb3eaca144285a20c72060a48447ad1e745172978acbbe3310d1f8878d329c48c12c8a9119df80f662636ec46ef5def2e75cc486ee2be8118d182878f1a2f752e97f70a644d92f4cad5b5929c7f33bc06f342290996e2cab1a12fadce057354ca3131f1bcf5ddca287b142347a7144c4d0db886092f7284b97d335d3a76e1746dd0c6bf2848b4b30589143da9d2824d2f16a370be3404b9177d39a41b2eed1480d373f431b13e6d229
  | 3 => 0x3cd0d6e8310a16546a624249621e68b93b9885a71ad4f9f3e82f64ed272efdfcae894098527183578f8c3050f12b4a0ae29525fc594a296f2449acb7468b3e80921a3271629128ddd477efde12351d4d74b35da3d28c8d6e6423a1cafc9a196f66d8a2ec99d1b777a33aa52938d1d04c99cd328518c8d8de66fb9893efc743249e3b654ab97a652e782953c99bbc643b7970bfdd48f2bdf878b923773e9da84bcb7cd6bcd4735eb9425e535af351cd7ae5cf1986df28a168d12872285b95020428c68a4f8ee8c32a3aadf132417c171027a3787a84028a0f1ebccb7e72b70c1e2559518be377bca06213bd50dc6a82eee3a5dc91e3b899aeca138f4ae4a14502c639d7272a9b9c69b7dcdf9b5c4bd339472a36bb89936246e65d0d7bb65d2695351ca99362bb475f6908dcc6ed3aee5cbac89d737e4d04e910d08dd29cebd4a9e6c697af01e817abea49073de446af28b5494125e417482ba8f1b7ae0c4a25697297c60adfcd4c8c4a6e11e18b28ab82db92c498b89c4751b7335259312dc68acae6866b98f9d0dd49ca1a18f6f3dd746341a9a477b9dbb60914c4cc937f7299921226c4bd4c8d7953b7bfcf1114c9b14e8d7b36ca72ee5ca1792538d3af72e14e54c971ba5f40813c86f32f112e9e571ca772a7bb531e6972e877e3b1bd04f2245dc74f349c43d4a046cd36cead520fea85a62483cef51e3daa34c47020c1cd473c0a0691648d3394ee6551c6c9ccca7ba9d0e77979fbc7d020a33b9f2526b91a4082e0a2628db572e63531a554a6be339f319ccdb719c0eaf1bc5af5bee6439a23cbaf4dc07af42316b952a6e8f67d780abee51af286cd5cb8a128c12812ad683c7a9c46c78fbe913f5c430d1b505465c122878924a5197c45d399507d1f5c1cd475c1454511230515722c6e25e309e2182c6b9468e8e2bf70aa5728d351732fbeda1dbc39edaf963dc81ce09d7635f9d1afb7959a9144d99266d7831d4bf52fb7977f837e792ec9152f60ac59b8e31533bb5e3431cb46bd0eee5b29c6ba44ad3e74f74ba7b3346e124a973a6d21943b71e293dd7afef2f9e0c79b337ee44d8af18376e18771e662817dcb91a62b322a349e098a9569e31d133d5bc94c8c7c6f18a96f8dcf64991b246bd9957a07322550942850a532d489692b1d13a293f0c5c2e4c42d65d0a86494b911a9c9d94ae4cbf4e9a0bd7685ceea15c6a7b3bb7937676e
  | 4 => 0x9382edf40d17af954271f3e8d929a3735dd994395fa650c8c9922e6ca982846a71a949a99b87493c71b79d7f6e06e824cc9dce64ecd4f651a72fa6eddc3363958c6b2a774decbbcaf933ee665d8d97a53c14f9d3dd1a854e58e4a1a483354e7bba8c4c7f5f0f17b6f59dc365da1757e01f7a95f631b35c183c5141f44a35d71b5d091409518daf2931e7468c1edc60d127588d5176e1d14510a11650b9b6a80512122f18a12508891646fe21284a29c9b2e3797c2549a5b6e499372746a4ad06c914fb4ba6538ece1469c8977b59562c5037a6cd076e62b6d2ebb45ec97caa50c06cea42553a4cb91b34ed9264e594defcae1724d3c17a4a1bdb2553cd2e4ddc5b2e2515268f6b97dbc69d78a236f18fa18d4e4f3c4513942525029918b6125680b941ec5020a38ca8f91d48ad1a44e8bc4471114c956f5cbc47ec4a57ae5bb216894a5daa95380628de685a55282753123cea118c97dc2a454dcebd9c972a9d30c1acd22456312116430b9d242860b1468cafb9328a996df273a58d920bfb8e91c57eeced733673a31b9636b4bbe2185714ee58ae5d912dba84dc64ec947e9af4cde773a998553ed82520439b2633a56fa72ad68e6b9db6e3a577b48c5ad5cc431ae48be954355ebd215a188a208d82466d989aaf2ad7254e8d53c8dd518a999224cb93ba54ac92c7b94293ad0e1aefb5229daa04fc2e159546e50a3905b32a693f34ead5f8c8d5be468a5cee90a53cb5f968ee9d438cca78b15db9bb8621ea0a8d525d68a34a191f67e0a9bd9b6f50f1cf76bc1d5212c74b7625373351f1718e6e18f753beb5aa79383375ea36f5fcdb64cba8dfa6dc5db26242c686497828d0169c6281ab6fa81776e0b4231ba19776352b8c684ba3754d0a0a645d9999aa9a0ca9abd83d9d2a773075e3829d0d74232042764d0ddba8d3946a54697d276edc8106641d6fd1e7465ede77a36f948264841bb251a3d28c9e5b7bdec171a8a537729762313f8bbbae0f43dd249c9e3620911b36297d65c64ebd046977e5466bcb151a7966517382e4a9329326c12aff193adaa14d1a4dca3dd026bdb2e125e994f4cd22e4bb849bdca0e7b46a1b3c5362807d4a57aa60998f1b9a1268d193ce72f1a34d0a526d0b41695324288f7caeb8d2631e29a62a680d0fa08f7f55ed31212230526b830f8d62c54251a32e1d3e8460f258b1dec58cea7379b28b154f28a128d339952af70958f04a954bc29c17d7f4e17ba6b1a2d0206aa6546997e4d26a809b34f2efcab830a0b148068d23388921f325cca3779df997388c1b767122849ce334957a06ec4fa11251c8b12847a816514b5
  | 5 => 0x3d2299d1af0d15769ce8c2b74eea3050912471112426f26563d88d624d3941e4452415c0aa7229da14482d5891fb8926123d48c297d9341e2d89429d05b24ad6946dc28492e17c4a73490befdd8d6a7cb8b721957f69a326cef5eb1b72462ad33468c630d5f223146e854c6a3b24751e995a923337af226cef0dc3132528d050a3628a371474e951fd189f16984a723476f04fc13ad2ee491b14acd0a25cc6941aac51a1a28b941ebce8abf96ea6e1454114684ff5eb1a9f09c351df1fd19e5c7bb149e6bc68d41232394ed0da91255797284d294e63f85d22d13b2638bb46c51aa53ea2dc892644670911a4e3efc3725be687af2224a313fc558d2eb449937339a8ea6f1df24c9ac9ddb9a62431bc6e5e3caab3a29a70db229f6e7b2731a2dc4f7bb8285c9d386b1e1cae3597c2650e14f9df8d4a9ebef8b6c9b9c37151f71a9d6a2c911244d7a92e91a8b498c5a656510a11ad50976e84e8b6e254b54882e5c329b7e5be27163a2287b7b92666e162461a6fc51ab1854a274e9dbb49c8ee379d725f8babd7f3b94af53a132fed5ebdbcaeb2afc990dfb48dd7af4ad71b1f01434e991a4908f1a51aa15ea4a292e2af8f29cf21466bcf97491a46d94a6f5c514f689c5adaa0e7b9028e7cf712194d0af42c465f62bcd215e4d9b2327d8b546ac6d3c69506666bd40a2649a9b6626e53e02590a62bcd1fbea0a1a5224489506cfa16aadb9dc74f772ef3179f99469ca93c3ac9e74671d52d64eb2ade350977dac9c9c25ca53268cc5325ace957e850a99b5dc6547c213f2a66e18b4635146918c34305946920c8d4835221f03048d6bc2e09522cd536a98913524d9a55ea4bb5c684fa4b8872a726257893a64497423490d138d30a52d522093ccee5e5467465fd79f3971b2ceccbf164cbbb59b4e9e4b7e778ae5e540a26ed1b371954ee5e8c85246e572549c97a8e0971b18a4886f9b2e7efeb283d37024c9ba9e23049f53c460d69cc6b4b9cd8afdf7f8ce2b4a8ed971891ff17e4a0a73a352e182352f1ae4d24fda59ff1b7c754081addc92364a1280bd39199348d7b3370bd7d4af92877e356878b769e2372dbde539528644aa5d7ad3a1cf592e5c5cc8a52e573a533b73a3cf86d918b62094d10f2954f9d3bdb878c50665e4738af509897850cb7724cbeb4a97cb4f7c8a2ad1f1f1cf1ca997e4f0cdc158b50d37eeb923162d723b48ed2ae4e
  | 6 => 0x565134b1e291932a85097e62d373e5bc5a6567452fb8cb79516a05271e5d8f8925e9dce796e7716339ad6e504a42e6699b4086e63e744511e8929b1534e4b2423764bbfde546a54bba015329d4969264adad1af8a532ea7a22902199325ca3e290509582760a744ad11abd227c4aea4cbb9328d3e25bcb953a5ca9543876a3af673e127871e1265d356c69d1ddde5d0a7c65cccc2c4b52382478c92a3643b4e450c03cfd397c2554b8dc5201922678e1265e6b89139153791e26a929d497e25c8df30a2913de678cb813f2a9899ee667d8d091dc4b322e77746f26f9323be4342943aa4489f06b8c684c8c1bafed4fb96af5f525cb329da6de1ae64ea73b04cd71b18c5f2667199c8d4ab9bc4c9464bb469527af0be918e625d1075484b82449c0975b952471e32f065472eff34a690912481a482e69a0d264c8a9dc24dad2676f924c2859a4080915b87c691408190f505da24be54ab2284a44a99ae832a3af6cb9cca5ee93d904695235ec6e99adcefb12af64d4dc8ebcae6edd26e0d931aa50e546a4ecd265d3e08100abfb6fdca73a36dcdc72c9ddd25759d4e9cee681075c1bfb5d6acf378d9228cecc3c50f25ba751a72e748e74d9921a831cb9946a5124524509d458d299d28254cd3149992b7e0dcdcfa61b4e4c6bb1934be3c274c93ba4e3338f7d23f76f4edd454f2dd447d097775c89d7ef8cb87c6921283a8952246755e30d13329926e122b6946e8305fea350a169af625698860c4235a094c8099712e688ae62cbf0242da0dbe2cd1f34549203ebfa8a3a2860a27455f5297d2afc5cae0b2b30789984ee34133af8f1424d19238a571957a5235bde8e58c86f77a7268f3e62852034caf6be373c5eee878f28dc2a76c9450f8d71ba4ee71a762418d38b6e8d04ab982732a2525a91f2e551c74e950e7923748dc7be6ed8d38def8ca0d41d6f5c65268cc4675cc6dd975c8c77324ec77d2cec674bb9b97380da9517b2be269f62e2ccdc8d4125c72d179312c49121a50c8a69b95b53aa4bb916e478be64989f362d98a2ec9bec1e2c61d1e2d28c1ebc78c4ac4bb42e2c63447ac58a3abc4b363c4aa51a250a64abdc9133c10dda850ba3e992f5eedae5628c85af4bc3468cc6875eba1c784ea72e9f08d1a5a1b9ae3739db6f31634f946e0dd09a6e379e2a7ae4cea32f6e4bb469c9e98a5dca69d912e73b377a53b2e5bd49914e52d92f8dca80999237509376f46c9959325f1a4974e810972976f75e0c98c6ccc892091264c6c98ee491a3101bc5cc5a01e8da93264558926905093281c8d41c0529378dc8d42b509abe3d19f5fce9b172d509d
  | 7 => 0xc97325da1b3ba134d24f0eb4e9d1a38d3a1684a4c8bb2f98c249e4d3a09861726caedfec31927c77e9892a32548ddc36ab8d536705acb0095a32446ed7c68942cb1971f52832f1524c6a77b348911b048be30934c9b4a9b951afee8d966261f26e46a633963a522970bf1a40f185e4498dce5c9a52f8ca9192753edda9a36aa65a94f26e4cd66d329c14dacbbb9a4e495ba34ca5b286691b09a0285ca5c57b121b4ed0e9465d4caf625198ad89b049a52a4f7e67d472914a9ad911bb743e3d070977b2a36f2e62167831e46e654cea38d7d3a5276d19777a765f2f146d835497b8d5cd2ef2e951937fbdf42e6e5dba8091d53c49289153954b94e472e73314ed97e4c993b296e6aa69d1c7332664f32573c7813cea1c31ce8d4efc9c77fb932e24b894034a28417c9893b2f5c9365c50bb82478a4ea04a6b834989485ef498c2858d3434589408050b6a464ec1aae5c9bbd9ae38d335c6a54f1c9a582354989dba6a5b1ab75322773e4a69d1934b76bd8dc7a391ba954a3b2548e7ad0ec5f2f1d36acf1a7c09af0d164c8dd414c89725b7621487ccb527b44a443e39f3d83dcecbf4e76e37cf192162501b3e9b19243244a91a7f75366855d0e18304c3730621469cdc990d725da51a346c18902656de511167e553bf4636c1f1a5f0cbb169f571a5f2a19b377a17f64942a64e61532549a34e366537198d669b9e0528e426a5b29e0c74e95fc0cd35e12506f1c1232a3f14bb669dcef0950553a3469ef49f1250956a9f1ca9d8a371cb9891b4be35cbca53c65251a3548d82f73e2d6421e3e245fe2d1073eb2ae6091724519382460ef725148d2bc4eec3d59d47e326646afc6f957b046e38258c91b3370b9515a095c3bb994e6650733a5e29347bdd578fa6c3f2d04aa37f8eec6de463b92f2e593db1b21edcab13e82fef92ccfa0c52f9c9ef2735e9752f50cd96752194f277db9a5d0e1297f0dd2303799b7bd3a59b1f0ed8a9395f1b2f3d97336d5faf6dcdbcd49418514994c80628a66d6f3488379713cc4911e306a81e472f35054fa32b8c926324490d1e2488f189cd8d4065329159549452cf871dc6d02934dc620523dba58d2500b126c7b12adea125628d0ac74ca201e8d599cc2f89d26a448c1f4862f28510356b979dea5738769342863a57384cdabc526bb32ff4a32692122ce55099de9704d9a4eec14a84e954b11b62bc79932c64623a7c88c4e2b7124e6d592245dab550971142836f8a159460a538891b734e87042a1389dd99a4ac9ca77073df2d3cb26753bf4f8138dc3265a5b0677e5c29ced7d6364d82a30a8dcb627efd665da53252f4ddfaede75264a6bdfb6ccd46ed0ef1b90f6abf8d2c1c3252e6d735c
  | 8 => 0x20665eeafe7758af6e348d1cb4d009a97fbf0123ceb13e2d88a1ad140f3b4f6af6e9da89662848f6e82a66977e4df26d57e2a28d894cb1889fbbd458a1b4f7321276e0b345f8d41e3758f146503962e5426126d42636292f8c635a093e287df158c6e31e2d3a126284a52a2458a122d9201b771973682f89a3baa0d122a88d122eece128c9481e2d1c8262c51728971e3c7d75eec78d1eec6c93a0651b194be339a19942846b9c9a95dce49201e84feeba5da8c12507914087712183d18f2f8e3244f708896e447b2bd7ae8a4e24ab93694495379700a48808cb90304c923245892a325e056c452f2e4848c126f98a8d2f18c128c68a12865de148f9b716544913ae4c94487da8c18dcf8b282c9a5be51a20723cf9a345c632c4d090f129d91f48bc78b6b2e5d3726932bba69c9714695a4e4994a95ee5229df4b1a336d38d4c08d239228ca092e3c932324992936e65777248a2432a05b4ef8cf971e8da9dbb4e5b5992b65da727b78252a4ef2ad264b99d796fcb4b1d2984929ddb2f852d94a66b64ada4aa53b6604f72327977eeb76e371b5a4cd3eccd277a7934e46dc68dacae92e4c8e141ae493b7b97378e4701a2d3ef257ceadd82c92919de45f282f1d1122c88a4d530712750d39291b2658c553119c3c4ee186770c123c621a03c5e017949d1bf4705fc63cba3529d3df19189941e97725329cea11aa5497a79058c14324f712652144c313f7e09d19f162c954e02ca09263d5932ec48a85e3cfd1142489a1849bdd932a3091a487b31ea14971e5dc93426cce6142469b4cb448a507d3a1423cf92b8c4f9a6a768639182fcba1d65f8bf7d28c8d7dca0431a5dccd8ee21a5b6e1b4f5393798e635ce51b1651fd2ef51a4f2cc8d753ec463325f9d225ccbf76e8aeb210a98d764a18d4673964d2a498d4e5ebdbae36c364c50a8db6a77a1428924a364cc966c5128d9758c173898d1464a5f13ad91d1e5129b4fc24702a551ad40752176bc0d31263c50a25c452de05ca172634535d9425c9977b2eb185052856a50dded7320b23db1756b709913495975b8ddaa15046e8f5b7c6ad22a398de37c48d5e2940d2224a915668d17cb7548aa22caa7328d3f3c4349093231cb9329b23792346a1c13a91f418f348ef471cea13a646f04af8a18d3c4693972dda3ba86573324a0a23d8e3d8de44699ce3512ed10a0144a5e648d58e0e782fe21ad5a72d94fb514c9b00dccaf6ed5b531d1e72c5b2342d365d79b2e5c5cf5d01b8b1a7122531f6e80aa0262518914dc515189cd8c6abc61a1b97124182da9d27749b4122b121423193119ccf9b72c547250d2a6f62cbc31a58178d68a245fdf7d4629674ef31430614a9b145c4f2d34aa323039ed8a8d094875ca953a563c47e4a3c92afc6cb43ab9c7c6950957bc49e6e77f2ba9e3254f1b7354f4297799d29eed746651d93a96cba4b192df4f7e0a44b9d41ac530b2e30cb1a7b068b5a804a04d4e3491a7c88b2eb6f52c6ac612362c8eecb4c5ad3e284a0466888fe42795c16b59a534ad039cb2636240e69b5
  | 9 => 0x14d0e9a8dcd40dbe9c60b347cf9a26309ee1649a892645ab92e3371323b8c92162c4cebe31a932b7c5c6183ca195a318cc163461a3634b9f144d9322a337a435c37092825425d89048c284dc971656317342a852ba506c8a4a5964e34f2f24077891123ca11eb72f8a4669aa014de4cc97268f4ccd1066e7bf9a533225f4972e4e5e2d68a991bc948532b28f1ed79c973325c8d929cca912f8b45f2e533569e460a89eeddea945625ed35f0991a8c6977e646d850946a99366da98275fa97e7507319cebd927b66dcad20f26cc58c2e6c9b2122f8e34b4786412485f1951866ec4dc5a112e521d48804911e54de3912448c3e557a9363c5a7c57469993384924bb248d18245a0995315cc6ad25ce9b95ab16cfad3e63cd8b4cb44d3da49397409d2dfc62c4a94a684a73690a15662caa9983058f283c6a11e4c889249138abf4f70b6540aa11ec460ba37ca4b12813d01824f9f40e695252a658f47ba34b143c6a312d4799a43c5dec42c7892ed0a352b424a31674593409d277e7b8a11408ee8a1824664c5b992624447e3e23089b68866346932e2069b68e5d6a0621523d8936ade56ebb7100c422d4cc9395a6b9970bab53709ad6577adc739a5194ebf2d318c54993a35c9f42d3760cbb85241fc69243f22fd1dd7069948b64172e3325f4abdb8ac8befd1be9d18c159a520247c994d648ab76ea75f04ebdbb22224e8b26de462913a56f40875a3533a4a1c5993e36ed6866ec4520f9d4b1ee95390c66fce84c91bb5cea0be595ef1b8f4a5def8a50d196eeb4a4b243c3b46c1ca86f95df85cc48f30a163d36b16487e23a347e45f436cea174d0c1e8c9092a2b8532648eb799ce951c77688ce72f1a72a75cb7642d18d2a869deeb9a4e236c9cedb98a9b56bdb35343ce9c993db6cb9883b48e1732ece54a9abc03c7b26fcef76d9c3aa1dfd38b7e97f74b6f2b5ddbb751d06f42746bf997c9977e5dd984d5914fdd027c5b29a31fd29eba532fcc6b32649988e8d0991b6f6a9cc8a4a0bd7b28dc735c4722854409e376537ba23959b8e6bc81464428d0c6a8bd9cadd2f18f1be3023488da8c26456abbe946df1282e726ee4ba9286ca35377169bebd78b273c36a3518afa1ea64d95629cbdf469cb9748dd2943a5c8e52340fad1a80d8a4abd9c934506201850eb31f7cba9166aa1d46486d47245a13125ceb71898f8f66dc49ded8d1b9571b049a89f96fa65d249ca30a461f7d18f28c7bb95f8a4a3345c8af18d65e268859354171bb73256872dea0a8950ddcdc166d91156648ab64686233b9665e3e849216e5462569d5421e086e251b4f1b968c86e296ac6122a8f1a56480ba84095789c43c628a42698c5ed5020732c6f5d7b240b12ace944bac4b56e64d8f1e956a64b8934e36a29c6c78d29328a448918e4a1bddb84935bcfb8c6e286733fc1aa6bf71331a62ea096b4cb8b12c4529323c99d266879442b47f3a1e04912a3c592184e846163c49326985b72b8a5d3e02453747b869f194eecee37868c1284527
  | 10 => 0x656ecbd70d3513889b54284aa057471b943c168d5a9d3a72bd77a96e810c9e372e7126d71115a4b13512dcca91e2c7f5244ca121474a2f3fbb60b14c52b52436fdf4e2468f16252cebed123766e5cc650297f399244cc142469b992c59fa1c0493644da8b62d10891a24a31347dc8c345cdd0a171913522c98c3f32364a83c60dc194689666da192e2b971ca24fece318509407c98c32d0609b829692488069364d3ae2149849b93311925ea13a01250cb2db7058ae6491ad434b849c943a4bd686852665d05399793afa14ea3791cc55c4d929caf12c96dde8503541d93c84fb055cb844d5ef1bb674b9bee9b1f8f78cc6816b9238f7e34e2b012248648a564d34cef72e6f99ce673d92cdf342e451d92ccc95ef731d3e6ddbcb6947bce8d2b8afa1465e698d5a8a8dc5ab59ca13469547250e32a764efbf6cb9976ecbdc8265de682654971a4b9dc3d3151e9a615426a5488cd670cc7290e591b13eddf431d4222a55f2fb7675e78eeb75f43bf1c5ca5634087174b8e57cbe346e4ba78b2dcbce47a1728f164ed92764bf49271db22e534fb79cac9cd691529a84952351b2c6e71a4e266739c573b73bf7f6ec997f026dbb2f624c8d7f0db8b2a590df6623e4794be74f77695339d2a7778d2a32aa51bbcfc49c5c7973168494c972e670a7d09122f2634be7b260a95c7815a6befd0a4309c69392853e2a29f318287943ea09529d2675cee8c5d126d54293251aa82a31a739532425574673465d5ced13cd69b5bc89a912657922e25ca01adf139124a939904a665c97e54aa3304b7937efb7efc2e649331939977d92053d3bab6f32e50163d3c8c4df812a69b5d2a52e9536f8a5e09382a6f6f2b96e1740d8f223458f3b226489375b8f72df8a4162931453c868c163c78b689109fcb7f8eb99c72cb9374d0d1f70914533248b3485cb796878e5923079495404b742d7072e4506d0a9929b51a52fc9a53b84e9d7286ecd7bb6f8d4e9f3dd2e5dfcddb25c12868d0917afe6ddb6773a59251f6b3b052a332673c4448d1e9339e2257dcca36adcf1e72b7cabf43bcba31ae2973e32f74fbc8f8a14f7c9df4a4dcbb2f5f11f311f1de451b7e141ce24f7365297237a43e83a0d2ede8176f8b96e918f5ee939304ae3279a72227bab91ddcccc5bafd0938e9146a51aa1ed8f98be98f764e318a92629d012b89bc0f428375ca64cbcccb4644be2a06a0248096216245212a4ee2064d77a4485c4952a4b6489db86a625b940a2685292724939db89c5c6686e5d0e244619246c48b52c461d2edc4ab62c95a143d50e373bae53e7c5491269178a5281aa01ed65c8532e94c692e949f1c7762ed7e4d4
  | 11 => 0xd94b670dd7a95ec17b15c9d338518dbf851c9b5934bedca89734f5ecc9d7062932a5b7bf8f1916e6b720d845be3e049962c7b2a7533b37659245a49e5764f0a91a50b1f8e5cb3e551b7739a4744c98cc6e73b1b93ad501d6a80eb5411b720b91af77bf47739658b729498a426a7b2876a58c60f5f2fa5d1e505b41b271cc18ae8121880a2962a14292ea4ca1169772856bc58c63c0ca14085acc90514dd41db1e595cd0c8c12a88d4886449c72f11547c24de948466fc7baecba082435971a560c52e4508d33a0c5e82e72498db975b23b26251b76b9388a261e2cb941f4d448a526e6f4d8e74c5f4b054ebc2360dc54e97a99b874e5d25c6bdb0a19182d48f165f20b34c45976a45bb71ecaf9b52945cca98a98f3a44a9d1a285296f905b212337f34674ca4324a932c1ac6b468939df4cc5964135191dbe5c98c6e556eea94c609bb32a0916355b264b76216fbaa6318c4d0de11a48b275281118355a752339dc13cf889244849f41cc4e417e39894e74799ed5310d5f756f33addab14a9868d4cbcfa04224e89508158ae0d2746c63198d2224ba02e9c5f05e36777d8e56a8129f2e329897896e814a9ba693ab1ebef5c1e6eee4979b121bb724a1bbc25c9eb4fa135ab5bebcc81cf4e72e677bcd65eee9e0639462e493328d1b736be374e29e5c8cd4bbd3bbcf2a1da85af39975af3e338650bbde9c6e23cf8c95777c9ec9478a2654a9fb8d6e4ce6350dc8ca478b4c8068c2426f6bda7ceafba5f71a1a3f2a064650326fc4bf1e22858be7b18b53f3246e6465a9f14294f142dc5356a7cd1714646955b3b24c434ca20a72f2df15324d44b2e4f0e8ca5b7bb2a776563464c91ad3a61a5c921c5b9cc9ba80512922578b9176766933ae76c52254e9cde4ec99c31cabb259a6993a5768dcf9b55fb6fd2bfc46a72a3d212a6344b3377e5468c50793226fab3c85ca17223508b482d4a71976f8b4ebc58ca5885a12884675e5db2931e28d0b162670b142989d40a1024508370c3b206095e9450ac4ad0d0237f66b523d589144ca2049950295e804931834989159108d563198d6b88799248cda8174d18a4123b4c99723529973b66974bbc66723773998f0206972754931a94836c68eda52eef7c97a85e4daf65394839dfd85590a5f4ea6cbe5f15fef4a8e6b8839f04f98b8c534e34bb9c3bf6bdba8cbd6e7153978d8e36ecf765c74e4dfcb956a0a7b9070e4dd263934f2d3a29a5c6cb8cd176e7cab741469d1d69a4c8d7b8d176e7cab741cc5953a28ca4c575a0f1e3cd1de7c0a8f2edcfb31bb2339572ae1748e79b56940ab31f8cac6244c88c698898a3f74fb43a845379174b8914694ad
  | 12 => 0x30daf1a24ba9647e60f16363711624d29ba9d0eca2ad5a62abfb891fc3195bf7eea14680609163131b902c637a1d7678bb7f7372e2c48c4068514192f7df166770b1a4a5df1628c979ce65c926d44a5e0247924c80a39418a9cb3a4687014247d3a72d793157c6b76a9455f5b8050cbd7ae6e923130a93784a54c805e5cb7ca5f4fc078b153230a1630b8923b8bdf728fa4ac68e5d41230da3a256a5342d6928a6d544b8d2864c2ac6629a8a65f1937c6a02880a65d7b77d093acd20193af6e6989ac6989233562e644ae9cc5248cbe6289920ba09086a219921aca9cbeed04882348ccc68a1a286362dcd286293b9a73caadcdfc1924a01a5100dc99681797df734e78fae2cd257dca69932995950b9994e35cdd2b175e7e255ce570ca08d2b1e24cd5be2c5264ca9482875a1190996faefee248d3266adef12146cd92bd7f98d1b239a727cfae326b4df0e6b676cde85cb7172399b8c3c7f3642d2506e32e2d26be309d7ccd8d15af9975a3593564bd1a65ed1a9d4c3d2211890e8a1829ca629732c8414dbe59732fd497bc512eb7bba17342e54931baf7dd3a3094722646ef7e4a6331a47891d77488cd07c6953b6f64a6d5cb97765f0edad2f38db994ba5b09b52a3d04b1e646891ed5239d9c540acc85225348592bc5d8994145ca5c5286eddbdd4c994d7af70b835491332569a166c52fbb70d52c0d57afa5d44995e264522e85aa01a4e975a85d08d62806522e85a9772286323e6c59318d52976290f9a6a6ee5f6e845b319c060d3e546b56fc09931f80fa12ae46143ea65d2b881a93324d59da17a5f04c50f9f1854bf3d77f2cb6224fa81abc88f4a4c799377a9f73a6858fde24b9f5a3c64e9d7efdf947e4f39c691e32f339dd127ef8f122b197298ef91c650a09248da752ed31f44fb51ed8d24be3d62c9233431911245061a343f1a446d462da66858d56d461419cd046dd43a49edd7120e0486a44b40a37523cab428947b7b882f8f9c2492d127cba943c322514751a6d9b136e4648c9d19d6e0d9d184892e2c90c5e34a2624e636cbee65ce8d8f28a1a68d73152b60a1291cb1143ce8a2570b9f244dca316508dd9174fab931b87437889b2254f28936d13cbdf4e74bc7c2eecd69f82934d6446c18f34672c4ff7a718553ca24db44f9a366e5d90c9dd188978d2e5e0a1ca66c4ebf5dce94a552a375029a9af64693db9c6ef76866cddb74cbf7e4dde3775a74d4c7afa94ee2fa4307a7932b746ed9a84695d6f5cc73b75c2e299711e9760f24c8f9a2e6f11f4a3789252adc9956dc6f5182c4992a512a918514b5402c5a5c43d00a2bbae0a178c623238ca352a49bb5c65d993b9af71f91bb5ad6f2b72336c7620b99719a4fb2eeb3f95ba3417a650b9caff6dc3097046defe546dd05fd73ae54edbafeb46dd97046dd073
  | 13 => 0xd57f79d9b346d64e774e7cf72fc99862632cbbc61482377cd7f8cc68be3718d8979591af16e143c6921ac93ca953b58aeb2fbe2dd8f9a0692f371e1315f7bf7e563a89afc89824526eb8848a529baa6414645e9d1a662992e363b9d6466cd9b648a722fced778a098d325cacd229c934999499791cb968553c995bdcb9698e94abb4674a4cdc62f3b3ae5e952e84a2b22e66c78cc976bc7aa08d2f05ee924d3528285144d4e4f54fc0eaf4dcf04ba771aafc1d2f54c127a4eca8328f4a9b86cb996526c5390296bc72ccc12d0a65f2d377ea56f155f325a6ef7237118547f5b98f333dd2b6f347432e6988d0d0e9287a9d92b2e6e149a70e2a50dd9926e50b989a62e98a5631899cdc4ad1cb59922fafa94f8144dc31a9dd9735f97d682122851cbc99a84c4d2b2a190d1bc6a050a26bbc2e48c72ee5e8c99362a9ba4e6d97109340854cc35cdccc94505204cd7c664db102d52a64ebbddf64c26bcbedbd7ae49d94536395df8f27326f4b5322953bb77a37e6d75d1ca857d064d75af91acbaf732692915bbbf032358a12e5d0a152557ebbbd731a6f9a56ee8bf96c4c6d215ea9929b283178d46747a62bc1cf8c49e4e393813f58d8f81b4c6d050bf97ab3cb4235fbd7f72741c868968347a914814a3e9dae51d7269ce93724c99789ba1368558ad9e0aa0e52ea4cebda549a92fa194c99bc6b8de7779d2e865cc4930f4e75bd073dbc74cdb398cb94280f4d7ea5f524cca94d724e2f124926ebd4db7a931ba14c858c8bbcfaa94d7f1d036d53c9914f332a78af9d6fcb8a624813f2d9ca8349cd51df5ed75cc917efcb9c28a29c05548a938eec85286ecee974d29ba5d78cdf271e05ed70508de1a46e1c14a1cb3afca92993264dcfaf5ebd479593cc48a142cddf65465dc1e4ca15998050c18246975b4e4f04f70691245d06336e705392b719522e71e3684a453919b1cb971a9ed952650c95ca8cab89af11b8e4a1ba2a79c99932a2996d0d929d2e88d6ad31eb9dbef51b97a854bf4676bcdc6ff572dcba1242851522306176ee4ab528acbb44cb4a89a94d30b2f4a8a63a485153a6d03436339ee324d8ab22b4573c6951a83a3ca212f25295e2833172544aa1b92578f4e5d06c2a529972b2cc97bad46926a3595c96a4aa6
  | 14 => 0x1974cdcd7d458d4c3460f5e255dfc455bdcc680a0a3a252a01ee456e7254ccbbd255a122645dcc9b372496accb9248ee1514dc63719cf29a325c65ca1407a6bf52fa926654a6b9271789249375ea6dbd498dd0a642c645de7d54a6bf8e81b6a9e4c8a799953c57ceb7e5c5312409f96ce541a4e6a8efaf6bae648bf7e5e62aa4549c07d7e097be42943be774ba694efd85d78cdf2f02f6b82846f085a70e0a50e59d7e5494c99326e7d7af5ea3cac9e62450a166efb2a32ee0f2650accc02860c1234bada727827b8348922e8063414810894a44d21326d79d9232951404cc8b3e5460a46d454ba94d035146490c4cd0d8ce7b8c9362ac8ad15cf1a546a0e8f2884bc94a578a0cc5c9512a86e495e3d39741b0a94a65cacb325eeb51a49a8d65725a92a9991f52ad5a6431bbc8a9ba462528596e5ed52cce142870cb2a749bd8ba8d952795cd8515ecebad96e9c5e67293c2ff41a8c4ca43c32f8bb7e5a1a796e5ca7d7b6eb89c795525798f463100c729b1afb9cef8f46d47b5722dba04c805a13fd7adf184a8939cdcdb756dc91d5e986705a8d4ed4654894da350a15e8e8ddc59aa63ed525f7672e950a18316f4637ae4da9d9c65a8cc8da2457ab299ba8f4a9e5ce17399cbc8653991acb5deba292c81497046dc5dcc6974849749af74c951b1cec94784ca6ae4548d2778ba345ca862505d1288efeeca29b911bc468a52357921a846122e48bb11228aa14c245732a568e3469cca1c72675ea28559fb98a4664cd4577dd22971a17e4ccead696ba726829bd8e335ca5d2a9a1cb2b5ed23762edd5bd1bdc2ece1a2d08a68bd795528c6b32a9c65ebacf81d245188d6868ea0349ca0a1ea460ab8cc7b214809dc5a2969743cf99229ccf922e4daddc5e0ec89930ac8953ae51bd799a7c7df62850e6635bd3a654a92e34c532b76228568a696331a6bdce6701f2dac8bf269f1958e86ce1c54d4d9c24df9ca5ac6e5c5326b8d6f6e93225504dc93f7d8bf646bb8cadc5f1a65febaf5c8928efcb92ac64a934454c251afdfd74a552931a774ee4e9f2a142593142cbd1c54b270534ba5d3e5646b938b76bd634bca162498a91cf129bbcf763dd4af9b98765f795af70a2f47117663f9b1a43451a93228f552ca4df99235a329939a06850523658a9463b725d2dea58c897d2537a1d79e3
  | 15 => 0x3452396289a6328d0a7283456fde54c8ca830535186c68b123f809a5778892a9992b188078d2424ab537c459540347c9938c60f128c60a6e84eb32e306172ac918a508daaf99bb36c9dcf88c4030a75a6dd7c88dd6e5f3a7d68f167468d40533244099bd1bc45437c1710a8414afee734a6538d4dcc691763539d796a9403e40f919088d332235e3474ccc8d82f492abe35db98f1ce271a649efd2fe5b9ba9d1c77ea66147d0498d7e8c98d4f14ca1707cb932afddcbe31495ed6592437772948bd78a354e74cb82dcb7a3caeca1646e0a183d4a3b86979446a5ab7658e449dfc3aa92fe35d12e36462dd40ab2bf2a44a8ca50eddb99bf2958bb5c7286f5ed6be62fe32a4ebb973a1b5ecf7c6e72e764973334b4ca6f50d97ee72de30da85e297df991a9edc572fa6932314ed73264aa9d6a2f9553bf2bc499c625325ca932a5f193daa4c933904c96dd4cabbe0fa04c846cb4cde364a9324f216cc60f4cdf248dd279924a90d8f9029a8da9908a84a3250c19306b152a52a450b52b428a53a84a68d5f928358ac65c9a540dd289279b89736d4ea5c4365a5ba2ef0d14e4ab9bb4382d17c1a1912364e52637163622b2a941978316231c9a578b2d129db1e2e0c4620729b20a43ba4dfa94f74997c78b99dd49a6472f8e6a4e6977f12e54a8d277f4f03dbf12a504f426651d0dd2f36b24ac671953a76c6e2badd97829e6a1d4a1d1576650d98e4e5a37b8c9d93bad0ccdc6759933bb762be5c6e32bb4a914dba853779a15e5d5e59740e8b2486febbfaf5c9e03c49d424467014986922e2b797b8245351428ab54254f8d682e71132c8a09649140c1894ca118c4fb934d11b16b335e3972bb49d92694b998274c93799b391b5929eacf0488d27adebce4b929332e4a246dae4c4dccab2491baf43cb66da974493bed491a46565f5248c4b93435a12125d311e029bd0e04d0e332e4a8d3481a096ee45944c4d2942f184a152691caea8f64a9525aa07280a8a232670c363068dc63d48fe049233c434eb14ce7a268c2dba81425012e8bdab74c6cfe515bc95da188cc9c526774d6685ab4c87752be6e61d97de56bdc28bd1c45d98fe6c690d146a4c8a3d54b2937e648d68ca64e681a14148d962a518edc974b7a963225f494de875e78d3f76a4a7668dad0cb99cf9ee5f93337428675d8c290488d9afc9dcd14c8c51a62398d3162dc2878d2435927952a76bbd2055cc5bb1dde723aadf1bb2f0eb8f1cca5da9ca418d07591977754d7bade5e5da7336bf0133aa47a92ed6e8a34a57dd523520c66ad0c9
  | 16 => 0x1e2cda7953100b629e63294344a012a09952a508a16644bc9a424b954684bb4484cae3c824ab5225cb9226d53292a31acbdc9940b4bce9f53a97aabebd4625e627a9d3b935f3ebd55a5482ae0f133b1a723cf72836c848c165450da0c530b362c4e2ec3da0b2b8c9276ad5014482f1a712e69d0bfcef5f932e76da37a8a75f2359943493ded9c682f4f9b2dc687da27e068a2b268139f409da6ca3c51cabd724d04f8eee2947d1c8b92fae3c72dba14d26ed0331a549a3d59a3a4c46543633663a5c3a4ea79460b189b36697be44b26806488d2f37099ac88f24cf8d0997d353c74e8911a9a9f56ec6ff03a313944d2d32092a460c412504b4f1a5f2e6a5ba041757f6a5265f3d98f2ced9cf95deb2e5f36bb062fe3af5b5eb4e6776ec57c6a9c64cee34aedd16a5cd42fad926c7d2862efbbaf52a81ae0cd324dde52bb4c362c4cc9147ba1bb4e850e17b1d097c0bc8bb3314ec9971715140e9d3e264d4db2cbdc4c5713243e3b51a94b76ebf4776dd98e6469932f6643e255f9122fe0999a850dad7378b8645331a872e0a23d6e08c536a1917e548d92fc146e5f5d4eadf5f4a1ccaab6a344973a5cfa7bbb91abbabd3dd16cc6a9cb247f3525cb95c434a8a4c379a9145caa82a545112287762d6245266e687c9c67ca2372a128a3e485af8d8cbf7b9ce9f3d7228c6e29dba3428648b286db97942c99f723ca14ca2eef4167cbad14ad2b5372e4f7e5afa50a864a34dd83752a4dca34a54273346de8eff1e25136fc3ad2914a84ba9211a8512ef2329e39b7ba85349ed297a7d78ee146973ae316286b497df1c9a57ae506332ea3a0de64c922c634d92365ea069a278d224c9c94f94c6a573334ead3b469b29c84655af6bb438d4a09f85d5a9da5c99af246a3412b4c0d54f0725f1f16921235e224bb5db4e427ebad35f4c9b163bbd6875eb8274cd89f35eb923251969e84b4fd68dc4d7b5ee2aa0ce5c1405194d25cb4958f9e24c2d68bd6a50151f745a1474fa73bdb29eb2a3590a2a99cc9e74448f47d459b14553236844ed190b508966444dc1e9f1376aa459d9329015132aa522bda76da952965e72b34699ae5c916d45b7dd5324ef14b25c9376edd2a24db7e9432f04f26eeb2e535e5125d4ebb9754a92f9786f9376eb41e4568a2ea46d4123cab5bb978892a46fe0bb9466b26a2f95245c90be1825eb6bad4a0409cfa1277479b2e84a9fbbbba9513905a6285c5b452313971a3d32595c7712663079bdec4b8c34338e41ea568a
  | 17 => 0x8cd8a5a2cbb24c3068b348458a145c7954a6591a22af18ac880d13193265091cc90f147c9ad1a4468f3e3d3b5149d33494309a1a5886094c857df3b2a4a31297862d69675136d149727b990be6844a7123c7ceeb8b725729b620d624f9d1aac662bea45891e3f9b7d7acdeb3485b8acb7ee7716c6f6d92754e5c6d458acd1b6d465c8beb97813e640699ddc75254e65b1034cbba95dbbc2f1567baf912b8b25dc11a4ec265f6ebc5ba4ce292f6e5e7228f199da649d7bbb6dcbb714c95711cebf33a76b9ae64e8dc7a996e9a66eebc4ca66f524ded630c9f34a53a42a9449112a4ac940d50a94e5d7b2c181325332e8c98c492a0474234b4f972cb64c8946bb7aa65997395d957b8a58dc65dd4e64ba9917b1f54c2ae291ecbaa6bb324cba57d28f1e5530c1ebeec9a17e7352656ef51624bc695324e0c7d26499533a5f629b1d1a14316f98be48a46659629d523195f1a354bdba546ebc0a6da18e7529d77aca8c657eba350cdef18efeb1e2dca322c9054248e37397466468d978c8e5d8a4691af2f2a752353e52396e51c6e5fb9207a65fc65d3477d9afa7264a1934efcbb92764bebd7060bf7fad2cdbb1dea53bacaeb26897bfba4f5ea6d8f5979aa5cf09baf693d73629628f8bc9cb3719d9afdcba505dcc081065471baf0c5e304beacf7f4ea9ba5ceb9b84a737b7a915bf5e0e1d3ba65a66e0fbc36f1ab97af5c5e771e5268da91142d30a6a255a1185178f28bd90a6a491cb3a993292ac9acca919bd14281cdc8d22e9b24d0a6b1ac9892b8956a36ecdb94ebde5738ca17e6978e6549433054cb3a44c9654670724944b733a74bcdd4da566828c82acd24e8db9a2612a2464984a576cd3a61346324538d936cbc52648a1a5cd20dd8b1602a6ef0f367478abc31a9a572b80d14907cedc2451146bc48b64b78f53ae50091e4dcb26a337133f825ca4d2e549c9b36caa1c5311188d4a097e251ba1c6fd2df2662693325ed4c4c534433aef052824f4995264ecd92ef5
  | 18 => 0x615952a60b1e98fa1b9b328a1a51a294c4c925488c65d5236e5356852a61f7cec81a2c48cd62723122d726b12c44912a24b8a22c858f1e2d1a3374c51542c8d29188cd77e03058a624ef701e2860b4a2d2324685189b98c6136aa1af6ea293935e8cab3568c891225f1d4c553271bf411a8645d253e72d31966bfb7518e47ee5230a3456c84914c44523479469d4e5232fc88f29d24987f3a52451f147450f342c48b22257a346d1a89168c48b26853891e814b76aa468c2244e897350bafb9bb9b712acd1dbf8e80d1250f891e7c58d422b150123c6a3439478c2e2c7941790bdd46346094a317a114b664b16284941ae4cee23945316484f9452819266a2528f52a4f8b91748a964bc513923eff31264ca51a5c9ada526723c5c18b5ea290175ad0d6be02ca151e3cd271e291b44e8ca2992349354b83c72182868b26955b21e34d8bc66c4b23a9902b42331653a8d33443477893a8c491438cd3516749315b75a9f2431aa318a191362292b4194067312d06154a28bad469d3a9464c4b512292121770ff057d45af1adc613e7405094653a922682f91128159b125f58d2e5090b5234620145d21556327339d2f05f125d929b8c85ab126d09748576cce6c90f4c7cd2b12ec96a94081a35124499b19325971254d8917cf766bdc68c9654759172d39dea54a65fa7df8cc4c9b9c8a5389b26b9714cefde951c9471ca28989345ab559d697f1c8e3472f5997bad0cd23170909da70e3275ca9d8f2504ed17cb
  | 19 => 0x144bc5271b9eb96537435296ee22d4a08c4e462b8d50a0c77eff7bf471a64f2675d4e871dce977334328d353283657529706b7eae5aad1281946edd448b186efd337ae60a267da2d226530c146d0dc3e990a062be46fe3d65ee96de763bb7db8c6b5248a4fb3063c1786484e5f7cbd976751b9c248d2486e8ca6e69f7e51b6f5934a4ec91b37de8d2f2d31f4b66232bf8e6e1229cc4dc932665d904be17efca4d2312040bf9a1428e760a949a32d7d262553befb443535ebe8248f1cb8dbcadfc50514e3e86fe1d105364375f4a9b87afb8814a71aa6e205ec940fb8c46dc6e8da5128b46e5e6e4d2f423c49232278274e29be48c28919bbd46894a4c5093481a9f4188689cb4712d532f14b43971ca9d8cbaf4f72f9ae432fc962512a76993ad19349cc6eb76446911af6eef4d7a65f21af1daa69a9ca9d3274d724c9a32b5b98dd72ab525d4af4fc0615952a60b1e98fa1b9b328a1a51a294c4c925488c65d5236e5356852a61f7cec81a2c48cd62723122d726b12c44912a24b8a22c859112bd1a368d448b4624593434ae9243d091724d385393b29f06b3a4486f8a577c9b28b5dd524c8b8c52325f26376d730d6be02ca151e3cd271e291b44e8ca2992349354b83c72182868b26955b21e34d8bc66c4b7657c68bbe33892c62462d1b2310c229d19290d31dde099948bf765c6a2d1971148058da25735194246e293c0d244e4b00c284ca8a18253df3a68c8b22cda954884a3241d7b70dd8948a65bba6ca8bda891a257b252d5a54ccc94c6ded64eb5649477944a50f4635ae6a9478271ecae5cc1224722a55aeb944906ea93a64e954a85363ba55fe0d53ccdd293926933650e7b59764f7b94a90569a9a2be5caef7ee529922fdfe11b8a12bb04a12f1a4356323673dd42f5d40d1224465c48bcd8f26092d05cc9d4e44add8a448e674539657706d933a97426294298d1b29d32cb94aa49e45f97bf2ce645f8c6929d052bb4afee17244ecdf506154a9853249b907350493b91ed5295b8310a0a7b9a936ab780ccad04f0cad13a11428513423328cb85f15cdaa10af
  | 20 => 0x1cea741a6f2a9424a3118c2cbad4a8148fa62e9092ac8a8c123d09b4a24891122979916297cb1e34594ca2cc9428489caa5458cb68d14d2cb8d421334ba8d1e29794954644ea32e951c7d35dcb98b2e528246b7dfbe648e1cef6b9383b5fc4a54a0bf7aece1fc254edbb334c9d76f4cdf45373bd46e65991af4a8d9652090dd426a08d7b59d4718d3483bf2cb9676b99b76dca38f151a3b88e3c4bd1c693b28a75e2f8e3959b90a46a6e5dbea454a934a454e37478f29cafe5a43dac693b72e5c98a51f469a59452d5046223ca20974b6df9d9664ccb8f365cb33ad2ebdee5cd7b8e9557d68f53a328f316accdc472efd2dd72a7018cd1a6edd549447d7649c71ae4ab9728f516a7589242488a6ebc78a6652846d74efa1231b5df2845899431b2ee4d8f28d722c514a1d91b56bb8951179b062be2448a6682653ebd635c3e4bc73eb194d2ea5dab968a518c57745296e9d30c1230911325d40aa57c49d2ea46216a9456ee424592166c62341237a9517c5a391cf6af146e55fdfcba9d253bacc9c8daaf8dc5b935e8d075bf3245fd7d7ac9e72636d9548a26e5d54a693ca648d72e5d0dd965cbbb8f375a0a65a999baf5cdbc31cb5ace5dea18305ccd990b46b1b05f914dbdf5346374bf7fae093cafd0c18e5e3ebbb79d2455bf3bd74623dc525b7a03591de68e5a6912e652a399063bca25df954f228952f35fa12c52643ce34a97d71f3ed297ca92375f4c72bbe5472794ea5bb848e0c91f697c2a176b21bd4e46d7eb9ddf837ddda8f0eb432f3187cde2223cb95ebc1bf2b83310f1250ac61e50bcac5dfa8f42505afe653c60a62c48c18685df2a3130a1988f992ea549a2e5ca1214945947280b9740dcb8b32b4a1572999331aa090d2a99932ba2450fc8255f3332f5e24c2c98f1fce5d342be55cc71a446974711752e635fcb53148da271a7286c4cb2a7d327629b1e0538eef0954d7a9efcba928d22770e14774a8d7139153c19348d29329952276ede8c94a4e8d4cacca734e93b0994972a8e3977e654c77a8f1a34e80f25c391b16957b4163c7954774aa94a490721e8328a36c47946ad59525aa3264172906c912665ea3ba3274ede546e1d75f6c7ac9a399c780b191b1f8d78f9ee989bad2a1510b99196fdd
  | 21 => 0x536edea4c8ddb6f79884f999333ac643424c6dd89bb79848a75e192437b8ddbede972ff2c66ee8b362ae9214d109b6fc52215080a21622e35d42829d097b84a3e74f58b5a4c58a34d050912299951a2ee8a125dcaf18ccbb9189bbf164485134c24d8c6addcf7e34faee64d530f1ed4a49a78869b22316a617c1921a97d5d1becbbce64d4e894264e8b8c29a9412a45af477d1d2a927870982a65f8d77873182996bedba4d3d84d1f6a542eeebbcb5f125db2f5bd5195ca9da56f129f1b5ee7ceafa1c8ad3b9768eec933b8d94cef601bdb0655ebd92fb91b70f24ca375a6753c98d4f15e932e5c6a58daf6a373aab12758ab7268adc127d59d12a5bb45ee449a9dcc60a422e99f46d1054669e92464de372bbd52f52b7478c6ad06a3a58d795ed77a8936651a0c630a35c65d2a9dcc8bf5e234512428faa342bceb9c63ee2715bb7234275937168d31243d45a7c78da2b4bdc79142514b5537141a6f70d8db94288f5ec44dcb8dd08f13d8ab12fbbc76563dc971e24789b84449232d67509396fd3977da34292aa14652a4cc3f4d1d29d5264eeb229b969bb75d9938a8f33dd339b9b75e5918334eb8846245b9a474a3729caed1a5e5147c6f8e5478e4c12f06d5f735b2697b1cb53db69448906e699cbb4a6b25aaf653255ce43717192553d1932a9d3c7cb777efdf7751629192de81bb7a6a5329cb7efe2bb3b2b753bbb6b2a953e3292dbd0a34f1d1b92a8a9a7baf5eb9cc6994c8ca134c8c7af8dc468922a07a31854a5d1e2579246a728f163c68f2a24789525ca32128c6a94a2451a97b45094a35ca952275eda932f8d122cfb95a81cb95f335c8bf2b2e3a37ae8d2886565c49ca8c952787452e6466eb95a8fa97b66cbdc6850e02ca23289b2ec8d33373149e5626b432f765dafdec669094424e5c9cbd2552289e4d3e9425f5d72faeb424ae62ca9978fca35befdf26470e74264cf151049977e949a52baca98d47c9dd4d3af937d3af9d83749988c7f7c4a6348bb2656c
  | 22 => 0x539994eb7e7965632a75ae2d9886d45f76314c42b221427f2a13e36411ba9cf8a469aa5dc6e5937c5c2360e14e44c95257d3bf7e94ba8854e5c8d65c94f1af5fa1dc66c91939d21e68a094a513397353b0b19193c65f7295056d58a11a3c4a6db7c51729cf1dc4d5385f1e9ae49eaceef3bdbb6e0a94710cb98a8d0e69e43590539f0db494c8954ee5eef3060912be44ab91a827c77ef7693779ed91bd97647befb41a45349a77d3274ed2a4c529e45c93713505f79332471a323649a64990a54d1cd8c9a343763231a9b750929e620413901a4742ff597424e3222d01399c4991533a951d6e69ca991b62fd6cba6ba58cae31834535d732fdc9cddccce429048c42c4af4cdd0b4912faf08d2234cbea1223911b375b89c9af1624ea74ed31c641271f5a1c3af7a85c911a490932191b95debd4add6adda0d474b1af1b42ef51248ca3418ce946b8cbb9dcc8bf5e23451242d4d35d926fca9933a66971a46e929b1356a9a8e3912f6d295ce44be8de552a5964cadbc3adca29a5cc95cc59218bc5176a8108d977e94ecb8e8dce285cd0eb8b17296bc997b98c60a3f738e4bc3094ed92f84add4b99348a548a3e8c6b552a46c98dd68cba5d794a937e41742bd4efd927953a7c246ee5970701648fc9918b148a6d69d0954e449cb2fbf3972a64be98a453d82cab791324ecbbb8a912a8078c146d9152b82489de305a84875324d72235c8dd4494a3c050f483c4d3ba2878d41468f3e66d692677c8b25281a71ea578f573c704612b5a8b15b858a6a4c7ec184d6b5222d037937901725276c8bbcf9f3227d05cd9c17b1db1afe043769f0972efc6bb1afd01ec4bf0bd9785ee97e56d8db3a19411b970b84aecb489b131ebb18f21575ad1cb9a348262ce8a6b22a46a1b949a4d536d3e3ca70cbcd7af7bd78ca1a1979d2ed30d99974e44c933a36bbe4e4a1a932edd4d831482790d244dbaff3992a86b4ea72f6c9c32a04068546d93a5eec691237483d35d285fbd0c651bf13bd53e3bece6489132e6d284c79742d5a8a56dda356bc4909bebd8dd244cc991a5489b2624aa13aacb895bc05a5524501993c09b92830ef5b85ca29157cbdfbf3275ee2d48c9e0ac9b7dd971b7c7af737ecdc5146fbb1a14a96819a2c52a63265ace4b4d4194dddb8c24df1eeb9452a5b9bafb5d6d78ca4dc7bd3c52b2eeba872ee439a5c66adf8dccdaf2a6dd7f163
  | 23 => 0x32a12894eb8a5393947f9e0362774aa93ae7112d458b1b5376ca1bae3264689956265cc8e195c996951cb96848cafc7da648a52646e9075ca7bddfbe2c69a4de24e51dfe3d69ddea9a852999a4ded82936b992267793b24f58d7afd0e6250a75382e254e4c589487c4a51e497b5ea456a96a7c79368d520b6868927cd4b9f462487a84f1aa5294829f5923ca0b4a6d3f4a52a3669c3c91dccd56b7ca454b54d19a394eb634b42d256ca33a57140364c6952334e66446391f2f7659634aa7c1968df9832626971bbcb9d4f275d7465e29434d20b8c9c8c8d46ff8c62aeeee29d7971248bb94e44e8d14ad92034287895ec8794174a99dba2848ac77d0b74c9930914d18a4e6291a32e832ee1a3540b1ad050a99750a953ca4ab569a466e5d35d1bce6653cb8e6642e4724e8d765ceba6900f4d4655ccc9bacba1b99919d45beedaa68c95f2478ce14afca95731d0b94ae6be08769428d75b59c4e35db97b1a85f7ae5ec7d79dcb84d295b8993275f71af192a479d2ed53a3a69e74aa32e754dc4cdb7d7d4a64992a4e44ec53b240910359573aa1283654abf8a5b590ca5c6c1b3170e644bb5ddd76cbeb26e74d99a8e6409bbf464915b26376ef7e844614bf2654c426d1cc9995a485352eccdd32f5de3cf2df263104a91429c6cdc5227568138d12687b4978e451932c4cccd52875c74736c12857c9bc8f18a26659274e25263d9c655ec7414efcb77b463ea1aa6169ee1d51285efbb24894182b9ab14c8cb5184d411426759f62c68664d707b91e4ae0934847d0a67da954f728393b8f1dc2e5d23342bc799182939b1e9850fca53af118a1cb950d45ad3226e142bb248f186900dc44f1d312b50a14084ae040c5349a7aee26925cd8b4cccaaf147c69adcb4a9bb9b8c91c18af95288ea6dca4b9f0ca8cd8b52c448f16c45ab6883727226dba362a2fa84a549b1172d7a1562ca0b244baa0ed22475a72baf4734634ba7910dde333a6296865d09582ee0debfbccc14a851e5df62f5fcf5dd95d1cdda1bee24c174aafc5919506f7ceb3ea914135b4b01d14d51af18744a7182851514a4e9b
  | 24 => 0xa120ae235e18a7914b6ec26d44caa6a14a3957b7e49132992432236e4329ccca74534c8d96e6f94871742630a21957e44ae1b24c98dbaf518d92f488db2648937a5491eb64c88dc7772a93096695b655196e654697b71f372ce55ced46772e79a3539576712957ae4ea7c35a86fda995668d04a66a4ab9ebb36d0a582a78c17ca35a97a55c3e5e353bbc4ac9a34a463a1dd6925aa64d2de8494bcbbf8775e9ba9292d7791404b721249a35c64347dca526846c7e14b25f1b88d2b278ef953afd0d91ae335f1bb50e54f248d79a5952a4eff8cacf6e5492190bc63d7e0ef32353e4a57e5bf4f262edb0da5a9c7bd2bdd2548c8e76c8e5929e5c7c97ce91829cb8c359a099c3348cdca50d18be9b3eb3256546994b38ce734bef82ecbc8672ccd6c9cb9c1ce9c9923ce9714e520adc55464c124699931a3711a8159b2e756b93430895c549ba84ee72a872cc9121e997921ebf64cbace9c62594499522cedc274d7c9e63598bcace8a34e7d335c59a5d4a5e1bf5e1e3a636b49935e322363978e5c997e295e1b2d0505f270194284e934248b8d1a2d32f24e7226a59765f1a992397388ca5529a5df6e250173227294eae6e25649920b1796e175a339624a87289de8520f42e75ecc9539215e354156432e1b664b20ca62c69b5aad00c226ca0f6572f66537c594c824b9a677054b4c50ca82e2c9a4646460c3635cb218dd2738dc38702e85246dea6f21e0815ee149d7ab438ca275a28d33906508d149849a5236309e69c51b50dd41b13b90dc1e2540d1ac4d929d4ee123e3da952aa4ea95e7479fb83c61d50279ad4625a89438c5649db07ddca65aa1243d25c3fd4535c6d16ab527ce8d3bd4eeb128058f464efe2277f18a463590c569ca2f244c7b7346d3d318539dc6b2858f64251eedc6c4b240d31a3cbb35afd7889eb28a578b291936dbbd4a521a2c495163c56ee6dd0cae3af2e54255aaf732a937974bacccdde4ccb94a6504124bdc955374e93c078b3a25c94ca3f80b4a3100d1fd4a4a9436fa03e9939a26c5062ca8460f42d460fd79478ce170e8c5e77a89288716512e51c9332f9dc9931354977dcca9352a75a12b64abe25bcaa0de6374388a37e773a37a177762f1838e06eb65c6ca91c8f991b34a67266271e9ea20914656dd72900fdd32e6cdb74927408094b8d9694b51513cc5a5d4a79332e8a329e673e189c92dd4aa1918691c897c46ad4f2e4f0e77d3cc12d17cbc1ce66b988ca6394c5a8c4e29a29e746ff66fc1af0d7d9be09d46773a78f00940bda35c71b073e06d3205aa5be637b50c6ccca363c4293e3c0d596369cd3e3e7e3b5c
  | 25 => 0xf2244d131a4cf893284d5f482dc8a6a305b41695a9f188781d12e450946831997228a5ce02f723724865cbe249232484912e224d9246d0a146ab6e8b2850ea340747b72a991b752292192a3538ddb199a852914151f924285ab4a952881bad2a552b136dca9724dd02997baf4612d5a291626651bfcb1afc91a42f56e7b4c91e3add8dd65f2e5790afed1b1c9dd7a4eb9d8f2f01692e0d5e307b31e31073e2506b748a6e5c1897989a3d45ab4e5c58f172e45f46345481255bf591785a632ca84be37cdb54a951957229bde9d7051714a56e3512a4f693ba7325fce9cbcb8e349efbc535933230c6f41a8c506e351c4246288d1b349c9bb1cb99428934ce77538d7b5dca0e50a0e74c9af4395ce6c4ddced938f915471b6e248dd0a81264acaa37f5c8a74fbe56e984944c7db8a25b931f1a7451d6a80533ecd15dc1938535e04ccb4566aece93c458cdb4254997c282b323195056e7ba3248e726689e949414735f914f9aff17c50f72ad972ebbaa70931b924152a4f5e58f64e965dcc995e2874e1930709d2e4d2d7e0ecb9d448a78de242f531a9e3ed2e5d18dc589f187ca48d98090d952326ca68647091b63748d264b36653066c8490ca914e52ff0bcba9e8a6548a3247a3688efcbbc3daa96a98d13c631291992f8f33481bb91e85adf3a7c48f6aa478fa74f72b522c6a6229dcdc6a284eb2e490e329972951294c8b5691a9357c04dc72a3819e0907a8663d99a66306f167975a066a108f40cae3226c8d656e7cfa5962f8a11a2461bde8291b485e8601248a5fc0e57c8c54fc5c24a54cc96832cbeb2eeddea839dee682f5c1a6d5942850617ea6baa96248a1599cf6d4e52e9f642ad0c6a43c48cbb90609538f7531a3f7f092494a61824aa54e98ba9e2a38a43a8d6ada7952b567c478914ad8b219d878ae3e240b1474a994d7cb9d2e8d29f5bb068b5ac453532be350d8be5ee1834ca52ad4d0a99897cbf12da2390ca449a4546af958336dd894ed1a12f070d93a5d0bd4100f5f2e32992497c6971b2f59d43ac6487eec8b93b03362c59e693194f093d28195f528b31e758dca543253ebce323169a339ba5daaf18c8b8aa1b86951e2509556c87894a346757254a893f216e562847975ec7291ca2479550298d019185af5225239e39300b40e4613124a74ac771029a7b9ae3dc7c6e3489d26b16b52a9406cab7cd8a4d34943354ba354a4528275ca78b69b326505ccdce765
  | 26 => 0x1e8318f1825435483d1a4e7708a8509940aa34c48a1a2c50fe770bb3be6d4a33f70d28283058a4c6c49b1450609a234c8b2bd7af01484cab14a78a4e2d59ec66993e3c7c3197c695029669f7263434d0d42ae75c725d48a12caedf4c9c56b184f62034d4666e2d46334652f48d8d500ce699a2d1454f951a446323a4f06fd674d1132768cc162901f403c5f2d8344a94630cb2502868ba14848a4cc53212655325484640cc78caa3b971ca8122c609405e662b9268ef90ca45ef18b7642a5e6628d2656eb85479291c36a0ebd659926964604b339f0bb1a4c8738cc8fbfae5e5c9729d4e3268f7eed52c8c17234a4147139cb27909e7896b1626634b2e2caa3286998d492c7b11b2d30b46c850d2e6a86416a468f3f7c6922aa46943234a26edc0d1f657c50f4026892e6c518f912fb5c1a912b2188f98dcad1a784e694a9479328c12550204054529e6b72e5c5dcba014b72a556654f3685099f5e5798ce032448a92ea669dc8e9747b11ee2e8cad11854625cb4d0b9324918debc50281ad4ea52e4d0b9c78fa941a758f2dc44cec46cd1ee5aa4670e77723512de5dc1244d19d8cd98c66572c6df74ca362752b291b993540bd7c819b94b2ea2ae993b2dad1e03118f16bd5ab5b72faf1bb8d896a4868f1f7c89d4853a6c97b28ef2a85321243d90f9740d8d5e5131552554a62ea5ce0bfb91f8a14c8af368cb89438d0a3246500f68538656851c975e3501f28ada1d41d5275cb708f0363d4dde319a97483464b32cb19f4ad48a81a272b9cb9468a28d10155e48a46c664fecc6b57f57274d9a6e26ff041c18dfe08d25db86e864f02d2b71475a5d224b2ad1aac62b143692768e4e943f47837132dcb45634fb25645997657143326e542425b048a246500f24997f2dca078f3bac66e6e7ca094a288cc8c957af563d5a51a553a42fb86a04194521492f71556d4eab5a315893e74ce2a9aef772a546ece54ee48e72e4afd746f0f97ae648362a34899cbb46a7db2f7e5b8d8ab9728112a2cd1a2993a946a28d1d12b589d338aa54f12049d2a291f83299a3142e5bee3a6c4953ee44942a849a7264f8a61228ea518cd05f1e75c8a1e92e49eac4f921532f7114b5232465106de6569631464a6d57c39f625510124f8ee70e024ad4bddb995df7f9b24c7e970a79a966d7da650c5d77753a74ab312ccd4be3b6375dcad5f52e9325d91d45a43f27197ea955a1c694e956a82e494d1b8dea7ae57396d689d9857666322c627e2bca0c2ad2532425377251725d3ed46871289ae48bdb2e5ea5cb85c91ae8e3
  | 27 => 0x1285332197d1df5ecca1d4c468a5247539a2ad46353a2593999c9039bf2e88b1a4dbdf229c7dc934898b137e86b6be252f98bf5cba1c77132f337efa192550a372feea146feca1d395fc1190a1bb8e88d17324c61aca6498d2f5cac4865538d890a1bbd2ec9934d0d0e9b07cc972afe226965c98c6d2cb4ca52c628364d4d665321e3193498d4e550bf7a8261a32a50e0d6553ccd77498db26483e304a940c8689123125f1231227249f7205ead59a66b450a1e2469a124868a66befa9184859f122949a1a2538c16272f026bccc8a3ba664db732eb994a3319746711911a54beb2704c91d5cb791727317372f528d3aa6091324e44c7d0eccb1b24b919afab4926e1372c68a76f225dccd436a77280939282664b91525244126950684852d124923266d64cca37daa09d910b2252a8ce6b22335911bb48bd46a4991433468db6fb24e5e5c8c51aa5fcb22378dddd2a01430db3e79798c2ea3b0f2e4d02d3650cee2ea280a1264613513b58c16494a6126d2b7c867875e949ca06b236606ae558a7229ca0e923a75e7afc5de37f2f18d189f8e1d7927a3df06d698a46ba99795d95272dd14c90124ee59ec91b87a08d8c697c7cc78c1a5c68b137ee4ee72b9ee128537014b468a4829b8b17c256cc7c078b12245113a285a1407d9173e6eed3e229b99c72b1d0a724d65c48130c402cd8b406928b425dcb472ccd27429149562bcfdf4ac590c3e284a7642929a14a49a4574aea34f893a847893091e51233db7d1a0c1aee28db3b88c12d4b8b1e3c60f1281975124d39b537c697166758db91b65c8dba84e1834a1246c457328344a4425c7ab12335cc12c949d983c48d272798b2674e9a3732fdc1e3674edc91415c44d32352256974ca079a1630d118d9119f4b4293262d51a0d7263706295aa040a0ca02ecd5f1177cf8f3e959a350259891e4d0232fc05719cc50313298aa99844aa9363260a126d4e0be286ad182928a922d8a82ecd09951cc4f1988e4a832cd5b13435971c62c6314c2940b3690d9b16df6192244e9716806b7e4290375fd4da91e24489279579f167d00fbee462372e448a4e292203a5cb8b484768aca9d6b3
  | 28 => 0xa953171e726e4ce09e650db254217331a37158b5d09db936fe946439bb7a84cb999978a346e4e8d9763498e675ce4a0d1a227c491519546ed77f9a96988ab36a6489d3ae489f3e5132b1225c9a6e9090c174498f32549f7c4a3be3c18afb1144ef8fc486fa45fd6a5f169451a348d913722c599264451b183c52519c489fd654891503729a187cf9936686e3d6252243a853a44a5578f2e3568d15ad58b152670c163d88f2a3c5171ab75ee2e85a1f252e4decbcea74995285095da5d197432e2ca28989919124ba17baa192cef46ef1b9b7a176365a5b7bc942c535e8d9396ca1c395498a24539397709684f16e6f89be4e6e6e8ccbcee5c9ca72ee9cc9492a383ad1ebc0c979850a266f2684ea5d13cc32ccbe39de286b99475f195ae35ccb3a49bc835a274cdefab5e50d8d42ad1a0244d31b1230799bf9500a1acc58d428e36e122a4dfe06cd2042316a1286549b414cdd4bbb9bdce0284a6465568c23b87ab1aa56a351b37251aac6b3144d59f563d3a69595323bb790a91b8cae4506670b91c7970149959f2a4949257708894a6e5ed1ac89b348310df537c9e68db50191e8f366a63289591b858c4085b9b188f80fddc0d5fa0750a0622d1a9188e673408490aeabcea727cd36e1ab5473cab48e52774aa7eee45b44a2daf113d48ebcad49932228a115031c944cafa66e372e78e7bd4cedf27befe5da5a76be25f697b5b9b6bb05718d7e36f8d9251a1ec9ad4e17e493e74f8f7952646c8c699d391ca8caa33a4eb93e2f8fbf4e9f5ddd59a5493b85f56959e3ea4889156810263224adc507c5b43624a26b86506372ac8b512485941490528685ee488d44aad34495934890bc9bbcc52427b3972e8c93a8e9491a34197653d7db8e44cdd0ded828a4a4926fde6828bce66865c8e2ada786545a51a9839c68d2e649db1a30b72ce8cbcb52a4cbe49946cbcb2ccd8a09205f337f29ccd04c9146a484dcf96e5e44593468d31532649ee142cea740644df3a344971a4da283228bb5ea357b9403f70f1225070e02579525b65e4d9992f3ef7f1929d7f2501e254caa32f7e09d2334ea3325b5f19a4b9cd8fa25b98f9eecbb3b74e4a1491363c9ab3e6890f4bcd075569462f2e247921228d2b6594c9b34e57a71e309921e85bb3
  | 29 => 0x123af564e5a11642d7e38dd32d14f268728ce6446cbe2646971b18bdcd28a4a1c9a32ddbbb545e752394d26677c92a47548304b1725258f625120acb97954d6a5caf9392ff7eae535de3232e2cd2b06542c9a0b464c5155f1a74815954e5bedd91a3e5c6e3182c90c1a3caa41e986e51b8069540d39e29c2f2a61ad09b34297834572f11a4895c9f523c7b44c84a0c8ccc4c6678af53343388b5adc68aea8179317c47d2c7d54a84f7eff0ebda72746351952e4e5af2e8c6a9467761724346892a9cb8c4c8ca8dbca0eaf2abcea32647749e74dcb94c28aa641469cbdd82ec89746fddea49a29bb464155256ea897d0d8def9a9394d9789d474a80a94e6546224ca71cd8f353c681ac8ea504c8e6265b2e7311cc954f24ccd2e40d5026f5f8dba6204866546c6571111a3c7a942851b9332e349a88d05fa79664a295374b8d76fedc7b46954dc31eee4909a6dd5297622937321a5654c3f1b752b97f2e3ed731d0e42f9f2a97a746dd2651a349aa6e9326e49498c5b1a91a7721b53b49c58f2c9c5732281850aad43b904bcd2784ba53b2b2637b6f5991a4dd9d7655395bf26b19b866695b1593297e646993ba5ccd1ba7390a06ab1a838194a7fadf2eb56f0329489d149659f24ac4b7224478b14ac4dfe464ea02e2c56be4531913f2fc6bcb7135d2976e26c71b1727249aa034319df4b2ef50cb2ef5c8d8e64b3e817b18ca6e37c87cfa08d30631949d58d2a4944bc52288ae8b648b6e29a8b73225c6f1aea6215225a43a35250f0e50348d27beb33c6e0ae31a60b952548d951a651c08d329bf4264c8c34bb2931b2f299890202edc5789998926408d4e5a49bb629532570bb199b9ef1a365a72b871d733964bfce44cbd99ba6e7bf15e69c3ba8925cde2c746472b8308f7a745260a9968d1cc30d11b8b4b8c46e5a49988cb8fcd7ee5247da353eb4450fd64675148a335f937316272bd4f21bae75fbdd7363d65768abe512af6848f9f6ec713366a64b342a6fcea630fce939452132cdcc8123c626402559f56bd91715ae9b3caa0e8cba2d0f2e570646952c58aeb4658942807dfbe6d923362c9b9149efdfe47e649e68dc9419887b912294a81a5f8af1a6496d91b85b3662f28d18dc892525e7095a24a132ec860ce29c50967ccf9346256b218d6f21c432f23c4990e3dd838a142e559a5a2c51a26997a749c4a12529d44b918b75f3a4b58d13746f01a76e0f684b2cba824692bb8d38c128508d143131a323c7a82ec988d1b4f28f1588c911e74894162b2c88d731a156cc914563c7a592444991e29289346cb8d2abdbaf643c89a26344adcb7f21d6875a9b146a47522297b3165d90a1e284b5426978c
  | 30 => 0xb89da5fc57b8deca9b15f698920d14d46a9cb52a48d7718a94ca535e1431075e7c64d4468ef548d3a98f698a577df7b9e694ca76695c28725e646293ae459fcb477b919b4a5c468054ec48f98c1624fa9a9775dd6f4e30a5ea140d3583a9128d0950dcc9314be74c8d6ae490a1faf5f516b65b74db2353dd794b9cdc2e0f3b8eeede1dcfa38c2899b6e3d3263481b95185335066b6ef8ef964668d7b35fbc9864ec86e750ef229eca67d1cb9720912d995a8a525135495b24dd3a35ce3a37dca95acbbe2edb90146988dc9a38ceabe0ac609a252f893e68a282829ab2163d295282928c63b92a042bd44a152d00b32cca0c1aa4cdf164c4a33a4ca122828bd126cd329e153b23127722d6a5292d6a53265a7d71cbc94f7ec7256965c7d869a9d7d326cb23346bb417de723d38ca743aa6eb2dcd4ed8302452a1326738850b977c79d3bbb2c8e65c939123caa41a9064bc45494cb9971201b7d7b1162500d5fb9ca640dd79318444934753597958265f993b646db337c695b2e4e8d2a95194a07a38d52ef28d2f8ecbd47b78bdbb1d0d7b64dedddfc63677336dbf8b14ccdae32149731e0b82d914c1e287016505a724348ab65b9b891aaf82b3a44a1f3b3a5f12a6d1de177588b1892f462497c46ba285895e84ba1125caa0129091995d65ceebcaa609c99328ddd99ceef8f1e2eb2f7121b7c48a23de363da56375e4a0a7790e6377eb2e4b5917b071bd239f59739ba52922528911a8cb6e509a9a9c059b512e550e26dbc96f7b8de9645934db27b4e9733963e74684be3aee499d1b2ddbed450b6a869d0ca310111a80add95c795d9327949c0c45953ac6450963059d417298c1696e254e9a8ecc5d712f978f06ec52e5e069c2427e02c7a41b4c98c6720c9b509e4f0a256648e5ce670bf4af506fcd0ef94d7a5fa5d7a52a7bb5f1d68d9522a928e5a78242fa1ce56be3c6811252252f9522546953aa5d99e2362bcd55a7e04d4a552e734bc571325a97caa0a45506c4c26ee2e5c49396731929a98ba91732390a134375ca72b8e0a7d4d2612810291a554b9ca44a2162a7126d98e65d3b2e5528d4bbc9189a8b5c58d0a4edb6678ddbb853e3ca3204377ad2c4d2626c7cb235a4c5226c055bc8a9194de4d27165
  | 31 => 0x1deece12e644cc6ca86ca0e685fa17254cedbfb511a6c4ab2e86492ed47b6fd9439cec54f16e297490b3a64937a8528489521bd38d2aec9e0d5aebdf1b9f2cb9714e403cbc8dac51a98d5384c328244beaa1aca98ddade652e348d78a554a37afce91c2e232f7384c91439466b3a495474e773403078a1435b8b1e28ab7e77e33712304d1143c6f14ca45203444a8f35e39e55e6539fd849363d7c478a508448b34d58f5e140a0c4e990a3a03448c5a2730d1229ad0928cd9f5a9dcee5a2cd0a2accb9146e53265a8519b4028aa1182b12d486932193471d03a3c60d1aa1321649b17642468287250615686d01424293b44d92e65a196e4ea196ef7dc83633eb4a8f3932e866c98aed3c12f051d9de84665c1a52e588d2432b498b18316a01aa178a32354975e29bcc4eb5ccc9371328c44452d4c6dab9506c5adcb7c61342ac4b51a7cb911a9f7461ae65f5a6305912a4902fe65f11a1adc99a1a8cba05044e95c5ae54a8c485a046d1c911455b8d132531a6b7e8d1e126e8fd6a539712a5c8cc742762c89f07096d64deead59c693ba77152a5ca3a09865e2e28ba9931af78da9a8dc95ce5174d2ef65f11aff6e92a34aa3787a3192eff4d7825469d1a3519596460c4345b9dd4316f405048f437c48d3498d35125d050ca6e88c1234792367d591482cfa3a1cd7a0146888a4c3cd8f3252ecbc6249212832fed942f28b12691df4a74634e0de9b76e9f18a4c354cabf2e5c9a9725f11a48ab31a48ab3cbb2fa0503f853e5daa4999946ee734af5d965c89a19c6f60998a626969f7f2bebdbd014e6762e5736a135971a14133b7498645399893a631aca7504081023bf229a766505659dbb646bf52e48bb96f608d3105cc78f1dce97632fe3c65136e80ad0e0cf9f5d9197f6df268d1b9ce364d92c58b134901a277376315dee6327daa77b8310f6ba8e74ac7725f0925662b53735d0d773b2ddb47b486f74d32e71b8b28c8eeb2e123862563c9b25e513b553818a7c7dd209bfdae53e1c25c6f1513ce97de4f448911d4a17b04e4d27165cc9368b3299bc8b932eafa11b270bb22551143d7c64d39a4cd7daa669d7632773ce3333283ad25f424c8a89a6091f23c54db8bc6cbe5d0211654cf042978214a991a89924cdf3a8e478a5187a7429cac6a37b949bb73ad42b7e463ca8ea60c5c6837469aff5cd72e60b8dd06bc1dccb7929b9e58d41c99409a4f8cb8a4f3931bb73c0499144dd6a65e5231753aa29a6bbb8923142d1951b724271fd47a06a48694c72868c2a9d48968850e25655c9f68505e312305ad1ace4f01a33126663fa19ba51a9d192730d5b71a5d932078d14304f0d82b7ec1424cf032b4ae2b83d4f024519a04e54bf6ed9a9f334a6f0f18a5073993a49394ae363b972e518d2e42795e1a123add4f5dd32e8d42829f3187c948972a50d41db70d41d6450bd8e9539343765
  | 32 => 0x70bea5189ea6534b97d520d16c97f0be8ca8fbc3c524472328c4995189284b85fe17d1ab5ebd31a35b594b6aa104ec7972f1952ca8d18cbae4cb8c5afcbd68e37397acb6bbb272c723a52a4514a027cbaf497468d4ea56f548d8f2dfec9dadfa9db253a3ca365911baee8d1b2e5a57b2501e3c78b697f20a408e3654a2d427cb8141b183c4b14152a7693325f19dda420c99488fbf8f11756dc9a75e46e656979ba5222c9333648d976fb72b43391012a62dbaf66b44af418a5d06e355b7ca2f231e1905b72e90ab29952fafc8be646348d8dfcb7849565caf6ecbb17f6ed7b8cc414681316ca6789c8ee9b8d32350367e760f196460bf4256e91311ceeb8efcb282c6d1d63f6295630fb5178d38f298d39918a4c8f12a59197256e716ad0df5668103314dd48b482996b6e2ca20bbbd48a12557ab6e8d5e46a315925bcd98f26346174a4d5ad6a3d6932a305246e305241eceeb452d69e55122e72e3b31d1d9457e4a3bd0d1b9707932e2862fb971025503100a5776ea3424c5143687a95be8d9196b8b7e54e99320628ccb750510335add0375ed461540bc962c6d13abb82896e4c3101ac91b1e4bf952319782570bf3a4c9a34f93499745b391746a849325e46229231db1af65c72a750912d1de8d464f6c92a9f7c97f61799af8f8952a9a39545212972b6c88d1bb50efc3850df2234b8d9b06e9524ccc937eef3c03d34ac13325ed9b49b9a5b79d0e57e5caf19b314ba7686cf0657ce951ae66672b66fb93a453e77d020647d263a66922091af62f5fc646e9193620532a366d9929f1d97faca9c364ca91928a962254ad1b27212c9906df245504b9d1a766a12a86cbbe2548242cdf79143229932324ac92b62fd6354b140be32940575dda7e24e39d2f8a9d7224d0d9431e4a2347d2327d43736b4a323e6dcee1aa4ea9b83375c2f7e56b904c614284bc23ca9169750b5928e09860c245c514e34360f12492141282e1528d4a2fea914f5eb94a757228a1ab86d4dc1a56e155fd7ae5423d40a3a5148b46dc48ced947972454a895e8dab7403531f477b35095436291ac4a15412235d99524c693cb24cdedd1a02bae35c9dddaa18d9a84a9ddc695417b072a1cae73ef2a765c1528f3ea74d0a2ec4a0ae2306f08d7c78a1650a265152409185d470cd4078916906b4248050c5a7ca521e34624c9184c6b95290a22a50f4c424c9fe6809d4194850d64c46f340c48a66e50ecb9dcf2e3d62c5093e28e8f4db658c12ace9d34286dfc71850b1424612122705f129ce9532c4e9d1294d93507caa74a80aa091e236540a771a4e350754ae592f1b339a03a55289253badf51e0de2f119297bbcc9a1467ca892e7c50bf04e35f26bcbb228507cc1f4c9a1f1e3994ea2c49216c8931263da39db739a74f7c8ad
  | 33 => 0x623060d23dc7df163540fa3469a61344a89d6545b4c6345621a2b86b2e68677158861f46dc953d634520c4307a03634db71adc6a06ed090f1e9930f6376eb9338ef37bb8fb0d69ba9b3326d88d68c8691508684ac43c623c5b314aa3bd9c9e6825ecf08e8519d31360963d4d06fce54ba0e76cbea8f148ebc2862be9b94b8c9e423929a5dcbe6888a6e8efc9cb7384be58d012ea810298ca54df438e32ba71a975513af971f48634c5cc89222e75b96baf1b1349b970d9478ee42ad1dfb825071dc8d6a612296993a34a0d478ca3324513753ebcaaf168c50f1a37aaf66d4a53eb978485f2ca89233afcb66acccadab45e3242c909142696327932f55722475325098cec50f8b3e548e2c67d035c691a254054fab168090fdc74adc408568d40b55b3a25efa197d6ff328557c6658c9092480f8d663522673266209082e72b8a65651475352a29a4d2a52bac8b8836a0b9c869d3499ae341b559b2571021a53af4edbd78a1997f275d79674ea14776c1aa3ab316ccd8f3a52f935e3559bcad0d132aad8a34dd8a0f243cd8c6874633125e8df36dd5935327aa75fb93e567d76b75228d0a5e806213280915d97aea662812091a90da01a299192ac8b9d6a97297ea85ab93e3548a24491ad2ec879d4e3318d4e247e34ae4ea72a306958c66711529cd8cef73a8d5ea460c1682fa83234d62e1b46de1e958a5129f1789082360a3b8535569f813123f1a5178f61f2ae54f39db86233fc78a13e34d19e1c128f4fc04b1bec77cb362a64ebfd869da0c9acc33d90e09723b2033268dfbe36f76bb43c5e932ae6bc92fbc8bfc890b698fc4b5138b9f33c2ef6d7424f0e78ba2f952e9949323b4b92bfbcb3a451e0cb2ca639946476f13a85f9342f0b511b1b5a74f2caedb108dcb26363a723372951b2eed9831465f7b762d9ba5d1e53375c91c8e8d69894dff176ecbeb265e4c98e37268ca4122b1a363725106340e54e5912a94cbe81cc6b8364ebca6ca39c71ba371fcf197723cac841d2e0b5f1b6d353228deca5c8a48d4e8c9cb7a4c64a2a350cb2a365966c5a0e03ef91185c551a190697bf7329518485b526294894080da450a5a1a19b068b2ed0a1d5a54a293e7d39fca5caa33626494c8bd950649890f6a759e5191b8123a50a232b839a4332060b9195695483d3ceca4d1e524c461a3a446a63e4868964a2837bf725a0
  | 34 => 0x37f5939b9ed93d6650489a85da32500b5e80baf9976571edc6946a644517c572ff1c774ac89084ad4ba57a6ca7ce648cb313dea13b749688d22f534378c27cf6d0ddbf5d334d59f49234b956654bf6c18d46ecbe17f4ed27ad097d366ccc349b2422456c22d7a975193115b972749a18faeb954bb48917efa99d454e29024614e1bee5ccb9ae0f2accddc56851924e309d3e5b899373cb5ee99e377025c0f91504451b922532657324092a4f2c96e9ae4bc428789152f10c12944a81e55cddda2c5255e29599dd75a9add98bc6ea4c9b95f753135b8d7972429a0d4228d70484906226e6f8b68b53217371ceebb77ab713d6eb94e654912ec8bf0367538d531a4f3e680d371269c8d52954b316ac6193a347f81f9538b6a3091d72653a446650d1e789cb714325c6ba847b2226ba9d726cda562d1ba340879af1874632125f8d1c1755a146dcaf3c6815a849bd7b72e5640a2e939d06e996a497ce439906a8c8a0dd329e6d054b2b8159b34314263e2d231154456248925ca96bcc8a1852e116436fecba45ccebbda6754a813cb9d83849bf965d2a5190d3971b652ebad4adda8dcd4ea8dcd493d78c6b9276d2e9d76eb5e25ca07224d1452513721a7d337425f2d3bd2a371f17e5d099736cc99cbaede68d326123d0cab93b12b2e4c88a149d06ce083629b881a2bcb7d78cc499aefe69148f14b52621f899a6254e725247e74e50de5f766d6674e0a4add73525e3e665a8b6adcd193a364dda3264c8a6a11df477f8e5bb4280f2abef53cd7e7496a8efb9ef9666bcb22548472a86c94c8bc8a39a45e9126ecb91325c864c92a84d2766240ce51d913236c3e74cc6a14e760912b8de95c54a8e5ba81340c4678e1d646ca1c94245b2795fe5c7229cb8bc49e47f6e4413294a2fe2975e27d420cb4aec89824529e57e47093969344194f8a488e4e2a1c90251e25429952789a509a4e22b8b2cc40529af67b3976a73a66ee343672c72a8cb971b137bc8f9d0dd424e691d590d6b1af4e5ee7add4237c66a91b16eb9ca5e51a86349c72a751a1d7acbbf265af14e6472cb1b84c1a51bc9cb1a8d0932f2b7b9995cb4f2b339eb99ad199dc54c15228b3912f1cbc732ef4912f162478b6a7eabc5468dd71c9a72230a53229cbbe64ca38dac7a324cc90c53bb86b1ed46b42788793464c90c6a90992163521f48a118918371f32a289b5298868f37cae8f2e3460f3aa13201346f914c8489124a058b1acd793248c88b46e5092da64b8d1b2b6622b93215958b976a343763c74b85f911b1f8a7246e2a18efc97248d4692e655ea74e62f9176e63dd4c51f2436446dd3a5df426d1d3932aa6697952a3417859fdfc04a316365cbc42cd33cbc32ed184c48b56309171b7f98b62ad48973db86b14505093684a956675214ed9051d12c5c9350952a83644494ec8358a3ed0615626b80c3e4851194304913448f99
  | 35 => 0x31f2d91b5e235ae9e2c75100ca97305ecd2a75fcb2934b5baf6e5cd53162d99a54b2e49a4ea523953a5c6fc923ae839417254bdf7daa8414d24b934f749a044cd31971cc6c72af73b92a75e48e7acaa3b78f0e340faf951af5192bcb9441ce349c72a45e733b2dfa485362d836426a0bd4dea3df1f199c680ad796374be249211933bb9e932e6d9dc235e991afc8a6345ce28a31dea97ea7672e7a76eab6f2f8d8e90a2e77ab464e4ea7148fbf3691a5dd9d7b5b2931af63a5caef8328d30da036849e469049dae6f46a2dd053a592872d630caf462d0145ed3c7040b5a34563d2397231a754e9f68c126900d6855c8c4eac509e04b81bbde0be3379548a506528964307a518e655357e396fbb71378bccf5dfbd8932b4f26654c522652a39462b417b5a3e080ea62940a50e32a94891c25d1938c7912431423343eea64aa096b6aa47971aa32dc14a08a53fba46b26292911e6493466c896ecad528bc65c8df2e81a264e2f812489795c1526e5c2e8c68d32dca4b91304a067971499d8ca327332f49dc325c8e73b5cebe2c7a0951b76d4376770e94a9df12de9a1994b7482a4a352bf7b5ccdd8d448297ee20a0a23124172f145126350e54ef5cbd7b2cce98f6a4488faafe1b2620913b6666a8d5b52bce678a7cef24e9e2f5fdb22651e14f0769d21bdecd8f28ae8d4aeee3c286ebfe14e5bd74bdebf7a56ba58a373f1731ce95c64b297ba449ed4e86fd695ba3166f1f52f332eb364c78c66a38135e2866ea6829f3a281aa52a2cca45ecc5f05ebd0a31830bab2add0ef3e4f5f7cd94526ba810e32b2c629368d494e32c9a1186491472552a0524bade33af1911ae518968b57b92e3c4951e81909409535348a12534a308eb968d0255a444c8a5704b53e69389122458c2650d093e2f85f3e8c59f18a140b6eae48d468cca45055c944875af02b249a13a2e851369048db880cb264906b716a449128a7937463ea4997c65b93f23350ccca8e4cdbb139d89ca0c5f2e31f372f052e52c6b995204b5951a971a056639a19a350a874dc6918f5caa3315b995b2848917784bdbc71ed232e450b9439638c30bcb9376f93152d3cb99232d1c8c65a9bec76c9a340ab991da74a8d2b6659cd75a7912e751991920d57332c614a1cf2d927651972a5e65f510e24752fe4c9b29f314339911f7100f1630b912a3d1ab3772521eb723263652a0b15b3a2d565c8af1e9849bdbb770a246849926a0b922a8d5b7
  | 36 => 0x4cb88466cd7cf364e333749e7b46338dbdcc899ae952e9b1091251a8e0c852620912fb0d5332348e53b8cae3ca3528d4a546c79774aba2991d64e64c6dbbbaf04152346a38b6ced94a34e99d78de1a557d4254c8b7b89b928c63c4f22296f8f6e9a85c365134e484a31723d46c616bce9d733918918ac78b73207891a9c92b484c5121e749711a2d3dd146538b2fc4c971abc594647db8928d5c95238326c142d00d1644d0f2a3768b1e8d312483088a422726c14807931ac8cc618293114c459df46ccd1f371848c64dc5a026e44a7165c697a23e8ab37438a18c2b2ec662991426357cbe2753b56a25aa71e4d371c02f8c91abd0891e2cb89bacd5a8e29d1a02e293b512cd3b33a9d38a2bb1ab35a5d3923a9c5295a9b9f372496a41a9848fcbc109218e478a4cbf9f0bc7492032c86dceac8e927264a8a2ab4cabe06893135c64cb3448be51434517423cb996630dab508109a138ba49e62949f4dd2629132a74951804b14f745a148bd053bc2f9921faf8d38cc8d2049271c81a907dc3e3d4e524c49f566c98ad148cf8a4e7c68c403d2326f7bc5c6ad5592405c5b3325cae522775ed50296932b2c9b518cf7e3dc5db8c2ebd433142f7354d4d3752e2d58b1a6687232e55a6258b10c4db53d072c88af1faefcaeb7e592692992dcb8f6c99db0d115e3dae356bcacc93e24c89594cb94f44b9540e6fddbbd7919729c5201a290e340ccae5e78e50c165568ada24519691b26f728dca0373a36dc79b275bb4324cbbdb362a1199ddeb43246ebcf763c644995957631fa650495419469167d53195bcb2ef244f9a41f7f79fbfbc913529cc972a55ba3405c4b75067695c9929a15e3d4dd3b2e85fc4987a7bbb559742bd2d15ee504c994276cdb73b12a0a374beb93b5ca93b9d0c98d9c68dd68d0bc80cb9ddd63294990ba6bbcba993ee530f3e650653e64c94172e32551d7251dea76e562bef94147d7a832b478dc9c9a1566bd46fa58b9af326ca89431901f2fb54a74e4b6dd529c526432f93991257af412f666a3271356b8d06c8d3b1f6e32f170e5b28c691d9cc626986b9c7e2e77e635aa193b254c2f724cbcbd5433124893352cd9a1345d49296dfbcc9c92372eeca55cbb72776
  | 37 => 0x2e4cc7da4eccc511eca94f7174e87646a74f66ebb2b84ba92d7948d1a354c770ab25f32a6dec3eea69d9715464c9232437a35da0747996ea1263142d32134a0fa6123c5b9245d0b11e3c4a19626429722ce8f2bc890b32c849be048624418c50ff17399f1e3c9b5163fba15e3568c29d8f8a3424d653e4c8e59684a76273bb2d34507a952507a9487ca29223ca245e3c7b22834adf3230ad2cddb1f1ed8f2e3cd1a370a3b24658d4aeddbd7b6721e807b7e528d94274afc6a776f53c72bb6ca0850cebb80792efcc4ab5a2b9edc8d506dd77d063c7475d16b425f497ae7335e68d726b77972266cd0f6e824b7d929af3e3b47923e8675d50bd42fbc3108aed25a8d8dd4a0b1e9f7201429ba63e74a29c834ca632bf30f182849b143f2911e557a057bcddd6a8050a344afaf739aecba8a7c66bd329eccd27017685d94b997b65d3b49a78e59b94636bc7eba18a948a593674e14c63525dfa65edb9cb7b93236e8ddf350b880ccbe51b75e99b934b997a66e43325d1e3338eea3bbbb5ef7640c23d45ad4ead28c40246912464937186488f725c58a52294953f8e5731424599284478d1e468e0c05f1951694fa33fb918f5a68af324dd0094e75af31f2048c2424bb950306a5246b9892ac4b92194710f27887c8222498d6a356a5142ae53b9cdba05ebd7943a486251f2ae0a1a54d1a122d4f340690dc2abd47168d2f943374f8fa38ca8fbe34525912f5b4e42c48fe680999433b65f14b4e94127c927be34a6dbe4f2e573ac78de0a460f34adb8c3acb80937c798dd83448bc62468a4a49ba92e7c51a499310a4c647a0683d00a5f70fafb8a4da81e492315224fd4d71849d1464e94325c68c146478932d133242818a9ed9322649729e4e78b15214348953aa1b8b3a9ef8b22a4797be479eb5e6f9a86e7d4921998be31e817af90d45af1e276a8723c4b1a05e67142459a8646c8975e25989244492fea904a0d6dc5a74e9d1dfdaccbaf2a3c626e32e8e29d2284e97c31974d1b1ca1a4a44ba37a44c414726c1a65020257d1924d1a45e957ee294d42a35e2a535e8dd28f3e733912258ee731a689722f7f06ee22491f346c9955024cb41accbf3417848c223cd11282942b1a34a744824ab3563c6091e31a8b1e34699682e349bb4f88d12d56b9324478d1f96365a25711752bda353e25a34482f25e18246a0
  | 38 => 0x7d04b992a75fc864d2395de848a04cb8d991a573c17baf0a34e450a942a1b9226e27bf228f6e3bb026d97254ce58c895412ef4ad82c50b462a65332878e0c09d48a8d332925e9934edc8db8d3e5374c2ec781b4c5e451a3539f28dcb8c69747ac6c7c68f2a1c75cca58104ba34256d97b0914951b6d0be90a20959a64b50293cade9d453e122570c7729d3c6d25788db734695bb751927464ea1935b78d27bd2933a7469d47651bf4b7ec3a357d0e13a749e788ba767cb7a81b2ba62e9449712e34daf5fd9bce532e829b84cc95911a66c91ca335538f61752a6548a5994a96f26374a5dc6a01a3c6d11e31024972062fd6a06894a3d06366686a81e9968a4c249663b8cba61a7545012a370914659942e68d1adc68c9ae6bc59542b55d38d8ef9128a4a336a517e59830973a1da4f2293295d937b5b157af1a4932665f52857e393b796596d6a63414684b9d47ae4be28aa446857b16f3a62040d7be095e08f0a32a32043baf1249325df158bc11e952646a3b35d4e1d774640cd6b7957e375e67d9ab24bc78d5f44be33344be328a489f97415eb56356a617988e328359923ed47dc56a376b5a3538b1a3c4ddb89d30f243f1a8144900d1634d2b264ee94406b1a85f4d26ec4b579a3230ae2c5c7952e3adc8a3a75ab4465d927958f98f3f2500c32bd31a346869242d0a0fc84c58916a469a46b50df174b83465c50244144b8a42977dec9947a0657d5cba54f153f176ec96f89bb5bae664ea9190d38d7e8e4b8bcb944d224d393206b46fba9d0f12e953f11ae14692b6d0c9c058ce62e4a5c64fa9972df1f38c95cd12acb8e5572236b183d30c1abee2618359761a31c89151848a4a305295bc670c1e284892abdbcbc1ad052923cad3e2d45f31248e8b2e74a0fd89c59a2e5ce8c14284ece17f189226998d263f2e6c69bac6a3c2f9f183f80a9327829e6804942a68d8d5a5f6352e24bf1bd825892eb458b66b4cdc249a9dd49c786d4aa4cb2a31b6e28d78a1dbb27853baa710d33c255c958e5e3c181ba8dc5d272db7236ca5486a8a9c65f1bd1b8af52928cab93a32634524a0a5487d25f236f1a0858a9c5ac48b5ea5ce5cbdeee25b385cb284780a146530b144851d682858d1a98da63268d24342e8245a3efd15e8e65dbf4f78a6f2284c409ef37a13a470e631013679855ccb1a66fa57bbdcdb2098dbf7b2e2bb2766c919284b9d26f4b3635a50dfb6f94423052091463658d232d3d92b66da0ac4afbb1a4f7ef339f5dc650e0934c7f5bbdefec4c357f7dca6a609d27bcb42499a124a542892825d2eac6777ee66e959dddbafc94efa1a2345349c9f1dd934b2f6
  | 39 => 0xa38c9915370da64c3f7a8c680926b8de44ac02449b17507e2ca348b763b849a2a6c4c9de24d26a25758916bfa8c56a06091830528148089312909146e5c5266424a0a28e4a0f148e32f4fb0a62dd26ec6a9cb1ee272e352dd38a53a3dfbce971a5c9ef3af8f23214913668da41ea798fe12fa91524d68d913244b48a4a261e87115923d0211b8f88d1e3c7b51e8131168253261e84699e06f1b51329a294a311951a34d8d5e99972b849bf1b84598d512c7b33aa4a74cbb25cb179b97829972e3977100d3370520159b8efbf24aafbd2a8a8cd8f9b769c3911292a334c72a64995cb0752a55446bbbb7f23a5244eb9276626aa6eef9d2e35da3b6554a38e753a92fae33e5460a1abf5cb5eca666cd9ae71db22f53a14e5954d2e8c6ead24546ebc7c8d92efa364bf6e491239c9e597666d9724f2c0c97f1e74e451a7e38493a317a89451429cbde9c9e52faebecdf9dddc4529795cef721e94dcb9126565668f2654323273677f848945e452bd2f9f3bf9288d6782ede97bbbe58d3a452c1892a535268cbeb5286524df8addc4478da0ad417a6dd05ced4a4ee8cd7349a58f649a31a4cb3b428f7a32fb54e24e348c147c5c24e6e3752319dd8d264606b4e65c93271f29d7068cc78868c685d30c3268add51906155244ab5322d1e3dd8859b1234789ea8c8b92a8c6b91a551abd682f77eea59f2bf97ae5e88e5ca9147b529d976c8e72b58b36313266e6c5d0a1c45b322de35fc48e44a913bbd1b832348e730bc650b6e97c65569568e49a649cdba434a48912b39aab1ea1013ba686f2c669699c9af8af64c68b326b645d26bcfebd6bd9342628aadbbc275f124da5fecd099b5e86e202bafc5f4abdba15e85adfeb8dceed74718b6ac8a923630917437b2b32a81a1b4cad89b24244a046dc60a22b463246d5ca8dd7e4f7a9d718bc5dd91a6adc7af3b18d374e9ce979175b952e699a6ef24fa425dd26eea8068d57cb7262e5100fbbd54942ea48e5c4a569f1fd479d7287173c89d89432546601ac7895673a975c44d0156699ca632c46ab2fc8fdf1b7efa74c4a9c63681234c094995686539a426cf891234fdf4a344b115c89e26e3da8b4c6592d6ab49ad35b8ab52865baf1268c9b2482e8fca5c6a5147f8b7c78388d2a6460d18d47a1ea86e65125569d2b9599a6a345111e5140c146b8151e9469f17df58d1f787cb4a55c956855cf3364850bc0906c849cb8a7486d7f2c46b7b464e5394172265e523e59a1449048c793654672799225ca88a13db70b126491d3485bf129b236fea50609a9db246a3473636fda4b78d2548c912f21f
  | 40 => 0x24dd4f429e29772a75b9e25996396fefe5778496435a49cbc6a542bdaece148d9ecf12b16fbb2f9f319ba972bd2aff7903491116a53a62e7c6194c6e34b1e2cfb94d729f2bc345091e98ba922324629224611268cfee4e99b8a4f7e4895a5f58d122a4cb125cf95463100c322f76e122c5212e2c55117d448a423189d1a5f2df16a0a7046bc6933f7271964e75926b1ae65a9c39dec69db923e31992409f9e5ba847b18cdef4eb8d31cb689f70a4f2cf89b85f18d4024c991280a091e530481828a1b4d7b2dd27aef62489909ba5244a83a9c4c69c4450a56bcb991ea45135684baf57397c6e38e64eef531ee5e319eec727acb16745a42aac60a6aac94ac172f541f2b250df837e5a3477c9bd96811407d3d0dd33b51a123b75a57a646a32e4f29d52451dfccce42a4aef5bf264a6994680f97524afc09a8d068525ccc57a477df1b20b2a4b950d77f665a68494c9d7d3a7152d7a6edc5a14a044912bdc7af042d500d27215ebd7cce9526a4793e045aab404ce956e81309528e9a62e693f542998a7e1306d1d9c4d5cea506241454fa14c364736a8530d1894514182990918845eb364daecc47da1d1a514196fbe3284a4759abbc0cb91a4711f34d772164805a91648a1116806b7538e9cadf8e492a7258a71b9528d6f73ae290dcfabc14138b16677ee4e67a4ae15236f56b64c6ca29aa69746627c719a17e5c3760cbd71e0bf25cb7638d39b6f3a67493ba35edc8714b949d0e343cb33595e39eba7967622883aedcce66729cde450d932e4ae132fc891779d3a9775d39dc7bdfef4e5b991b286d5f2535fed449191aa69d0157122f51b0cdc192a88d991a4ee6919048bd72848a3889531f3aef09746e093a6a846f1255cb912636f414e846f12284ee42ef97ea9c6b31e2578c2a3c68b324c889682f9151245a9d42ad00b13b8692dc3289b65b859a222cab32bb87a74e9d3758d72e50dd4ee75b94536ed92068997c078a1a7c5b9242780b125735116553a640cdca1186463240911a0c14e8ab64d3c0d72515ca9d7284ba79a5dc95b6e64a9cf2ccbece45341395a551deef78db33494c3faeceb3376feac97de98bf194164e466a09d7c6a0cd350dfde56ba58f2c6bb9b6dcef26ed0a19365f
  | 41 => 0x1a1e2968a19cf0155a546a119c16b956ac7974d9098cd74399226ad00c2347c4924b531318aefe4e63d20f5a5f28fc8d399416556ee43c6f0a478d327643100abecd18f649d924182cfcac1b6e20a3caf998c9a4d1e31afe295dd9534783be0bede6298ccefc82e6c6cce52afca1f4635c912b2111e30c8f404d34bcbd6562992a674952724cc542548e39a9d43a753f4958f31364909a7d947a499142e62a58c6281e291ade2ad9941a54dab4abc612bac53893448d1b1e3c6236fb95a4268f8785eac933cd70611363d431629ee3341d648d6692e645e6d3894cdf1a7dc9168b64d15a1184863118307dfc094db4248cca71a991b46e31320f1c2eb51e515a5c05d6c8dc999141e9908a123ee196e3dc9916bf111532569b626d6996f898a1165cc8c2581c8abb798a65a8cf951a96ef22264f9f1f793261a247b7c1e1ba550d782d1e3d3216628fa6489285cde449341374cad24656a53b46f4ba7c529f46dd1cbe7950b753ae60c65238caa72cdc9ba9e853c52ee54d78ae4b32c72c9dfca55292c86b4cb538d4a8565dd9ca489d9726562df765f3e6337529d2775cc520db1403c5123a8ef973a2d0a6a179320345050a69af134509cfabe0d1ab714dc50c43529d1e9d9aa068ac88f524998b4080592489558a56850e2c43f060c4986756a6faa03e75353ec84c9d5a3c527c6848e35284a0da3d47b1623328c8c7d00c24d49914a7598cb9bc8a567756ce6f8d09d973245f12647e3bb7c5293aa518cbe30527a7cd4efe63ca1d3a75a8a1aaca5fc57450d685d7b18c9ee8d566c6ec9028c94137ce9534d32e41aa49331ec54921e3f8a11a3578a1a854171f76ff3237cd142e35092a17afb1283ca0a69d688a223eea9522af9418544ad69452662a3664a4099a464ccc9a32546e6b406531b286d20f299900b9c25cb456292706844f91186e8a340dc691186cd2fc7ae85e529fa4991b94e6bb2a4e2997bc6397b7221938f65f95e29ecc8deec997b75b43ea77df1a3c6a8914a852c7269c8a2577de909b75ec17a53591470484f7eecce5790eebd83964e37ee6056ca96cc09efee9196777952d051a8c995fef7fb722684ac9cb4aa4ab8825c9f197aef4c85337697d35f91c10a66fcc6332ee771726b7b12503c5235a24d12346d59132253214a6bac950e50b55b8db9b563062b6a5d90b3bd700fc970b8f62af8892435bd0724c6b143c06eb503530c257588a4ec4d24243060fbf8129b68493994e3532368dc62641e385d6a3ca0f2580bad91b9332283d32114247dc14dc520338856222a64ad36c452132df1314228599184a30aba26f0a4e9919f3ab52dde44549f1f78e9f4c3448f6f83c13223daf0223c4a142cc51f4c91250b9bc8926826e995a307ad4a746d3f146f1172a1ba397cf2a16ea75cc18ca471954e59b
  | 42 => 0x7065d58b76ac85096b7a662dc872dc439a75f8dde4cc992b963bf228cb96c9927bbb2550977ea6f368e9f61425946c5778a162c89a56b4a4de477ee8d95277f499729c6e74a65c9dd2ff091306124dbea4ca9c39a196ddba197224546edd0f195de9e5b973814a3cb171d88d1dfdf2e8f7479b76fe66dca3e17efdce17e37136e7723c5ba8265ea1cddbf9ae462ecfaf31aad3b7243c9096e357911bcfa3748ca32b34998e5e17dba32ac899248256afefb100a2adcdca952e654bf32354e3b0a35df2b2e4d92b6eca7c2e0da7df06628a6875f19a54a99446e2eb4694993de65eea91934a44d370977f7485ee59499c28d15c5baf4cbcd2929b98f5d1ed7ea5ee1ad4633ec90e5dd1a931c52646f9527764cb279a64f8bbc9bdb15ab34d25cceb8b9941e9e70b362c58f47924c8dc5ee0b2428673b828692e64d48bd9746a12e9ee17352670a16b4d8d343058ab97271718dd914e651ba325ad41a1e7c5946f1b8cb1e2c537482491242df06d91cea52db964a06881cd393cee5ce86537068acac8e9d529466247b7725caa032c8949a9210664c98637e789ccca4d1ca0933245cc4c863591b87a9f03c68919c6f9119c064b4c9f80c697c59f4e80cb29ca2f46366cab7144888fc5b8509249af0ae03d0722f8b98c12531892e54deee62770a3a7d01b298f970287c919526afb56f52fb56fca9cc8c99bb5e7be4ed93cd489352254eb92bad4bfaf5dcc67dab7462cfb96a85bf52a2c9c693de41715b794aa7c46f515d7adc9374bf56293735dc9da8b1630626418cda4266a466c4657cabfc5699942aa27ebb55b42ed651acd713091699020403dca3409a48b28451ad18c8fa01ab4cb7c98265ca57f948c57f766ef7c551ba9d2379d536f293cf049428ea5141724ccddcbbcae1332c9a1b5a27b9765e6bf9a7491f77650c577315323ee46a91a8eb95b38f84319948bd2a46b527d3628d712a56b1b849f120fc8a3ae850958a95cd6ae8dc19c46c6d7906cea9ce9194a2ae519722429903f6ebc7b7a5ea1bf9e69122648b9d6552e771351539665f267d5c98d2aa48913375c918e9154d92735c58a45ff1d4fa1edcba4c6a9b8ebbf276f0ddbaf71e9307951eafb7591e24754d8386f952b7ede9239eb562d1a64c5d22372cc51916cdaf7dbb7077dec98e4472cca797b179f978a5dde03063918d05ad18a6e49c42492f4ddb04be1c370a56c8d0b46985a7a37149b12d56eedd89b9f8d8aa46c54baddc49e58f
  | 43 => 0xeb2b2f528cf14999754f1c581ab1f19ae48cb22665993132697c65de4726960b92734bcb2b10964a71e5c48ef92e63c620167f98f166c88c288f2ed8d766718d432ded77fa976a505a4be6ca275faf80c3a3c69422249f6e13336ea32b5e69d9b1dcf148fcc41db34a64994dde1729ee91c6f9ae57fb21682d8b44f88be319db2d41e77ac6ba2cee2d628ec8ba6eef3183dbf51493a8b14446973a6c4a3689758f171879968d6e6316c9a92938af8b222d03416c9a0940d53152971a8a27c1bd0a9ce44a9170913c5506a86ec91c9e551229bbc656d14d53e3e65521feb236274f8254bee3290a69dfadc98af84edc444a3427d3a34228aa840509a54a80909e8c9a34637bc39d690689a4bc49165237a13e6dbdded958a326a492553af5c828d45922485be0db239d4a5b72c940d1039a7279dcb9d0ca6e0d159591d3aa528cc48f6ee4b9540659129352420cc9930c6fcf1399949a394126648b98990c6b2375f6adea4c6b8f9492837be5c14a9c9db279ad32ca9ceb92bad4bfaf5dcc67dab7462cfb96a85bf526d2e6f93de44b18e645cdfcb8ee73de975bb71c8972a72dc4fae572d72a4f5a4859329cdea46137e74bedc5ce5665d4f2bd4a54a8d9715c98a7972932e4cc122f15f26d324a95e385ed683250a5435cb8c3705ee7ce650a5e31df8d23071cbcbc54b93a9ccdb4baf0e5b065e409e675ed2654ebf764dd93d7b713ea544ceb41bb2ed8f776dc29aa45024a0c50dd1f3988dcf7a7439eeb82c6cb22986973f2254b1ad234ac9339d099af9d23a9d30f4299accbd487a76e449276e9b10a249e9afa527b73a83cef58d7459dc5ac51d9174ddde6307b7ea29275162888d2e74d8946d12eb1e2e30f32d1adcc62d935252715f16445a0682d9341281aa62a52fee24cae5fa921aa6e7210d4651a94a414f14aa94aeebe8e645442df9b46ad50b46ad50ca93290b5655374cb84c911c0de854e722548b8489e0a835437648e4f248a7970e32b6a3323f95ee65521fe5236274f8254bee2450a197a45c99cd6b191d57f52226a751281c8a4a6c4ee4174532262491f12255944a515924ad098b
  | 44 => 0x34619a43122f227c548537655f2e7c692e22d2501ea0e8b4983213282490dc7d78b95299997182cc8b8c253091850fb118e496f2590a12242f10c958318a18990a143c452d40877291aaf637729ae62dccae73c52105e28293cceb2a9d15320d95437a9f1a7b64c9ba997a78d76a50934f9cac52ae5dc6a6a66c52b67891cf5a647425e3d953c64e4a5ccae53a4f48dba526e74f264ed91295192b1e6dbd3237e3325ce4c5285da83d1abdd324d42e30a49bb8a95f50ad932734fb7399339ceedb2453e0d68ec2edf994dadf9a1c648bef1a4ee24dc909954c8caa5917eee2e17ba7052df81f6fc6321ca32a54e37da8d7232ec9a5288cba5307cba3b7ab7e7775eba988635a68714e9976832eb90ddd97278f1a49faf3c6846531ea716518ae546168e673a0de7378d7e35cc5b29d3dd8304936854d09d7f1a61e5da12244cca62465929bb7654b93725cb926d3b3c52f377bbc0fa04ed65483e813dc91236a6e69c693183d370d7d6e461a865648d82634912f2dd188d4cad9979c6c12a365c9449b7909a5d25e9fc75952dba01b93764a332e469268edc9dad5af486d91456a5250dc986a3bad1ba71e8fa93a6453755f275f593cee2f2b72f48c77ae3919b59ee34b53a642e5cb91ea6e21729fc4bbc9ee2172756f3242cca51635b973468bcb1634fad14d780916d449b34bf2a393752921829aee2e75bad5a8db8aed75a3799d2ecb1ee75e5991ae0c3a98623bc48ea54f3b5ce4dcf2e4a3325cb465d966a82e44be14235d229d35c4a689201a69a3468e64468d4255c409e5c6cae71b7a44dbcaeb4ea20c9c25eba5b2966a9c24621adef8d97767204a85078ca3694ed7233629232f63eb4e9de8d9b111438f1cc22515916f8b18f1b8d5a95094ee36275a3353c8d63c63048f3e9c9dfba2452d3a4c6174e2918f9395a9940ca8a446e4e8d653a9ab493ae1f7298ccec9cb10c22d794ce771435128131b5f4524a91329e536d255d9924512465531216a188f4e50a8a6927749b8d0aa653339c8b8453a641bfaf0a5d7052c7dc9a4ba84f94487d3a71a7507591228d2c77fa52ef765caf13af37a4bf320cd93149ca828df409b835128685cbb52fd3ba85053f1539709532e238db9026a7df3738de32cebf23875a32d05fd91a578988236eb82c6a9e3953cbd721bf4a7c264999d65de1630a9d3e54d111e2d2a6e3c119572a5b8b15ccaf0167c58c652e5dc1e4938d4e99bd3c5c10d41a3c68a24445242a9c689
  | 45 => 0x1baf4ae69d029cb1b21452c76e3a71a850b8bf8ce4fb498f42487a66f7af4e9286646915261f415304a358905c99b6427a7c66529c8d1a325c6fcb4c9ee151bb8c8a489460912dc8f7123059a72c526bc49048b16d711a4194ae540d72ad3434a0d1bd4ff536917b3dc8f75c1a7f98be675994dc5ee292e986b19630a09652dba01e9faca6ac91dfb9d7af54fc314a1b331c89d2a35fcb4f85fa94e55ee5b25731a66323a9ba75cc12e56e5a7d05ccd2711f3a35ce3eae53d0ef2f76f93725ceb9265f54cdd30d42df6f55f2cea032be5a6dec868d1e99b8d1a3d30d42dd30d42dd3266fba764912f9ca298a614c5bb6ed97c240f4dc376390a1370c99784b90a6f4691caa48c7d506697479ce971aa658d4da2741471e6dc9d323ec9d3a7e1ce8c8de9a5c6c5315944ddaef0937f148a797a92269a94a5393c48b98f28a6e9f8dcd9d6f6be530572cb258df93dd8f2b93255db89a5dfe0ca770ddcdca7984a4624ec7875c44f5e5c5b88a0732e5a0a57a4cbea811df9d96349b8347b74c3478d6e347ef64cafa6419bbdfb8313d3b88134be2986af969afc8dd986b71a3c6b7e7e3737c577c5ee92688c4726350723634a1abe3549326ed11430515912f351bc6860f122a5caa14705d5aa6ead52879a72424935332e471f1929518d40920d922354cd325f199b266bf17ef49a1db265db8ef63a1ca548c539b92565ca8a42af81b412e4c6937a965cb24ca522d13d3c428bb98c5644b67bfc46e9d7af59d82e9753ae37892d53e31edd0e6e9423499dc6e4a9486f0d4726949bfb716cda9e5a3917e42647be762dc5c6d491ae86e97193e04875321d6844b26ea11a16a85972a4451a146ddab9951a5786ebdaf69dc58a32f2a446b9229d4e13304c9591aa9914baf16674d4aed43ba8653baa916465caef71cf6cd239f09142727689dcc8a6d5add28dfbef2832a66b9438cae7be35ca59634ac7264df9c84966ba8daefba4b1e6edaf8c62f3af6518a0fb5937b5f3508daa1bd4bc6bdcd3b52c927a6543ae376dd4d9cc932e8281b2778d6f1a9739777c49992d3a84ea2fb2a8d28f8539634c5b8234e4d90a5dbf8a5b31e56546a52634cd74094b9390ca734525b2991b1f1c14694ee1cf85e9321b92565ca8a42af81b412e4c6937a965cb24ca522d13d3c428bb98c5644b67bfc46e9d7af59d82e9753ae37892d53e31edd0e6e9423499dc6e70162878ce5c630b1828cd49d7d43562c4ba6268449f4c7d2e29ddea49a742f28e77b15f162c7ab185d295cb1a75f565c49d36a46a4469508d2248b9442d5af146cf0399918ecb8d8389a3b32465c997039d79235e8d8a34a182d1c88d969e514c99f4df771e695227231b8b7176f2f14a1b4a765db531c6959a9edb9cf8c9
  | 46 => 0xcc3311a50a050b177532d2e5686f2f465e2683d1a35ec868d689b6dcca54ea123919abbd732eebe30aa41a853ee37714b932e520fa244e9d4a7459f525faab4a2a8651695b9b428f24b43885b15230921a1e31d0d690923a52a54eb98cdd1954e61b352e4c6953b0274f8d9395373c51b8a50d0bf7502b4146474e94b61140e4d9a64e54df4d53acee323329a048ff72e45b8f683d6971eb5029a52e4216fcee52944503936699395396eccc52d0eb9740eeed777775a9e18f1c770ccba7df2f6cd231c8ed3a5f01a5c58c3370ca740c68946bde71a469c674e7df2f6cca75e3992efde9c2c5df4a3cab4687d3f3153a4f1eec4ab4687d3dc3630c9126c71519cd636291929d19d258ed3e505a0bb227374e9a727189a4e5c65504b93c254853c65201b26453992e36cea54cb17342362d7c784a42a71c8e674a0aa19a5c8bf2285d95229d1e3d37a7995374ae38a9eec923aef479bacc97c636ea4df649e7cd992248d3a08d9b8f4472c792472a462bf468b74fc3addcdd654cca9f1cecca684ea7b946451188d3dd4f720a78f74ebb46a751e69053a11b01aecdd412c1e09124f7afc8a17c60c653aedd6edda729dbb98a1e2d2b9167cd37c8324b21255c99149459912a7153e045a6242b490c511b8319ce4ce450a1ba85776edd923c4b9227d0b4c6d329a1e94ab4c42f9b96f2c5dc2894d0b1fcc789425090d14a55b2145530b16d0695299a95eca3d18d637b2d190be9174c5e9752b8f8462a518f31a3c5b1a7950203a6f9a63480acb6898a8da7727126ae630f14377e4124523936c449b14c4a0cc5231234ca64c89553b73d78f16334bda6ba1aea53cd2246b95dfa328d4f1a3c94f5ceb9228e25397a0d52e65ce1a76449a2454b1b947add997ef6b73d5cc6d78a8ebb9c264aedc6f4a9080614912f9519147c50a3424604e9d948c94d4943ae5a4bd9de864624a34669277c86e48ea362823142e865d4d79a973d9bef4e99aef5e93b76ed285194b931a46b42dd2954f26953934a8756e98acba7ce53197b9a15297e31462d0ba666cd42f1a578287298fa4289cc911474d0a323d38a2e9f22b24b4a6b49444a199ac9317280a5f27ac8e42a8cec8bd7ef5f1699331c63168f14275ce2e24f91eaa2949229d6a56e299a6364c50c26e76f35a4491fc5ac50f25b49996fac4933e6d28b425c4de26975a41e296dfbc2d2a89177af5b923b62ca34924625d7e090999de1250c9f43d460b283f165e62ca5c5eb453352d533419465a795d31c99d26514e77f14b9d1b250e7998cb5f471c84f76e531aa53b5909b1264d7f8753e3095f90a4962e048be24f23778a1b6e734d42650a89e453d74e4f4d97f5cbbf239f7738f16fbbd6511657f64a912bbd493b7af18d70c89329c50c32e452019d9bcea6c995e1946fe2f188bb518d57debfacbf362de5b32e49a5f97d248c6f2bb93429d88cb830532ef777cbc18ba631fc46a53595a65e7cc6a343bf9b122307a5145c59240d1034e6a548b14345dc343da8fa19468c1e28c9222a47afbc831152494e8f146799324af1f31e2528a1681b8963537f4974310a4fcdccbed3254b97c7146e32f9a6
  | 47 => 0x31f1b86d1d06e81bf35b8f99ac9cee54e5227322b4efe4cbd234b185e648b9313d34150520e992a51a281a65d7471f599c284ce0b503491724f373479debb7316fa78fa26e51a54941d39b96edf9cbe6490f3f07cee347bb71f40a7ae5bd924cbdb2f9e56f76726df7ae26c03d9374dce448998f5a5662e44aea2aecbbe824534d431b76342a4e91275a6477ef20b9ae65f164a5d2e7210334f2fa92e6cc6891696952927c5a06f3366fbc8d3d2d7228259d1b75fe98b99ac624909138c6194e8d92de65d932e06da991aa061b2a26f8c62dcd29bf7aedc8c7cb9f36ac675e0c89501430594df7ef5c2e9c592346978fa0a4aeec6ca4202ad36e2ec9e5b4a372725dbad4b4492f2c897bd6955a5774c8d27b6ecbbee373aad1a54cdfbe54d339746f7e4778c5ce951e98794993358fbe505b7bf41bf3417a6492ec4d4ced9b8dfbfda454a51b1ee95c86eb5e49589286d8b952ccc8a5e284b964bc648a5ae41b534bbf8d97fb3190689f7ebc6f4835c7954157856f8d4f8a1a26b85d919b7dcc1438cbbca0d94992e5483e2cecb95224e2bea134b95331649920697952e4d13a48ea893ad94a932e628bccae72c9b054c6b4265f249af498d399c9654123298ad3b58d41229bd3275da17673299b55a4b976832c5c64253bc53e5912f35def236ede064fa01431a926bb599a2a9d372e1c1226974785f1fb710d56ce8f84e24a11466f17236813944e64533e0650eb3bb99cbb9906a04e82475dcccad0b8c4489bb20d27142f64e4e9168a18844a74e28d2942365ca42365f1148daddedaf749e7d6e75a5b39e294d53b412451dc992655d6e34aca93cf60f4ea75ddef89bdf15825caa598aa124325cae77374ca8bc6715e32349954a4274ecda9a18c450b3e5c68a482d79de54078ba02c49d69ad0af33c078b9d3280a1e905498d8b5dc908451d2a6718fe03450be34c68a12c98c8c83c48b19d294ba22c48a32cc994e926e8b123378fbe2c98c322869f14754dc2e54d78e028d264a34fa734cd4174a6e675ebc9a1951309296a355a8e64cf8f16328154ea5051dc7d42753cf71334949941e90a095291c9322ad914682cdd1db7d4a3722902b6aae9b4e97d19b28dee65cd2bb6bd722a232b2131549325a66927ac9992a5e21a31c8b189931f2b74a3441d1bdc9db3766a69a55f8dc519b94a5ca19d7eeed9c810118d73750e5dbacbc74b2a1a62db8b1f265b4c72f273c5529b16a8e4ca182caafd7228a1ec54da43acf22fc437ab9568d1b9c771a8c469189446813a73a64520d7aee12e448a8ca4559a443d5220622da8f163dca71bcd4f2913051b3e4cdb746490a61a80a1490c45af5e9d3a33523b0d36a2f5fe370aa04a28a0d4033173229568b26457ab3450a324f5145f666f1734624a73c98d5e32e74d8d4ccb173465118a1a911b91a511b56e2879ad63c9a1e42c5291a2c60d187d08f4e3780fc89e7134c69c9748c456d52868a9bd2b229be9e98f2ea5a94683498c6a9dc9a1a307b1424d1dcbe6c589
  | 48 => 0x1699be273d6478e1b2a4be3b266e342dae6df2ef5ee2c7a48a92f15cc0cefcbe236771638e35c93c64c9e1af674ef2458a6b8f646b86e65f92746f02e84d20e79790f6f8a8c82395bdd6a3f120edadbe224491e253968a9918e7538d465ca242da6bcb335dcebaf6d3e54f2f3cdbd7b2c74ea1972e51d0a97ccb94c86465ec6464b4250920a9975dc4699b954299bf88d52377bf41bf39034ab5532e64aa546f53477bb489dcf8a44d32470c78b023bfda715689e7484f3a9dc13708958d47750c92d2a614753e0a89e5f32a306994634a152e565cc912f9c973524cca84d7ddbbd9a94e52efa8bfd38d49684b8d994695ef080a52c8dd94ce5cf8f168c9bc61e8e9609d1b15fe3bbae2ca3194a91d120a43c6951c752946657f9d3c1cc7a33a5d20b4f2ae1d404648c162b58a978940a5087317186852172690334c5c61736310254ac8eb964d35ee12907e65a30662328451f524ca39938ae09227478db94478d69264374c6dbce1654515728246c62dda719c9e48f169c52097493664d76a5f912aec69c650c8bdc65efc4487f36ec892316c6f8f6f7e40f629b1ca1e9ae1d62d2f738d52f5fe92296de17b162a0df9b7e776f48b8987a44dce5a04fd535e4d324d0df218f14d1b85d4e310f1969e36328829ca1fc320fbd7f3121ec9ba6a3224a0672236e3a6a9dce73b872bb513296f265cac71aa20a9735a38c8504c92831af41ae770a8817eb437b9f168bd066a0250e29c9860ad73a373918a346525dbe5ee9a9dfe6d3c544cd1cdecd4522149d324a931af093f257c9b9ae4a3f09a649e75296b40832774f96a0ca77eef0979a87140d3a46a9d64509597c4cefce4485f2f763526b04bc92644a98a76f3c49d4e5a3e25cc24df11a4b4e8dde7424e5a89a4a9929dad04323b76c946e46c9d256290254c8c1465c995e3b4e149a76ccbbe765a99b6cedac5aad2a9c7c818953b915cf29f50ae4ccb9b6e21991baa14dd689bca308ab4990d9346644b346cdaa1324642d5f991b936a5ca114292b5a7ae8721a851c84f2b5b16f2a7703ebc6c81bcf5ab734fbc8d7e0a976680fa8288da94bf337e3cc4890ca7d549d5ec5ba6a92d0a8c9464eb6a51bd2c72695446457cba42c95edcb504cc17f5a66f8d3201f4a9ef1e99be5ebae977de9a572a142948409b3711e99bf34f2a648c5768cb992e4cb4ea5349ebdb0211ad304abf2ef0d6f9735f8d4366b6bba8271849b8d6f9395fee50632bfcb10d6e313274341bf36570a71e140b8d69ae4f4bf51212a93b13972a71e56a3f7f1c71bc75ca99bc6ef9468f6fc24486f1978d4c3c78d1fb996e1b7d90f4ec93371a3dbf3
  | 49 => 0x4bbb2e746969c64ca98a45dede25dd994f34ebd27c52eb329e69232575eb931f016e49e66e9b9a7572f1cae6c65b25b2a628245d4d11e2ba774d1aa0ca72b046992a865992fae0ef4d35156d15c6979675c48857b7c44468d2e7e654197dcc898de976e86c6a05f46e2feb251a0932baebe9478e0c5cf28c1e3d21b2a2b7eb34d061952449296ad1ca949b2448123cda1403640f6ac54a356253b9645ee6f966794ee68069f622f1396a98d0bee5469b426cf8f90497af7264d8d9051a33423c7e346cc68f3666439c52efc8c52d1adc7de95f97cee235a86423958a773565d36bddcd6dc424a77537d780a28504a034ad5a6da7d5a0e7b449a188d797dd91aa71bd45b32a5dab9a42b90c2a7daa4487dba3917158962d47d0cd9b854914e451974b8cb9382766a382ec997cb1b5e57e40a97406318d8e8216f3a8c8c74e5c8a3b316314524b5f126ef09466f99286c8df9946e77a53314ca323134a7d5a0b52649adbe6cdb452b79a0bc3d6b440a499ac691bca1ab4bf21424cb9732e8df127d0a6951a5519326ede53955d4dd535c6ef1a654a03108c429a4d0e732ed3dd1a5c9c722e536e3244bcdde4d1628cecc964c4a9cb2f2e6d8a094e91c264ea5964cea53b8af969a65ce2515c6992777193c28709146a64e5df8645f1a777c92385d6aae5d4952ef14a552fa9a91a54eefcfb941eca8dfa177a944d1a64a6bc68cc912652991db26de656649c522ed1a126fe21828aca3681cf0937a35ce12a34e6856665bf4a77593225f65346ff7937e4dd4d2f274a6df352c4e5ce27285cf37372f4b9342365566542b22e7ba850d2f6e8d39bc66f26673a54aff19d2240c2a3329b40ddbc9994376cbbbb2f6e1d6a51cb46660c54b9ddcb224de8dcb74693c2f219574fa8337a4a0b828aa714a78c8963479d4c68d5d1e6848d185528b42a050c2628626c7cc5373e849d35ad7114dc28e8b122930d36dee5c2a6899542c4ea82ebcd53b9c6848cbcaeeea53aa0a43e16eca572f0f434a66beb4f7a61e99ba7d9269f01e99bf3e12a4484c318cc912f1549d2a611bf724468d9689a412a8de917235ca14244ba034a78e3913dddd7a949
  | 50 => 0x1331bf2b1e38c998ce629a531d94bad09dd72e0e2d64b18d910204975326c12a84c18de4cac4694ef5f1b5cb95bb76ed7d64916f1a7603e3656f1e4a74aa34a44a997f7caba74dc947ce409da2d591147519b3234921c5428549952849cd32e5d992e4ca9dba5b34722fc83bb131a4f4645d938f82b4c5e5a1e0e50f65aa6449b91afb9ed19926bf3902999df9e4bb953a191b240a4f1aee5a1d05a82ecb90b92cd294246c6a0268cd5cb89468f73cd9cb6835ba74c4c69a6e5120bc668dab33bae2557b8a546a919a973454c9902d7d4e523193244cd20e08d7d417b99af958c48948292922771989529c5936e9ced372e72a190de339737317427251b38d93246937315f72250a629946a14c486a11f77b952ece9ce46ca450a7319d4be6591a46e645dbfbaea3a946fecba807ede57299434b79f369b76d2ef2f2e26fb504adb8badeed5294a1250951c54eee2903c98a4d41a6392a568934d1a0a33294b9287f34adb8e4dfe452420a34282fe3b24b5a9bb2c85f218e5bb898e2bfb68092add0cc91b6eb4a382321bb20794a1324cb127e50a1f8b8095a85499c73ae0a1e644b4428568f12cc8eb5378b8a1281cdc4146e4ea0e5cdfdd8b7352f978125224a0b173b00914a5189198f14a1435c894ed4d4ad6a118f28c94b2732b653dca0a649cd588a163791f41986cbb92285395335c843e0ac96a879cb9132346bf478609926a0b724c5ad3634a281e25c952f2f9ad1680aa15ad719222cae14e0d0aa622a2e5f4654fa6cd74534142d0b2349498a364ca8932331e44686465e0d05f140c96abebcc5b3e6490ad3f2255ca5c8a35c746835186850b152f2ee46d060c1630da046d521352dd792bacf8e6432e366cd912b9332e3609d41062437c5a15326663e6d64ed91338d45e8504942d65c89885072991a475cca11cccc379eb5ebd3266a53a6ba49a5cc142944ce9253509db3348297e923be312d39482475be9aa7093c049446bcedc4044cf32a4452843290b9a5ae4ed1fcc59b26984b32a9d05dc79b949225f75c27cc5b922364e0a7bb10a738d1e3a9d371a2a8f2639352f5c93535c86fc2f6ef172ef5db228f4f1798b94cdea48f1cf9f51431329489862b56b46b13a6e71113978c834ac6f11aac689539456c4f914b1cab79a9b97c58c2f5048b1474a6693d68e51e57615167f18acc3cbc9d83c5202a544f3ca2c52d19744f125207893b8b892128735e1fcf595ea304952455ca514305265a4d9734edd423142449f363fc54691b5b56e6da0f5a80b95375365f8d210a6e02cbe5e64b5af6e556ad3a257a64231ca9468c8dce326623dd468e2d94c9a340e7171c13048aa37e363cd1b9a8462a30aa17e6512e4f00fa2309b5c71aff1c0d68cbef22631df9b65356865f0929e9f1ddc317748554c6a38e54ea25500b403f76c93324ccf0ddba143bf7469845026cd82415c03e5b7152bac96edd0f3
  | 51 => 0x1f5b30bd136b518d2274691c58f66022871e4e2d44a64a2c64a65c87ec368490f145c69f263dbef2bc4a0d36e7adc1fb148c569ca0c342d4ee922918b522d5895aad5ad1853634725c6493f7ca112a5c54aa2dd88a4a4e5e3b8ad4b4e5cea73b9c68eb9540b8fe54ae53a51a950952798dcd4b229a3bc68ca53078c6be24f8b9c8dafdbca4e6bf7f05fef425ded98276e9932a2714964d25328a499372449c57594ba9adce0df7f9ed4a2a55ca1ce546bdde86fc17a7608d9a46b6e8684b1f50acabb8bc6c4676f5d9197360cd324cc937b7f3d92f6c994455de494b223372645f95b79ab49829b956514b2a31a965f1e1a9f697918f4cdc89f249296f938a4ca988327593828e5a9dc6ab99b6562e3839cb998f7c895da9931e9e660e73ba538d324f3ca99326e732949debdce393d2574cb52fe5eb80b8f5b1a9e5df2a5cc9cd78ee9dba9dc4dcf253918e75c954fad1ca51a32a5979921829350e2565c8954e50c964a472bfdc5b51589cf553535b9532e6659582649994e74a99acca1c4986922a4c6b529424488d2a6522f39946a37b2d44db79c96a311c8c522a5f97506b43351319185d20c1529a2462a686546a779b4f92fc9b87cd893e2e67032a0ad45e24cb218aca662a253713ad47a91490799c7954a44e9930ccb88c8952c8a3415c6a19488d3e453432b7bb22564b8b460dc828af52448a8d269d220465699722adca6dac4aca2e80a0b222c90c5a8058c168d699bce458aa3938751acca5ca352914a392a31425d19d3578d3247707d4732af52cd4a952c78f2136fd79c99575c8c4742591188255c92985dc4032675d72b077913314a98913749352550e1cefd46f53165954aa4ae99265298aef12504f24c92a058f4796e76a9b71662281463db2e560bb8b1dddca5495651a846bfde54a92c48a6a9d296bc1d5af7ed3a5d2dd21aee43c14144ce5be2bfc6750a5225f8978255f902ae5c1fafa64bc86e51bf735df8d26f5f9953148be547cebd8b8254c7d6a656a08a73eaca322e990ad43964e6ca54f9128450095f2675e65790c8931af624796fa31a57ad0e58a9359392ef0259b1e3a5d101a56255a18c54ba7a773862d9293ce4723a5f329a8e3bbd68ca40d47dc95ce8c672a758f128734924290f02445aa624290f022d5371
  | 52 => 0x1da34b8d4e5f6a17d9efdd2e46497d508d6f22376d91a4cb19224f1a5d31e5929ea6ccb22a094342327e12eec9c58aa75cdb860a672e56694cee8c14cf7937286921df8eed4c79a4c943bf1f19d2f5f5a46c59b6fc49a6e2dcdb7ed839b3ebc4c8c263191a1ad09f0a11861143e2e091830bb78d1b74be03f854e03f034183d5ccbaa6ef042986a8d6d359bb996f8c52a56ece06460f144b8b23bce577cb3b2a1bf754d2c45f1216ea7049bcdf9ebbdafb12952bb21bbda9cc92854e53bdf7eca13a363c04a44ee3494e5e3e3850e2539de9194d95c942563917920a4126e4aa58b9a0964bad2d7cb8e3ebce4c828312b95132373c09b20f686c58a569b8f347c35c6a030527578052b4d80cf318285263e2857012b68931ea661f1628f8d322d0a6a2b788c1ac91cbc6d05272664da3c5765a3ba306b4cac532836a51d1e4a6e8a642848abb4468c3b959a9185569b14bd1a1d772e51953baf7682cd0929779a9568d08d50dc6c8db187943519065c72275350a14326e8e9e35f4fbcbeb972c6c93b860e172870c72254ee1c72ad291b10bdc5c8d356749239dc46dd47235ddb87f8e5c48c4b7197f7469942fddba6e462138c692a2cceab5e5685d366548a649e8924232e77ea3130a723e437434521f4ad11b21320fa7c624c93e38daa450c4d5292d46a4642d095504c528502c4b3b8c8bcccb22fc9bb38632ca246b568994a0d72710d403cde5c4a44924225a121fc302740d1a2d3e2d09246553273a8101a366d48942a5a0f346dab92e657891664cb43b27354bd23a39a9246509d23009409fc234f4ae65b83dbdcbc7dbad9132a60a9b2453e14f34a93824f593b24cbebbb132292666edb1a548991a560b99ae5df17da3941e23349d479339319a5193b9a65bb3992897c6fe32a8daf0ea3c48c4a944a3148da211b338ad262776b194271f41c719126b798a126aa1a9282e9f5e364cc182469f3645093144da0b92359212aa5a5c1ec96a014b468d9694891268d69db9c1924a8278343a292a928d0d0bc6bc562c644c9d48256a4224c5a7
  | 53 => 0x496ab52515a2a549c53a423c5d900a298e5e3966d3b2a544d9a6e8fb35a28efe3c98b9dce52c78c478b5d3db3259a186d1e2ec3135252906a3bd1b18a9d22365c4286e099d86ccedcaec996a6654988f35f933a427284a44abf24ea9932364c3ae6365e87686c8d790a32eaef4e6833254ec64bf8c63088d28dc68c4ecc53914dc6b4df44b921a8686c8d790a32ead5a8bf8060d2ed19f692d06333aadb89645f68ae030917285ef19359b05fe98b691265f834338b692327cdee68506dfc465a154e525c8188c96be8d0637163721d5e7d962d721a0c245ca3148550e32a4fbee162948d3634ca4726f29f3a744a424a6a771fac78d144f2c9bb3878d133b2af1a33acc943461456751ad3a648abdd8dae31230cb2c4cf16312356921e9cb99264ca0a18305154f4508d969c524c464524d6847ad182c7a35ad0a1f6692e481425195e02ca0d1e3d7b53224beba6d55a1cd4c50f1bd85a714372c8942c789149e45c4b445191a3d4a964e5a0fa38931d326d335b865a8c337148932d458c468d1e2bad4ae53a6c7896ad178af1b65c94cd589ba7cdb9422a4d944b9106f4c2aed31324c9451c2f8ce0c50e5a7c122324d060c6292f911a64594468d1e2504999a2a6864b1bd52a84c3466dbd8cdb22fd2a1746d4a97128db8b4030b913a29209e39a9dc97886923e4ae92e26c8952acc553c048bb549b76df345c68ad8957e25284999c12ee1b2a57149a77068d34a47ee1b3b1933234beb3a33854ea3132f1891893a9887a7983d9d3c592e54dbc6546e38048f50a0ecec634b8f978c48d1e6c62343c780f185e59b183c50c64289703498e893a29cb750497893acc5d41945033626929b122c9094654d122849a971656e753e492edca807951252e8a5a9b075185c62325c08e516344d4982c4b12a65a9266689dcb86997513c0bf5563c48b364ce8d12bc792dc8f821b8e46193ed06d2dc247f0e63d8af3e4c62f4e30626226468b402a4dc8d3a4f18c4ca20932e34eb9af2ebc09590d2fc335f8d272eb3e913b7ed7bb34a5c079a191a45fbdc64c8c1df8e5c74299ad83050b648539d4e644991b8d28c6e5d01112865a55a4db8f34e762b36a79cb93be5dd669e9f3a98396e6f2a4a7a17b1a7d74e4d053c5a53a176346c7b7ac9e3af737a1253f0a542ed4bf2b05ea11b821639a85cef329c8b97a6152a3675099c235f93c29274e8eff0e1df86ce93244eef428d1a3436e3cbb89733a3d1a04c99472dfcc6b366499cc99ccda33ac99468d8c513424937122cf048364498d1a909205ec9312463d433d86c8a8423590c9d3b1705e4dc9541494f5ea85cf022347e548909a8423da342b9658da29538926247936fcdbdf1a6488dbe550991b944a3ca850912668a0b24b4ddd537a76b43e296372964639097bcccdda75cc6b64b7a6854ce958afe297df68941729d1
  | 54 => 0x93c1cb15133c60cb325edd8649a1bb7f2279cd19ec36cd0ee9cce946c12d1dfc12e465f14a32333cf066c925ac8a17f8d3c46c69a65d90e0c9ce948a74fbeb6a665c6a74e352971a75fd89a9a9e58efec46a16c9913249b677f18a16cee50e0ce98a5f2054895ca354a74732d1aa65e5734af72be31793649d4355a4d42d26bccb22ad50a9c9ce4edbf317f5e1213e3a6357a99dcd3d291c9066ddd396b8de178f52d36f6e1bba49a1ce8ab1a90aee8cbd98f3e7d3c99344993129131d4c688dceac89c648c8ca6368d320cb46e0b16c849b68bee5c346798946778a33a9860b6e35420ca8508da91b5a94026597e6459714ab500b23e398f13b55973e84d8a505d47042acc8c128490a969c8b2657a89164545ee2a6c495c53852125c35f0ca2e333245cfeb56dd1ad3ad08b148a1adc507f2dcd62c66e3449332678c98b344469a3a3cef0caa4991524539122299932480a1b26245b536ad7996e5dbf1df987d46e34db522b6a6e4ec928aa9b9b9234364b71ee469bd73b5eba93274ba17c562e0b591a27946dd5ea490bbb7dba046dc54b27c490f124f9d0d752f9d3ac72e51675ad116747f15068cb749831a9503d2711230594667c4ad93c062f1a9049a4c4544e3a3c48d125f289143f819c526fdfe6b775e3ac851714546121e9f2c968247dec428d144630ed4eaa1391166f28dd99670d6e9af9a6a6b69132a4d92a05f8652ad049335449f1be945914fdeed426644b9163542f18d463127d89132a3235332dd414229efa35e46e0c42a05a5405088946bf75da228a944827270508119428446a1be2ca28625c920e732e37db9384ad74b351f1ce9cc6ea796b538d4e3df306b3466f8ec8d46ed4bb758b2992f621468c7cebacc9a1643d7a4482b9c8f1cb5eebe65a8c2e9d39937246c8ba28e91264d7899d52762184b29a5ec87a6eb4b792464f1eedec9aa824ccd0d286928a3e54fa7662f5b2c09dbf16a2a40c22c9691129dac9c11aa4e9d2dbdf3648af1d62899342dd3b56adf1eec7c6fa7c15372f5f7ea536ad5bdda3ba763cb76363cb9a5534d2b849e5dee5d64c9ae26bbb14a8ce636b2722f54472095ec94e854a1c6409144b76591b4524951a773c67448968de3639cd7c63bad5ab9a2bdbef732ea5d957251ba57767897de34bbb2a9ddcd22a74ef32a127342a74a1cb26b977ee8a6f2eeca48a14b26b26a50b891bdd69c9ad436be54a913851322d14e3258b5951a4538b5a8cd971865915c66e54e322e472a4a500a1fd879b228061a49b8970ddd48df14a7c49a82949923b3b1f1480a89
  | 55 => 0x62939aa49cc4e5c693e2e4c1631added9a4cc3299313d832846a5db935ef8ef46f0806f04080c8b2b8c7939722ed2bb2eeec932904ed6d0da8bbb0f8fcb98a8b4e905a516907b7a8a45af6594ba9a27c8a8289a76222b49a7353b28b5a85471963c5a516d1392a8a061bb82d9895f8f28b6ede50b128458c9cc89dc1e2492872446ccda477d3a5dcd1b2be398ce6e5aa1c8850ca43c7b0c638d9c9dd754a722a37f1e5af04b498e8d08d7a8c8e38f75f36de476a39b6f6a9b3bd0e924af0a69cda02b2799f6a8716ea2a2fa8903f11f405d4e22ea52df284a34ced4f28d50e645fe28dca8917e46ed9dfa651574c8ad66c5736ed09b592348b71fc4db23a3090c1a3728dba2c79d13d06f3185ee093e5d5951e32e0919405d0b97c64c1624d5d1a98c973a647b33b75b95d65d7f0b828a8f15c78a1ba28917149ae92bab5b9442c8609b92e7296eb5b8f62b676522a50d0423256de048a375a9a473e5968f0b854620485311de63460a2ad4a23c524af36a9b9a034cce8b6e2d40ad650ef2b8505a3645118c4a67851a7c15914ea0b94bea09294a4ba35904afc84869466eac989a729848d5bc9b8fe996fa528d3297da487a1e6d72af16d6f5d6adc91a186863725750272644c959379092a652772d91b971c9249253781aec41ca9deef2ba6ee592e7693cd053a832e62a398963cde3266e5c6a778d965f2cc4bc21c053349e491bd1a5b3bf050c991a377642be09e9263abd59b4bcf84edee77266e8089346986f3a690b8a5ec863518aeeb75f7462b50538dd93d2ee46edeeb35f7a753a69b14ba7af9352ed54a965bb9b5929b14bb9ad4a051bf7c84082e971bb5aebba9b1e5737335ceb96edda668cf4c64c5284342f6697d1ca4e939ad1e1c714ae1c7114288d364b94eec6a28714ae3467624ed7c504e29312957b871db7eff2a73b1ce918f050a2864c9c845089f172f62c9cb94ec77a4f6dbdf35cd77e91b2a66373da9e8e3991b6c9a34e5eded8e4cb8c87a51bf46674f11b839653aa51533b7464925ac994c4923bd279f68c845a643765d165325f18d2f7c834853ca93acfa05f258f094bef4c932f9e44f4199d966a34acdc31e6a224d0dcb76750e74a323651b96e348636593ca328f11b1c8471b1dcbdc28464c817c6c78af0c5a3e5a14922349e12e3214946553d8a275196be548951ae91479449b35192e58d9529524bc78de630d264c684e213950151850a2de59594e1a284a3425c6d12ac943914d46a33464f8f16e6fdf22e5aa46a2d4a4cbadcb32e9a371ba68689e1c09b97284aa691778b343af2b912a59a46f4c90c465cb8c15acbf6be56e97463048d299a49134c52a9a5bd00ac88466d1372e93506788c2a7c6e2154d211de446ab4d2e9d0a63324bc89a5e02851adf157718b14d4a89ddb6edf1229a8dba4ef8bbe757a3a7bf8111ad5c8f
  | 56 => 0x62a97712333d6fd4eb532b23bb3175a948c9b2e2e933343d1a4508cf8fde51aa13ac8f8b1a9899956bc6f2c84888a366878f1e44612a388628184549257bb9925082e113ed06ef72454b465b900ae254d8f3a2e8243e486121630509f1486d42a90a2b9c249291e844b4e22e4a74151bc9489d091463d20f163c8a412851a940ad38d223c4a918989e0dc2491b22285a04280db767e05a4e829bb7162dba3128092f9372eccbbb6353b920ea9939315f6ad5cc8e6ce4f2bb2d21293d4d8d132665242de5e3be31cdc409149f4f229754686a62991b3701a813d252a534bee8d349bf186a853273508d2c89793d6e20e5c3beda52296fd92b9735e489a52e4fa5c6aae8f312354a63a7c5971a55035654325197936f3a192464dabd1d1b86459214516b74342e0914e544ba2c77cc957664aa3d75d1939b1f195324d351837cca7d65e3cb4f746a9be5b541b5ab1ef8e46c9d4e74ebf824a1419245242a3b6ea11b350a37f8732e515b72835a95338b1f81a28ca11e2e7663f231661a3eff5e49878f478b3173a2d020a03361a5649034294456651445665e318dfbec599fedc0fd0edc1a26249c7e31931921e1d6f32c51b60fc49f617149ceb448937123b9b1214172862162590ca633628a63362f18c6777bfdef9747c3832186930c468f1e364515ecc44465cb973ab962292ddc43c51a26a779b1588a70148c6a62aa778a345522416dc58c185054a1bc11b43794ad0d720a094c8d41f14804ece37468c139b75d1b8ba48184c514e226f0d423c513645c78f2e9266e183d58d1bbf0231681924374323928492171aa4f9ab85da51158dae613d8ba4358c61dc14ea6ea7d49932ac77268d719123eccf9fb8919a85180a0a6a3059a6abc61a16828e05fcf1604133074cb759dddf2636dc5830514a31ac9e7ae87299c9cb2e9b461ba7d264abaca632c99ba4867bef1fcb9afefb8339f4b9819a3493320f68d0a64c9888b2c59b274b9239f2dbd109bcbde460e78f593123e72652e6e2b6e271736ecc6b3195105c438afadb874f93eb188f36e8098d685d26247cdaa36a85212513ae5d689b96cccc91b16ac9794922c494185e64b8d2a9a796564f112751eb56a11cced3a45d52d10a82f205892ed138da93245ce4a11d39739975906d346933b1df19b75e21a2465c126540fc64499a43bf66f8c5d9b11f74f942e350a5623ccdf9d709d32e296e58c2878b482592f283d031238a7628c2b70a12546b15e504913e9d08b3276460c14388a50cfb28a31a4cb36306a136499e2e03cf995a3050ce09890f40d298c92914a82f8b9b11fbb6dc402568c4ccd9b3363f29a523cedd146b8144a953394126851348091a40d3ad41690f913a3d1b71444f8a6e9079f3e5e40c147e9ceeb42a0d1e2dc8f1a449d01e34d233e30623637064e1a296a0c47d977902644ee23fae316c6a4e648d7f2e375939c54af8a127c50cddc508d3a26e9f1235b92
  | 57 => 0x31f448946124285a341454dd38cc8546334d38c2e9878f3ac8b8946b72ebd6c95e0bd7ca8c3474f9abbaf5b2246d1a36e4908a4e85ca91aa060a42905d3428d36bba5118b19328a84b24ba4568c88bbaad193d6bd463404f28b1431aa196e68711bc052028e47a7166ef5f677059f16494192844dab417498a3a64a2f157c6b713b3a5f9d52750e32eee46a57a4bd9237ecda76e2fbc98d35995376268a54e5cb4ea51e3e37466e2f86d4fc7a6fb9438f297ce4cbc71b96ba12eece3a30619f1cba46b92235f24bf1a75ebd0ce93d29b9ee2dcf7e49aa49e19a4d09142351948d950ef4f6d39119cf6f11bbc9969aa72cd2e35c12e7b6fe5d2f5e95c264bdcd734acbbe8f199cba12359634e94572d39d7aed3c7cb9608dcaec69527850d85c8a12a7d312143fba4a444aec48769215ee47efebcf7b31864a7749494945ad49115250a62165596be681a4abb539931eb4566e724b9a4e8d1abea8e554b87cd8d6654af5165190a95539b472d10a14b899d49596e13187ee6f3f1891b47c5bdc4ea255164457cb95711b599ccba0eacd02fe98254673db80c40d24dcbd825cac92bc236f2a72f5ede4a19794ba4431a4dfd779a1d6f2b6b1983e85c512e363bfd9450be850a0918b8f1c9507b9532376095237de404d44ae74a475465d0a0142f6756a7e5e0a3837b45f23a9a46987a936814c8c48c9371a2fbe25eb4f8c36c909a6f82460a1bdaa7978926e2e5efa06a497d0bfd399f6ad07e2c9717df404b9dc169afdc40d7711ea4faf5ea81391ca2c6121aa4d624cc9aa15ec90a734bf9a0b9c6ff5729852125939b5dc5ee6216e7737e6dd7df6429917c47f5ecbf7d90b1485a0fc4a0a8fea30533c4991cb2a3e35ea15276ee65c546c0bcae095db7dc128244c262ca78dfb305d9977876cb90a1469237ddea905b153ae84992985e0bae6e75cc8520dc1de52864337b424de76e4a31477d79b1dc283490f6a4891742345f0289fa9573b6fa0e28d78a2a9b995145c62f2e5c929142ee156988a26dbb9beb64d4a0d7244f8d465d68d4234d0c1e3062f644c8971f8188c27b8be226304b1dd816b51ed0d8f2a69a9550286ef222868a1e7c5294e4498a16571e2238f79b5085cb7e2a05e016d44de93228d297b64c8a34906b502c5e05f52e0a4f73112cb2327464656a0529501364e664e4265cab97232a34f4ae6d90368cce89fbf65e6dc896465cb25a82e62c49b10fbf52ee6c14f3148d513dee4809a99127327472a4cbebb8993c8be66be24c9e46a935f1992e4f0a33364c914251f5ae4a155ab449d223450d2a90aa45a2988928c45193a80699152ee332b7314cc577b4662c530a3e2cc99298f9942b52e75e726f514891ba7
  | 58 => 0xdc8c79add7681d6a7c519642c4f8269d20c99b923922249ddc6c920cc5b99271a484b372805204c3130ce142f9d64e498c24d499f5ab4bb16bd4aee429d3634286ea668c8639a8bef73a7d44afcdcfbcc6f70bb7e9935d0c91b01d16dea734d9ba4ab9c26661ae6ece9771cc6a352eee62a1373bc4d9f3df231ce1eb5037bb2c49323d3346c851363cd50a146bcf28b129b31b6f77a6bc97d00a4373789264637340457ccbc82373dd26a75cc9c60acd73b70689531b1970db43a65baf2fac7d1dbb862f688d93998deef4e6dcea824ca363999a851ecdeee3a7cb2a74d393235ebeea75e48921e5ce8f5406d0dde7da537b829bddcdb53096b32e664d32a75bb2b95fd97e971b927a0f73c5cc8a78c893cdcb9a026a6a7241539e34031adcc12e965eb39a2f29d2e5f5a2ae2f4635bb752551994d946d3c98c59246d1b9d62513f66f8f98b4f3b1d1bb27a776f77a63a32b95e7275ce6c72b5c8224f1f2bbb54284dcf91149cf046ba98963e57491243cf58b129b9266fca35ddbc31539856666c1be8b48d26fdec1b8eb91ae468c93478dcea3642995cf9cc468d048a5716a91b2e41a404b8e3eb70929732705ca58d1d39db6470c996f1232d098a173244aa23104a919365f99c360b43bb7321946e3499cb2efa379a60bdde611292a58a232e4cae2d25caa776962ee51a4bc14f151c17a9dfdfbf7a13a74e8f24991e5ccd25941b2266490ddae5b83078d912e8d3e78da4c9528564eb7d1a0952234cbe454274cdc5946b753c6931a45ff0adce3182fa8b367c49164a520ac1269ad3a3d79128d098fe0dc994184460b734ceb448e7194468e84abf89b972e3f9e2253af5d18918a0a7973481faf8e2cb964741b269911a3315f1e2da972acd99d6bcf9a01aa5397123c6d0dc7d6f36674db9e699333952af62408654a4196578926fa8bc6907b3184c55ceae590c18dcc946f2271940e7b536ead35372ad02b4171cd1a5b0d354b1a56322a64c69944d4b931aeec98e6535974efcbbfc4a1528d25f74d52737145cba9914c9cc6b216ca8d5359d95229e2ea29346a3828d35e9a5d3e2bc648d7b0a9b94a644eef7294b28d645dedb284c97da4e6c58b6d2a79a3152a50a9529829d1e592462a94d7dcbb21bb7673a35e913235f337cca68d45b9941d71c98d8b35f9922a4e9c84ca09d42748e527b49a6554c99973beee743366ef210a173468e641b08891485c995f95ca1a681ab572313e3a28132072850b9148f7534099039262c48c72954eb72d68a0366d5ec485ea6d90876ec2fc71c8e1d50a95321be2a52a46d6fda466c4bf262db2247191b31f656a389d72e644eed4efa74c538b32b536f74281af1efd6a4c6fde348dad57c65edf16c223e5afee75ce3eee7a77a38bbe58ca76d4f19ae3991d247290828eca886eb7a9b33209848964408374e6448ba04dcaa51eadd226e2df85fbe9aea74ae501592df85fa12794e4d2e320a6e6378cc50a6d40831d0a89af664e50aa0ea564eba59aff7b89aece6e853716edefdfe31b3776f32673a681199725fbf4a1db9eb1e515a1278e81346258a12a538351296e9f423fa5f66975956ed2f12418f077bea1a172e81b8d572c6511e376ee152798f24a14126264a8c32a06dc1f4198a3e9958ba5d5492228681156905a4182680d36c8889e8bcc9a3b8380dbf7732916345396a376cb562e85ce6bc6a46e516a38d7a8d4a5d6fcc8dcae626fd78d41a6a85fbf32fe49298d729126546a8a5025a14724c8ca7af1a926f512490aa79ca54f591ac5a5417a366e3bd99f22a131795ba4ed23323786a6a649eb2e9f6a6b5035c7b25af93b72dfc92f1c69d82529cbbe36553465d2a1c25c825969ee914f8cacb2f61224331e4a8306298d9695195d3af1dbcaff28d2ef4a8d8b1283a3676591e29ce4321895a78a5955225937e95261a46e526ce732ff29926ea1ec74e9aedb3050649d4a368d6650c1de66c5f2b9f6e5b17eced913606ebe43940a54d17345029c1950b5c6a72d1e93372564dd8d1a9cae74d8871235bd50f468950f3b88762f428e50c8d1a4f3b9c97a941cafa16b754df42e5a1a414795c93d8fa0e5cfa2fbd7384b29224c8e42c6329924e951e852129874a8f429094c952e4c8ef8ee53a64a44b937a649f1224ccbfe2472972e5c8cb924cba9c7a5e163d1cc91425c6
  | 59 => 0x1b5f2048c22305a51e511f32adc9286645a8f62496a52a6d292223052b132f88b46cc939c7ce5cb672ef89245710b522458a1880ca136292891edd30c16535ab26b488b36ae90b182b9921ea078f56264f362c520f6e28d9f277452912308d31fcdaa1489106bbe308dd18a5362cc2c90ca78c78c46e59141b3318d1844b99d6d53f01ed6f89a570699645c9373f27b0b146c58b193290a1651ab32624d17983c48a723142142ac8eb9630491329d5a02297172eb1b9f195c38adefe328f5234ba6943361f464f2895e52a0bbe95ba3422ae483694ba9487c8d1903f19a567449226d30621e9199f66a5c8952517a86a246203a74612428e46b8dadadd957262f43790cb9d339f8a68275c532e366b97f25e5e490b769476de91ae9dca9c246fbe8ca159726748cd9296d8d29046cd8c79b3669213a82862d363d9544ea0d1514e4d215e32874a183adf24a056295db8e0eacc58952d0fabc9ccaa74b7d6a9509a954bd49cd44c7e670ed3052341225d040364cee9da446958b98a1680af74c751c8d782f48bf82423412b7d3bb2eff1918e44aa1ba4f5c7285e6a9e336ed8845b5d82c5b5d99a646e3831d48d1aa26c598891519b66fe8c5ce6d9218efdd75ba649d6fdf248ca322e9168f49d5c8c5e846e0902ca9d48671eeddcc6275e3c7935ec57d45084917269136e2484d8dbe491c946845b25690ea852498b5411a521327d20fe52b165325ca234c5465f93d4b8f3732a78265c7b362252b5486c7b5d7b7128525d435363d4351bcc9c89dd909732a1989738266ebde300b14335e3c43d5915e8efe252bd26099baf78c1ac66bc78afa32a2b0734e8c99f8dc944c91bba9224a54f5c57c51a1251c9414a1caf5f7c8b3269a35499279463f523608c3702d1ab458f4648fa3d726e751829ad1bd3903328c90481635923cd2644637224c6e51aa0c8d43c65973b16dbf2b24ebd72a4e692334cdd928a394829cb36be9ca73aefe24031bcb4f438a34c806a669306205081bd0a1438735a33ac6682d7dfbf70b94362cf9a1a9a65de494ab5667d0b38dcd4486a56e1ac5ae450f170ab52f732cadd194213a7d59793972f38c346f6a67cd265f199b79d7dba82a7f366e5d1095509549b13d71d15acc49ae1c2e1524b4fcac5792ad6a987a635431dce93ae282b332c88c84bb5269aa4cd77241a6aacd1dd7ce5eb905478fef44d1f4ca64136f1af9a2edf6ec934109750657ed97be82d6e335d1cb9a3156b537d04edc8b5edde4212edd262d6a245123c7149a2d4f8a483f2ee918a4d362a39d066850ddbad649f685386bc4b4ab59dccda8524daf7ec5f2256f2c6e42e2b2d36b4b04e64dfb778c55437674f814a77c9eb197305da2346a8e7389b543c78b596691ddc52e9b534319dfbf889976b439ad24c57a0e1757f2c5265d150be5f4bd83189485178c41cf970978e83952cb92142e6971dc55499cb335de4e2c48c151a5d093d2897289e774b98a613138ae6c64654a8a07d2f112d17a1a943632e3cf85f2fdb77057ccb944829b8c367461b6fd468ce1b96a824e54951824611508cfa5509f6f31625aecc7adcb7186ca1d2875cf2c5c5af2bfc5ba573b69922a24a916a7ee6cd6dd42f
  | 60 => 0x648d27254b9dbbf7a98b59f5327b4e91264608c4b9c8cdba51b69e1bd2b98b9f6bf7e677998a349e03cfafebd5a26e468baf532e94a16c90291f285a9e6249171e90539ba80631364c6ad94ac63156bf98b4c7c494ca28da6423d08a3e350b51bc0c8c4dcd894245d00c4c8d21aa998573939a8751455ba818813de486b1172e814e4dc8d3c8a7da3175383151a581a8f8dc388ca722f6b403d3346bcfa5253d3748e11a948d72a4469382e26c02c4a9124530d168068b34553731a246894aa72151a3050a2a8061567bc7eb1445499403c51a17507891481b9a225f2dc50cc59915d86091634611d630b9937cf25192d64c894df26c997a8e2a28494bcdc68d0bb324e48c3dab79484a348d8f12128b6514a09d392965e96d9919ce2b9c5937e93a595e19636eba817e697d7bddcbb78212f8d3a6c69b597423f10a9cbe8a1406d9ce5630789492a70ac63c7e69d2677112950dd3a8cb892ad50c993ccd2346a09776435bc663426311aa53d2bd464724ca25d322564469d4efc6c733053e776f71954c8d453c7bee262d7c88d9a5f56ac726d4e6a34eed7e4dc5fd4a2d49d6a5c268712feb71b89143d68dea3c78f14e57b922c920cb88141518946f52f7097040e7a934c3cba02684ba0487f9d05e3ca6b174179d4c76fee2e756951a359d4c590ba43429ad0c8a1ca93546e731a509cc1be12121f32f9118d499398c4bb34e5db8c72a54a9a74296bb9c44931f755e23eaf86446d15a126cc889223d275ead0aafe4c4a32188088c36bc50a668f1206b7b15f12932e3a6810b46f4e3218d251d38dd69e21a55365dfcd0c837d6852ebc6ede8d24a6e647ee896ea47a941b17d2c75381913d2a75d733949993a8dfa942e70db7f878a47dbf0bc9f1e5a3cf18d62e790f6fd71df992ca351e305a33e48ae42f9048c29cd4f2bd7321933892351e8c90a4a4b8232b88f895e807dfee309945e8142f4c2c9b11652e62186c5d4a43078c155059a1edd793a73a9729cbd1a814c54b964bd8c89d7ceb7e0538e552e6946e88c98f26547a93bcc8b7b85d48a27d5099d9af10fa1bc9b15a6c939c9271266225cb13496a5d738f9b51b2a4e38d3bc50bfe149b951a67814494a9151b853c11b063943634ec52719366e6349a92b90a2225349eb2a4cec18e4af9d2e9d4228e349a72ba20432298a12331e2cd9a549c5d644ed97a820e5b2863bc30af291c0aafcd3b34ca12bacae57665fcd9786cdb4394699968d2b92786ee0993503f4f5e233e25c9146cbf7e056977e1269c8483c5e39d1b19bcb27b64bc2daf7cdc6446efd2f28c89b36296a68d0ddc922091dba6095cba75
  | 61 => 0x1b2e32a299362c7465a1512a8df4cd17cc979a621a9d3b0f46e47b273830213f2e446ede274c8ccb65f6edd93964286a76ec9a6fa72e551cd4dceccb8b326512e5c8a7db774e933152e9464e053775d1999385d3628ab397824d0148dcd0f13135fe18264bbde3ad06b25af09148894a227aa51a299c9a5e2549737b9b3c8e71dcc146835a49dab98d79321232e54ec93948dcce6350952388da6357a9c99af4aa29a4315b46748cd24d1b16685a057d591b402d9c6cd50634538c6091299a1b1654fa82ee5a156631a093ad6e754cd4e8f3e76824bec489d2aa0f8a3a55020c6c9091523578f147ee0ab95058f36a2f25da8f10d28d0a9490bdbdc288ca6f148c91b48546df2a5d8a5c468a97292994bdf1b01f6233164b94396f5f710174835235a1c2e0b684a4291650ce5cbd4914145491928be6489922e0f6e4850b165c970257311f46a71f568910335248eb414bd419a04a499298f7114e7568fd79a4b5122521d2f439ee406504cc0b4b8bc6bf71a52552b591cf88d50cb9314ebc6af33e2e753333219162cce3c8810781abda8cdc346152ea5b912bc7848e028617243138962d14e2e1198a64d406172e2c4eb1475aab185f1b418378f81a2858914ad6e3ddb3035d6951af1eaef4a72353a142687a7143c9a01aca4539c6b95f286b04aa5cd5a6278f29abd7b7a1188d9373bd57d04dde65ed8831e6ef9b84bb9775f2928c48b43957c690e6446a1957895b946a628de748a57b8729143b8a15793344f52877c4904d3c84494ea63058936a4d255b9758d73df5f434a32d31229a1b288cf94284afdcdd89c893ecf70918650d44cc9321472f1d2e28d94bc7e258d245244ae7271dca997af7df7a4499d82860a55294e975314895912499c9a4775e2dcc6957b76b912e4cc6932360bd2e4ce52a1c9d6b8b346a17fab76428d29924e646974591f132c689162d7d1e2bc49495bca935f464d1e972946523e452bb8b9153434a32e7c05ad368675c525768a1a44d0c9d9140fb86891114e549b9dd0aa714dcd8c272e5f150c998b5b3af8996a108c69b2737153afd1162942924aca6422255916231aeebaa4c8add7490b2a688af169131f5190e9b2a9850de4a505f2a3785f268d49a2e813532ee53e24e8e46c987458a182466ba248b95497b2b125b328ce669a28647795150c76eb422b873a04688d68e458fb918da1165cd246a8142b24d06dda12460916845a01e3478dc5c068d42c4fb9ee2c5192edd217649ca0bdc345b428485394e7c51d1480695
  | 62 => 0x6ed6997a95fae54b6299b8b4c3720d24825eb8d4b68b352f36fbd7a35293bc98a474f16b98c4589932266e171a676bd8cb89252e9e6db3b00a2b193dec8286ca912634bbe2d38d2f7afdd285da331885b95469a4dd9668f95c4ac528123503940a130b157a45d28557dd3580689c4253095e5d5b5662d0a3a574f9342855958d4f2a118499266e3dbb9429ce8f222591d64a54a74c806e5182450de7946892ed078ce23460a50371501e3650d142e50b1450fb22f2c5a84224a7022745ee90245ada794b92124861124a4d1a4e993152e34fa0bf70a6518252dcca68a8f3eb72a4277301448295ad3a30a8b22c461f4e5c8f4a5456eb528e4dd25b448cc988a15374b1c962b56914788d8d4fc16952b4313140bccd14cc645da3431c8a3729d0edb4548ddc46974376572a740b9d372e464242d8ca2e8645d953a5ca938e6549d23ad39332fccbd289299347b65bdde55341498924178e8a2b4b2f06484575bd1b99b5a572941e9cda9be3142016dcd99cb7d3af2b738d1411ae704e6458a1256f8c13952734a24ca0362c50f93764dea1979ccd9b4d5c191b2b962308a96a3654e1668512c0550cbea6888a326ca8f123069464571251e4d68f7250599183d40942290a14282e9572305ebd7bc4a352816973634993347e8f4182c560e57c60b243cd9b4c50eb414335d16228dafdc2848f409d48912a4a8a983e90c14a05171370a751597ab56e76346ca48e8fdc24e95262543546a08b44a57770e274aafa4305a472b462d1886ff3529d3c9954a8131a331e5625468a1484af02fe0cceb829014349c62342aefcc912295fa6349295a4c88f53c0aeda5df19573431cc912da958d2a46f68e685ea789cc8997e8498dcbb241b2a646bf7ef51288c9e593b90ab6a6ccab1e54a35538b293ca5d09432d052933916e5524c5921666ef5266d79abd7ae76b8acd0aedd68a0ba824c9a24c78d1266666eb9b2ad1e2a5f55ae55f1be6dba3126cdb91b726654e2d9c853c33114c35c954cddab58cd5bf82abe5ce472b84e128255eba9e663cdbe46e18817ccc72e8b4e177aece49e9d341791eba73243441323531482363a72e65d52357c696289c6bb794a7994a74a92285634ea088d1e8058c28347ca198c9651654a15c69ca2715888f541c09921e676e2663451f22908a446775a01bac50d524523793c048a5e4a5e2cbdf16e5326ef825c2549a3cc97398de35095de676974a8b2dd2e8d0bd304d3912e4dfbdde4f1978ef70408055ee1725f353779d3e685249ebbaf8a2e36f9f1a29be3a1764c9eb9aa50931bbf7a47d478efcf92627269729983063952248c4d2af46923c524a532e5c99df676
  | 63 => 0x49e02ce8c4a4cc894c74cd1cbac6f2902f80c4626e9928d24f04c9e4f2143128a4c353f05a2f04e6fd4976bb77651257542f964a4b5a52f8235b996e5322d01d329f627e0813928dd4edd2aa4d91bd4d1a347c08b41f799e2239120db825b9a1a8478b4c5d2251a2aee01eca4dd1a285519c2f966165778b4e9859768912d2a12c5b14d3b18922744a11e3461229c07891295a11132c9094a47993422718cc1b8911c6a71dd1255cf2bc24bdd1a945894c32f54162c5659630497484501442d392348c4ec81b70bf2163f72746694f62bac98d5a28edcb918993164d39424346518c24f8a2ead0a63e286a51b46774ee3c68a4bb856f5a4d78d12653145ec931a12494b96a25ca95054d8a142c7a3179b32022cc5b36e808a9408cfcea0848d0d63d7a6237f79d1e8c8a1622a9d04c3d1891e345af4ec53cbcb8a5f6a050e8b2f449e33a649156fc864ee6c46113ad19719cd4f8a24a051abe5fa8b26504dc526d2892bdb1b522347a0694f2a0a3e24d13ac776b6ebd20f2ae54a94ec4d974d475d05bc093562932eb6a47850689459952d48a418dda2b
  | _ => 0

private def boundaries : Nat → Nat
  | 0 => 0x54425410d47d639f1bc8d7056828a10b876430c12e065823c08a000
  | 1 => 0x59329f93a096645d2060ef86ec33d183099c3da1980a8038c09c000
  | 2 => 0x4d424591007da37e1740a3049e2170f2069c2cc13407f02e00be000
  | 3 => 0x3df1ca0d706542b413808bc3d81b40c605b424e0e1059820808a000
  | 4 => 0x43c1fc0ed06e833c1750a544c62270ec863427a0ef0548170066000
  | 5 => 0x3df1c48cc85b42a313a89384081d80c805182180d10580198074000
  | 6 => 0x43c1f90e986582e415989f04821fe0c985782440e505d81f4064000
  | 7 => 0x45c1e88df86763151710a744ca2080cc057425e0ef05a02140a8000
  | 8 => 0x4ed24f90d878a3a21ae0c1452824e0f606782ac10a0600244088000
  | 9 => 0x4dc25791847ee37018d8b8c52824810707542ea13706f02540e4000
  | 10 => 0x44b20b8f306ee30314f89143f61ce0c404f82040b00430178054000
  | 11 => 0x44c2110f3073a32e1818a944be2030d9858c22e0db0538210084000
  | 12 => 0x48b2248f686c43251698a704ce2210ef061828a10d062821c080000
  | 13 => 0x3ab1b70cb05cc2a914009044201d40cd856422e0da058819007a000
  | 14 => 0x3c41c10d006062da15989d846a1f70c285602500ed0588200080000
  | 15 => 0x4231ea0d7460a2c714688783e01b10b684c822a0f505b01d8072000
  | 16 => 0x4081ea8e1869c2e715689d04541f30dc061426a0e605381d8060000
  | 17 => 0x33b18e0bd057826f12508c84021c80ce85e02a010106981b806e000
  | 18 => 0x26e119081c3aa1b50d306042a612207c833816609803b014c050000
  | 19 => 0x36619c8c1858827a13388dc3dc1b20d185e82a210606081d006c000
  | 20 => 0x3a71b88d086422e3155090840e1ca0cb05742540e605d019c04c000
  | 21 => 0x33d1898b7053026511908343b61b40c5053c2220e704b0180056000
  | 22 => 0x3dd1c98d0c5ce28c12d891042e1d20d505501ea0b303e814004e000
  | 23 => 0x36d1a40c0c5c428f13988c03ea1b70c1050c2300d604c013c04a000
  | 24 => 0x43c1f40e586ae2ec14e09e44581f60e405e824610a06882a40a4000
  | 25 => 0x3f11e70e9c6f83491808ad44fc2420f186782e813706a820006c000
  | 26 => 0x4241f58e786b430d16189d84401da0cf05202220ea0560184074000
  | 27 => 0x3801aa8cb45a0295127080c3b01960a884f82320e105401c807e000
  | 28 => 0x3ac1bb8d6064c2e3150896443c1db0d485e825e0f4046016c056000
  | 29 => 0x4532140fb873a36619d0bb853e26310f86d02e613406581f4054000
  | 30 => 0x3a41b20c9c58827d11d081c3c61bc0c205402260e605d021c086000
  | 31 => 0x4a323190947d43ab1b28cc85fe2a112b079036c152076829808a000
  | 32 => 0x47d2248ff07343581898b2c538264113878432e15a09183940d0000
  | 33 => 0x3d41bb0cb85e02ac13788c03e41c80c485782420e805a01dc09a000
  | 34 => 0x4a623f906878838c1ab8bc85382450f306102960ff067827c0bc000
  | 35 => 0x3f61e20dfc67a2fc15f0a5849a1ff0e206882a211906b01f4072000
  | 36 => 0x3991af0ca45d02aa13388d43fa1c20c184e82140cd04a0160058000
  | 37 => 0x3ce1c98d4864c2f315789e84842190eb06582760f10518194058000
  | 38 => 0x4432078eec70a33e17e8b3c5162360f686d82dc121067827807e000
  | 39 => 0x4341f80f046d632a1728acc4ce23010007182c014007d82800ce000
  | 40 => 0x39e1b38c4458027d12708303d61b40be04d42040c304c019c052000
  | 41 => 0x48921a8ff07a63841988b9455c24c0fd06dc2fa119077027c098000
  | 42 => 0x3fd1e28e406ca32d1800ae84c421a0e5063828a10d05b822c0ba000
  | 43 => 0x3741a08c485c029f13388a43c21a50b985102200d3049018004e000
  | 44 => 0x3ff1d10db46602fd15f89e845e1e30d785b428610c05d8210078000
  | 45 => 0x46f2160f6c74c36518b8b8852622e0f706982ac1220690248098000
  | 46 => 0x51425c91487c83a01b78c945a027c128884839217e08982a00c8000
  | 47 => 0x4da24c91648163c81bc0c8856e258104866c2940e105601e808e000
  | 48 => 0x4441fc8f0473034c1800ad04be2120ed86542901020618210088000
  | 49 => 0x3811aa8c1857c283120881c3901a20b684d82080ce04d816c060000
  | 50 => 0x4ae2328ff873a3461720a644c22180e406242ac12605c01f0084000
  | 51 => 0x3b51c58d486222d514909544361dc0bf04d42160dc0590218086000
  | 52 => 0x35b1938bc455e27112188443b019d0ab84441de0d705101d0070000
  | 53 => 0x4992138e7c6a22fa14c08f43ca1a50b784dc2160e405581b0052000
  | 54 => 0x4281f80eb86ca3251690a884ae1fb0da062429010e06a0234084000
  | 55 => 0x49922f101478638d1960b6852024810b07102fc13406c02580ce000
  | 56 => 0x4b9253114082c4031cf0d9464028510f0788304150082029c0b2000
  | 57 => 0x45e20f8f2c72834118b8a984842090cc851421c0c90570168082000
  | 58 => 0x6f435795049fc4772220f906e231213c88083a8182095036808e000
  | 59 => 0x529276927c8bc4171e70e586b43251718a8c4b421b0f402a009c000
  | 60 => 0x4412030f106fa3331748ab44da23b0f4869c2b413206501b8088000
  | 61 => 0x4131e28e5c68430e1668a644902110ed867c2da1340768274080000
  | 62 => 0x44d1ff8eb46ca31115d09cc4701e70d905e029811005f82100a0000
  | 63 => 0x3a216f07c828c0ba000
  | _ => 0

def cert (i : Nat) : Nat :=
  let chunk := i / 16
  let j := i % 16
  let offsets := boundaries chunk
  let lo := (offsets >>> (13*j)) % 8192
  let hi := (offsets >>> (13*(j+1))) % 8192
  (payload chunk >>> (7*lo)) % (2^(7*(hi-lo)))

def checkAt (i : Nat) : Bool :=
  decide (1013 ≤ i) || PlaneData.check (indices (factorCode i)) (cert i)

def runChunk (k : Nat) : Bool := (List.range 16).all (fun j => checkAt (16*k+j))

end PlaneCases

namespace PlaneCases

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup0 : runChunk 0 = true ∧ runChunk 1 = true ∧ runChunk 2 = true ∧ runChunk 3 = true ∧ runChunk 4 = true ∧ runChunk 5 = true ∧ runChunk 6 = true ∧ runChunk 7 = true :=
  ⟨(by decide +kernel : runChunk 0 = true), (by decide +kernel : runChunk 1 = true), (by decide +kernel : runChunk 2 = true), (by decide +kernel : runChunk 3 = true), (by decide +kernel : runChunk 4 = true), (by decide +kernel : runChunk 5 = true), (by decide +kernel : runChunk 6 = true), (by decide +kernel : runChunk 7 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup8 : runChunk 8 = true ∧ runChunk 9 = true ∧ runChunk 10 = true ∧ runChunk 11 = true ∧ runChunk 12 = true ∧ runChunk 13 = true ∧ runChunk 14 = true ∧ runChunk 15 = true :=
  ⟨(by decide +kernel : runChunk 8 = true), (by decide +kernel : runChunk 9 = true), (by decide +kernel : runChunk 10 = true), (by decide +kernel : runChunk 11 = true), (by decide +kernel : runChunk 12 = true), (by decide +kernel : runChunk 13 = true), (by decide +kernel : runChunk 14 = true), (by decide +kernel : runChunk 15 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup16 : runChunk 16 = true ∧ runChunk 17 = true ∧ runChunk 18 = true ∧ runChunk 19 = true ∧ runChunk 20 = true ∧ runChunk 21 = true ∧ runChunk 22 = true ∧ runChunk 23 = true :=
  ⟨(by decide +kernel : runChunk 16 = true), (by decide +kernel : runChunk 17 = true), (by decide +kernel : runChunk 18 = true), (by decide +kernel : runChunk 19 = true), (by decide +kernel : runChunk 20 = true), (by decide +kernel : runChunk 21 = true), (by decide +kernel : runChunk 22 = true), (by decide +kernel : runChunk 23 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup24 : runChunk 24 = true ∧ runChunk 25 = true ∧ runChunk 26 = true ∧ runChunk 27 = true ∧ runChunk 28 = true ∧ runChunk 29 = true ∧ runChunk 30 = true ∧ runChunk 31 = true :=
  ⟨(by decide +kernel : runChunk 24 = true), (by decide +kernel : runChunk 25 = true), (by decide +kernel : runChunk 26 = true), (by decide +kernel : runChunk 27 = true), (by decide +kernel : runChunk 28 = true), (by decide +kernel : runChunk 29 = true), (by decide +kernel : runChunk 30 = true), (by decide +kernel : runChunk 31 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup32 : runChunk 32 = true ∧ runChunk 33 = true ∧ runChunk 34 = true ∧ runChunk 35 = true ∧ runChunk 36 = true ∧ runChunk 37 = true ∧ runChunk 38 = true ∧ runChunk 39 = true :=
  ⟨(by decide +kernel : runChunk 32 = true), (by decide +kernel : runChunk 33 = true), (by decide +kernel : runChunk 34 = true), (by decide +kernel : runChunk 35 = true), (by decide +kernel : runChunk 36 = true), (by decide +kernel : runChunk 37 = true), (by decide +kernel : runChunk 38 = true), (by decide +kernel : runChunk 39 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup40 : runChunk 40 = true ∧ runChunk 41 = true ∧ runChunk 42 = true ∧ runChunk 43 = true ∧ runChunk 44 = true ∧ runChunk 45 = true ∧ runChunk 46 = true ∧ runChunk 47 = true :=
  ⟨(by decide +kernel : runChunk 40 = true), (by decide +kernel : runChunk 41 = true), (by decide +kernel : runChunk 42 = true), (by decide +kernel : runChunk 43 = true), (by decide +kernel : runChunk 44 = true), (by decide +kernel : runChunk 45 = true), (by decide +kernel : runChunk 46 = true), (by decide +kernel : runChunk 47 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup48 : runChunk 48 = true ∧ runChunk 49 = true ∧ runChunk 50 = true ∧ runChunk 51 = true ∧ runChunk 52 = true ∧ runChunk 53 = true ∧ runChunk 54 = true ∧ runChunk 55 = true :=
  ⟨(by decide +kernel : runChunk 48 = true), (by decide +kernel : runChunk 49 = true), (by decide +kernel : runChunk 50 = true), (by decide +kernel : runChunk 51 = true), (by decide +kernel : runChunk 52 = true), (by decide +kernel : runChunk 53 = true), (by decide +kernel : runChunk 54 = true), (by decide +kernel : runChunk 55 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem certGroup56 : runChunk 56 = true ∧ runChunk 57 = true ∧ runChunk 58 = true ∧ runChunk 59 = true ∧ runChunk 60 = true ∧ runChunk 61 = true ∧ runChunk 62 = true ∧ runChunk 63 = true :=
  ⟨(by decide +kernel : runChunk 56 = true), (by decide +kernel : runChunk 57 = true), (by decide +kernel : runChunk 58 = true), (by decide +kernel : runChunk 59 = true), (by decide +kernel : runChunk 60 = true), (by decide +kernel : runChunk 61 = true), (by decide +kernel : runChunk 62 = true), (by decide +kernel : runChunk 63 = true)⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
theorem verifiedChunk {k : Nat} (hk : k < 64) : runChunk k = true := by
  match k with
  | 0 => exact certGroup0.1
  | 1 => exact certGroup0.2.1
  | 2 => exact certGroup0.2.2.1
  | 3 => exact certGroup0.2.2.2.1
  | 4 => exact certGroup0.2.2.2.2.1
  | 5 => exact certGroup0.2.2.2.2.2.1
  | 6 => exact certGroup0.2.2.2.2.2.2.1
  | 7 => exact certGroup0.2.2.2.2.2.2.2
  | 8 => exact certGroup8.1
  | 9 => exact certGroup8.2.1
  | 10 => exact certGroup8.2.2.1
  | 11 => exact certGroup8.2.2.2.1
  | 12 => exact certGroup8.2.2.2.2.1
  | 13 => exact certGroup8.2.2.2.2.2.1
  | 14 => exact certGroup8.2.2.2.2.2.2.1
  | 15 => exact certGroup8.2.2.2.2.2.2.2
  | 16 => exact certGroup16.1
  | 17 => exact certGroup16.2.1
  | 18 => exact certGroup16.2.2.1
  | 19 => exact certGroup16.2.2.2.1
  | 20 => exact certGroup16.2.2.2.2.1
  | 21 => exact certGroup16.2.2.2.2.2.1
  | 22 => exact certGroup16.2.2.2.2.2.2.1
  | 23 => exact certGroup16.2.2.2.2.2.2.2
  | 24 => exact certGroup24.1
  | 25 => exact certGroup24.2.1
  | 26 => exact certGroup24.2.2.1
  | 27 => exact certGroup24.2.2.2.1
  | 28 => exact certGroup24.2.2.2.2.1
  | 29 => exact certGroup24.2.2.2.2.2.1
  | 30 => exact certGroup24.2.2.2.2.2.2.1
  | 31 => exact certGroup24.2.2.2.2.2.2.2
  | 32 => exact certGroup32.1
  | 33 => exact certGroup32.2.1
  | 34 => exact certGroup32.2.2.1
  | 35 => exact certGroup32.2.2.2.1
  | 36 => exact certGroup32.2.2.2.2.1
  | 37 => exact certGroup32.2.2.2.2.2.1
  | 38 => exact certGroup32.2.2.2.2.2.2.1
  | 39 => exact certGroup32.2.2.2.2.2.2.2
  | 40 => exact certGroup40.1
  | 41 => exact certGroup40.2.1
  | 42 => exact certGroup40.2.2.1
  | 43 => exact certGroup40.2.2.2.1
  | 44 => exact certGroup40.2.2.2.2.1
  | 45 => exact certGroup40.2.2.2.2.2.1
  | 46 => exact certGroup40.2.2.2.2.2.2.1
  | 47 => exact certGroup40.2.2.2.2.2.2.2
  | 48 => exact certGroup48.1
  | 49 => exact certGroup48.2.1
  | 50 => exact certGroup48.2.2.1
  | 51 => exact certGroup48.2.2.2.1
  | 52 => exact certGroup48.2.2.2.2.1
  | 53 => exact certGroup48.2.2.2.2.2.1
  | 54 => exact certGroup48.2.2.2.2.2.2.1
  | 55 => exact certGroup48.2.2.2.2.2.2.2
  | 56 => exact certGroup56.1
  | 57 => exact certGroup56.2.1
  | 58 => exact certGroup56.2.2.1
  | 59 => exact certGroup56.2.2.2.1
  | 60 => exact certGroup56.2.2.2.2.1
  | 61 => exact certGroup56.2.2.2.2.2.1
  | 62 => exact certGroup56.2.2.2.2.2.2.1
  | 63 => exact certGroup56.2.2.2.2.2.2.2
  | k+64 => omega

theorem allChecked (i : Fin 1013) :
    PlaneData.check (indices (factorCode i.val)) (cert i.val) = true := by
  have h := verifiedChunk (k := i.val/16) (by omega)
  have hj := List.all_eq_true.mp h (i.val % 16) (List.mem_range.mpr (by omega))
  have he : 16 * (i.val / 16) + i.val % 16 = i.val := by omega
  rw [he] at hj
  simpa [checkAt, Nat.not_le.mpr i.isLt] using hj

end PlaneCases

namespace PlaneCases

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 10000 in
private theorem boundCheck :
    (List.range 1013).all (fun k => (indices (factorCode k)).all (fun j => decide (j < 344))) = true := by
  decide +kernel

theorem index_bound (k : Fin 1013) (j : Nat) (hj : j ∈ indices (factorCode k.val)) : j < 344 :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp boundCheck k.val (List.mem_range.mpr k.isLt)) j hj)

end PlaneCases

namespace PlaneData

theorem search_eq_visit : ∀ (fuel : Nat) (s : EC.State) (c : Nat),
    search fuel (s.rem false) (s.rem true) (s.opts false) (s.opts true) c =
      EC.visit tables fuel s c := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ n ih =>
    intro s c
    let tag := c % 128
    change search (n + 1) _ _ _ _ c = _
    by_cases hz : tag = 0
    · have z : c % 128 = 0 := hz
      simp [search, EC.visit, z]
    have pos : 0 < c % 128 := Nat.pos_of_ne_zero hz
    have nz : c % 128 ≠ 0 := hz
    by_cases small : c % 128 ≤ 60
    · have nlarge : ¬60 < c % 128 := by omega
      have bound : c % 128 ≤ 120 := by omega
      by_cases hp : (s.rem false).testBit (c % 128 - 1) = true
      · simp only [search, EC.visit, nz, if_false, small, if_true, nlarge, decide_false,
          Bool.false_eq_true, Bool.false_eq_true, pos, bound, hp, and_self, EC.picks]
        apply congrArg (fun step : Nat → Nat → Option Nat => EC.branches step 344 _ _)
        funext i k
        exact ih (EC.child tables s false i) k
      · simp [search, EC.visit, nz, small, nlarge, pos, bound, hp]
    · have large : 60 < c % 128 := by omega
      by_cases bound : c % 128 ≤ 120
      · by_cases hp : (s.rem true).testBit (c % 128 - 61) = true
        · simp only [search, EC.visit, nz, if_false, small, if_true, large, decide_true,
            pos, bound, hp, and_self, EC.picks]
          apply congrArg (fun step : Nat → Nat → Option Nat => EC.branches step 344 _ _)
          funext i k
          exact ih (EC.child tables s true i) k
        · simp [search, EC.visit, nz, small, large, pos, bound, hp]
      · simp [search, EC.visit, nz, small, large, pos, bound]

end PlaneData

namespace EC

private theorem branches_forbid {step : Nat → Nat → Option Nat} {q : Nat}
    (reject : ∀ c r, step q c ≠ some r) :
    ∀ k pool c r, pool.testBit q = true → branches step k pool c ≠ some r := by
  intro k
  induction k with
  | zero =>
    intro pool c r hp
    have hn : pool ≠ 0 := by rintro rfl; simp at hp
    simp [branches, hn]
  | succ k ih =>
    intro pool c r hp
    have hn : pool ≠ 0 := by rintro rfl; simp at hp
    simp only [branches, hn, ↓reduceIte]
    cases hx : step (pivotIndex pool) c with
    | none => simp
    | some rest =>
      have hq : pivotIndex pool ≠ q := by
        intro h
        rw [h] at hx
        exact reject c rest hx
      exact ih _ rest r (by simp [Nat.testBit_xor, hp, hq])

theorem visit_forbids {t : Tables} (Good : State → Prop)
    (next : ∀ s, Good s → ∀ side p, (s.rem side).testBit p = true →
      ∃ i, (picks t s side p).testBit i = true ∧ Good (child t s side i)) :
    ∀ fuel s c r, Good s → visit t fuel s c ≠ some r := by
  intro fuel
  induction fuel with
  | zero => simp [visit]
  | succ fuel ih =>
    intro s c r hgood
    let tag := c % 128
    let side := decide (60 < tag)
    let p := if side then tag - 61 else tag - 1
    change (if 0 < tag ∧ tag ≤ 120 ∧ (s.rem side).testBit p = true then
      branches (fun i r => visit t fuel (child t s side i) r) 344
        (picks t s side p) (c / 128) else none) ≠ some r
    by_cases htag : 0 < tag ∧ tag ≤ 120 ∧ (s.rem side).testBit p = true
    · rw [if_pos htag]
      obtain ⟨i, hi, hchild⟩ := next s hgood _ _ htag.2.2
      exact branches_forbid (q := i) (fun c' r' => ih _ c' r' hchild) _ _ _ _ hi
    · simp [htag]

end EC

namespace EC

/-- A pair of permitted exact covers. W records the row indices in each cover. -/
structure Family (t : Tables) (W : Bool → Nat → Prop) : Prop where
  point : ∀ a i p, W a i → (t.rows a i).testBit p = true → (t.point a p).testBit i = true
  separate : ∀ a i j, W a i → W a j → i ≠ j → t.rows a i &&& t.rows a j = 0
  sameFlag : ∀ a i j, W a i → W a j → i ≠ j → (t.disj a i).testBit j = true
  otherFlag : ∀ a i j, W a i → W (!a) j → (t.cross a i).testBit j = true

/-- The pending witnesses are still available and cover exactly the pending points. -/
def Good (t : Tables) (W : Bool → Nat → Prop) (s : State) : Prop :=
  ∃ left : Bool → Nat → Prop,
    (∀ a i, left a i → W a i) ∧
    (∀ a i, left a i → (s.opts a).testBit i = true) ∧
    (∀ a p, (s.rem a).testBit p = true ↔ ∃ i, left a i ∧ (t.rows a i).testBit p = true)

theorem good_initial {t : Tables} {W : Bool → Nat → Prop} {s : State}
    (opts : ∀ a i, W a i → (s.opts a).testBit i = true)
    (cover : ∀ a p, (s.rem a).testBit p = true ↔ ∃ i, W a i ∧ (t.rows a i).testBit p = true) :
    Good t W s := ⟨W,fun _ _ h => h,opts,cover⟩

private theorem clear_bit (u v p : Nat) :
    (u ^^^ (u &&& v)).testBit p = true ↔ u.testBit p = true ∧ v.testBit p ≠ true := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases u.testBit p <;> cases v.testBit p <;> decide

theorem good_step {t : Tables} {W : Bool → Nat → Prop} (family : Family t W)
    {s : State} (good : Good t W s) (side : Bool) (p : Nat) (hp : (s.rem side).testBit p = true) :
    ∃ i, (picks t s side p).testBit i = true ∧ Good t W (child t s side i) := by
  obtain ⟨left,original,available,cover⟩ := good
  obtain ⟨i,hi,hip⟩ := (cover side p).1 hp
  have wi := original side i hi
  refine ⟨i, ?_, ?_⟩
  · unfold picks
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨available side i hi, family.point side i p wi hip⟩
  let next (a : Bool) (j : Nat) := left a j ∧ (a = side → j ≠ i)
  refine ⟨next,fun a j h => original a j h.1,?_,?_⟩
  · intro a j h
    change (s.opts a &&& (if a = side then t.disj side i else t.cross side i)).testBit j = true
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨available a j h.1, ?_⟩
    by_cases e : a = side
    · subst a
      simp only
      exact family.sameFlag side i j wi (original side j h.1) (Ne.symm (h.2 rfl))
    · rw [if_neg e]
      have ea : a = !side := by cases a <;> cases side <;> simp_all
      exact family.otherFlag side i j wi (ea ▸ original a j h.1)
  · intro a q
    change (if a = side then s.rem a ^^^ (s.rem a &&& t.rows side i) else s.rem a).testBit q = true ↔ _
    by_cases e : a = side
    · subst a
      rw [if_pos rfl, clear_bit, cover]
      constructor
      · rintro ⟨⟨j,hj,hq⟩,hclear⟩
        exact ⟨j,⟨hj,fun _ eq => hclear (eq ▸ hq)⟩,hq⟩
      · rintro ⟨j,hj,hq⟩
        refine ⟨⟨j,hj.1,hq⟩, ?_⟩
        intro hbit
        have hd := family.separate side i j wi (original side j hj.1) (Ne.symm (hj.2 rfl))
        have pos : (t.rows side i &&& t.rows side j).testBit q = true := by
          rw [Nat.testBit_and,Bool.and_eq_true]
          exact ⟨hbit,hq⟩
        simp [hd] at pos
    · rw [if_neg e, cover]
      constructor
      · rintro ⟨j,hj,hq⟩
        exact ⟨j,⟨hj,fun eq => False.elim (e eq)⟩,hq⟩
      · rintro ⟨j,hj,hq⟩
        exact ⟨j,hj.1,hq⟩


end EC

namespace MatchingRows

def allowed (g : Nat) := ((0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000 : Nat) >>> (60*g)) % 2^60
def incident (m : Fin 15) := ((0x2a0220020808000842110800400080511000410004040c008802082020003080481000010200c440400410001003c000082080008003c020010008040003c104004040000003f000000202000000fc002000100000003f010100000000000ff000000000000000ff000000000000000ff : Nat) >>> (60*m.val)) % 2^60

def thin (n : Nat) := n &&& (n - 1) = 0
def legal (g : Nat) (b : List Nat) := b.length = 6 ∧ b.Pairwise (· ≤ ·) ∧
  b.foldr Nat.lor 0 = allowed g ∧ ∀ x ∈ b, ∀ m, thin (x &&& incident m)
def active (g : Nat) (m : Fin 15) : Prop := allowed g &&& incident m ≠ 0
instance (g : Nat) (m : Fin 15) : Decidable (active g m) := inferInstanceAs (Decidable (_ ≠ _))

def perfectRow (g x : Nat) : Prop :=
  (∀ p : Nat, x.testBit p = true → (allowed g).testBit p = true) ∧
  ∀ m : Fin 15, active g m → ∃ p : Fin 60,
    (x &&& incident m).testBit p.val = true ∧
    ∀ q : Fin 60, (x &&& incident m).testBit q.val = true → q = p

/-- Six ordered incident edges at each active vertex. Unused table entries are zero. -/
def neighbor (g m : Fin 15) (k : Fin 6) : Fin 60 :=
  Fin.ofNat 60 (((0xe77d695cfef6c688d6eb8d3088eefabe154de78ce780cdf6cae994d74cf27d3c70bee94b000000000a689e69498e28607d10000000005d65544d13ce34c2c9000000000e75b69757ef1b28587eb8d30706efabeb6d5e78cea9c5000000000d74cd94c3c70be5602b6caea912a689e590100000000075c6d96105d65534900000000001c6143081e77d6d74fef6c6c8c7000000000eefae16cde73aa0305df6cae684d73c9f643c6fb982c2b6caea78a0000000008e181f78075b6996080000000003cd30b2881c5103080df5b6974fef6b288c7eb489c386efaae16cd000000000df6ca6684d74c9f643000000000b6cae478aa689a42418e285f78075c6da6480000000003ce34a2481c6103040e77b69757000000000eb8c22706eafae16d5e78aa7805dee99a504000000000c2fba5602b6baa4792a679a59018a181e44075c6da6105d5512450000000000185102040000000000db1b288d6e34c2270e000000000e33aa780cdb2ba6694d33c9f653c70ba560bb2a91e48aa279a59098e281f79171a6584085944d245038c2ca248000000000e77b5d5cfdb1b23587e3089c386000000000e78aa0305df6b9a504000000000c70b982c2b6ca9e48a0000000008e281e44075c6984085d65124503ce30b2881c6144080000000000ef6b28587eb8d1c386efaadb54de33aa7305db299a504d33c994c3000000000b2baa448aa279a424100000000071b69940859551349038d30a2481c61440c1df5b695cf000000000eb4c22386eafae154d000000000df2ba6504d74c9f4c3c2fba52c2b6b91e48aa669642418a17de4400000000005d55134913ce34b2891840c2040e75a5d5cfef1a23587000000000eef85b54de739e0305000000000d737d94c3c6f9582c2000000000a689e52418e181f44075b6584085d65534503cd30b2481c50c2040000000000000000000000000000beb85b54dcea9e0305cae99a504cf27d94c3bee9582c2aea91e48a9e69642418607de4406da6584085544d245034c2ca2481440c2040d6da5d5cfc6ca23587d3089c386000000000000000000000000000d747d94c3c709582c2b6c91e48aa689642418e27de44075c6584085d64d24503ce2ca2481c60c2040e77a5d5cfef6a23587eb889c386efa85b54de789e0305df699a504000000000000000000000000000a689e62418e286044075c6da4085d65544503ce34c2481c6144040e77d6d5cfef6c6c587eb8d30386efabeb54de78cea305df6cae504d74cf24c3c70bee2c2b6caea48a0000000000000000000000000005d65544d23ce34c2ca1c61440c2e77d6da5def6c6ca23eb8d3089cefabeb85be78cea9e0df6cae99ad74cf27d9c70bee958b6caea91ea689e69648e28607de75c6da658000000000000000000000000000 : Nat) >>> (6*(6*(15*g.val+m.val)+k.val))) % 64)

set_option maxHeartbeats 12000000 in
theorem six_neighbors : ∀ (g m : Fin 15), active g.val m →
    (∀ k : Fin 6, (allowed g.val).testBit (neighbor g m k).val = true ∧
        (incident m).testBit (neighbor g m k).val = true) ∧
    (∀ k l : Fin 6, neighbor g m k = neighbor g m l → k = l) := by decide

set_option maxHeartbeats 12000000 in
theorem has_endpoint : ∀ (g : Fin 15) (p : Fin 60),
    (allowed g.val).testBit p.val = true → ∃ m : Fin 15,
      active g.val m ∧ (incident m).testBit p.val = true := by decide

set_option maxHeartbeats 12000000 in
theorem graph_sizes : ∀ g : Fin 15,
    ((List.finRange 60).filter fun p => (allowed g.val).testBit p.val).length = 36 ∧
    ((List.finRange 15).filter fun m => decide (active g.val m)).length = 12 ∧
    (∀ m : Fin 15, active g.val m →
      ((List.finRange 60).filter fun p => (allowed g.val &&& incident m).testBit p.val).length = 6) ∧
    (∀ p : Fin 60, (allowed g.val).testBit p.val = true →
      ((List.finRange 15).filter fun m => (incident m).testBit p.val).length = 2) := by decide

end MatchingRows

namespace MatchingRows.Orbit

structure Action where
  vertices : Nat
  inverseVertices : Nat
  groups : Nat
  inverseGroups : Nat
  points : Nat
  inversePoints : Nat

def map15 (code : Nat) (i : Fin 15) : Fin 15 :=
  Fin.ofNat 15 ((code >>> (4 * i.val)) % 16)
def map60 (code : Nat) (i : Fin 60) : Fin 60 :=
  Fin.ofNat 60 ((code >>> (6 * i.val)) % 64)

def pairSet (g : Nat) : List (Nat × Nat) :=
  if g = 0 then [(9,14),(10,13),(11,12)] else if g = 9 then [(0,14),(3,8),(4,7)]
  else [(0,9),(1,6),(2,5)]

abbrev Valid (s : Action) : Prop :=
  (∀ i : Fin 15, map15 s.inverseVertices (map15 s.vertices i) = i ∧
    map15 s.vertices (map15 s.inverseVertices i) = i ∧
    map15 s.inverseGroups (map15 s.groups i) = i ∧ map15 s.groups (map15 s.inverseGroups i) = i) ∧
  (∀ i : Fin 60, map60 s.inversePoints (map60 s.points i) = i ∧
    map60 s.points (map60 s.inversePoints i) = i) ∧
  ∀ (i : Fin 15) (p : Fin 60),
    (allowed i.val).testBit p.val = (allowed (map15 s.groups i).val).testBit (map60 s.points p).val ∧
    (incident i).testBit p.val = (incident (map15 s.vertices i)).testBit (map60 s.points p).val

abbrev ToZero (s : Action) (g : Fin 15) : Prop :=
  map15 s.groups g = 0 ∧
  (∀ e ∈ pairSet g.val, ∃ f ∈ pairSet 0,
    let a := (map15 s.groups (Fin.ofNat 15 e.1)).val
    let b := (map15 s.groups (Fin.ofNat 15 e.2)).val
    (a,b) = f ∨ (b,a) = f) ∧
  (∀ f ∈ pairSet 0, ∃ e ∈ pairSet g.val,
    let a := (map15 s.groups (Fin.ofNat 15 e.1)).val
    let b := (map15 s.groups (Fin.ofNat 15 e.2)).val
    (a,b) = f ∨ (b,a) = f)

def maskImage (s : Action) (w : Nat) : Nat :=
  (List.finRange 60).foldr (fun p acc =>
    if w.testBit p.val then (1 <<< (map60 s.points p).val) ||| acc else acc) 0

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: ins a bs

def sorted : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (sorted xs)

def factorImage (s : Action) (f : List Nat) : List Nat := sorted (f.map (maskImage s))

end MatchingRows.Orbit

namespace MatchingRows

theorem six_surjective (f : Fin 6 → Fin 6) (hf : ∀ x y, f x = f y → x = y) :
    ∀ i, ∃ k, f k = i := by
  intro i
  have hmap : ((List.finRange 6).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange 6).imp (fun h e => h (hf _ _ e))
  by_cases hit : i ∈ (List.finRange 6).map f
  · obtain ⟨k, _, hk⟩ := List.mem_map.mp hit
    exact ⟨k, hk⟩
  · have hd := List.nodup_cons.mpr ⟨hit, hmap⟩
    have hs : i :: (List.finRange 6).map f ⊆ List.finRange 6 :=
      fun {_} _ => List.mem_finRange _
    have hl := hd.length_le_of_subset hs
    simp at hl

end MatchingRows

namespace MatchingRows

theorem thin_unique {w i j : Nat} (h : w &&& (w - 1) = 0)
    (hi : w.testBit i = true) (hj : w.testBit j = true) : i = j := by
  have hw : w ≠ 0 := by
    intro hz
    simp [hz] at hi
  obtain ⟨k, rfl⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo hw).mp h
  simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
  exact hi.symm.trans hj

end MatchingRows

namespace MatchingRows

theorem fold_or_bits (xs : List Nat) (p : Nat) :
    (xs.foldr Nat.lor 0).testBit p = true ↔ ∃ x ∈ xs, x.testBit p = true := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

def blockAt (b : List Nat) (h : b.length = 6) (i : Fin 6) : Nat :=
  b[i.val]'(by rw [h]; exact i.isLt)

theorem blockAt_mem (b : List Nat) (h : b.length = 6) (i : Fin 6) :
    blockAt b h i ∈ b := List.getElem_mem ..

theorem to_index (b : List Nat) (h : b.length = 6) (x : Nat) (hx : x ∈ b) :
    ∃ i : Fin 6, blockAt b h i = x := by
  obtain ⟨j, hj, he⟩ := List.getElem_of_mem hx
  exact ⟨⟨j,h ▸ hj⟩,he⟩

theorem allowed_lt {g p : Nat} (hp : (allowed g).testBit p = true) : p < 60 := by
  rw [allowed, ← Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_and, Bool.and_eq_true,
      Nat.testBit_two_pow_sub_one] at hp
  exact of_decide_eq_true hp.2

theorem legal_factors {g : Nat} (hg : g < 15) {b : List Nat} (hb : legal g b) :
    (∀ x ∈ b, perfectRow g x) ∧
    ∀ i j : Fin 6, i ≠ j → blockAt b hb.1 i &&& blockAt b hb.1 j = 0 := by
  let G : Fin 15 := ⟨g, hg⟩
  let row := blockAt b hb.1
  have row_mem (i : Fin 6) : row i ∈ b := blockAt_mem _ _ i
  have is_allowed (x : Nat) (hx : x ∈ b) (p : Nat) (hxp : x.testBit p = true) :
      (allowed g).testBit p = true := hb.2.2.1 ▸ (fold_or_bits b p).2 ⟨x,hx,hxp⟩
  have owner_exists (p : Fin 60) (hp : (allowed g).testBit p.val = true) :
      ∃ i : Fin 6, (row i).testBit p.val = true := by
    rw [← hb.2.2.1, fold_or_bits] at hp
    obtain ⟨x,hx,hp⟩ := hp
    obtain ⟨i,he⟩ := to_index b hb.1 x hx
    change row i = x at he
    exact ⟨i,he.symm ▸ hp⟩
  have at_vertex (m : Fin 15) (hm : active g m) :
      ∃ f : Fin 6 → Fin 6, (∀ k : Fin 6,
          (row (f k) &&& incident m).testBit (neighbor G m k).val = true) ∧
        (∀ i : Fin 6, ∃ k, f k = i) := by
    obtain ⟨hits, separate⟩ := six_neighbors G m hm
    let f (k : Fin 6) := Classical.choose (owner_exists (neighbor G m k) (hits k).1)
    have hf (k : Fin 6) :
        (row (f k) &&& incident m).testBit (neighbor G m k).val = true := by
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨Classical.choose_spec (owner_exists (neighbor G m k) (hits k).1), (hits k).2⟩
    refine ⟨f,hf,six_surjective f ?_⟩
    intro k l e
    apply separate k l
    apply Fin.ext
    apply thin_unique (hb.2.2.2 _ (row_mem (f k)) m) (hf k)
    rw [e]
    exact hf l
  constructor
  · intro x hx
    refine ⟨is_allowed x hx, ?_⟩
    intro m hm
    obtain ⟨i,hi⟩ := to_index b hb.1 x hx
    obtain ⟨f,hf,onto⟩ := at_vertex m hm
    obtain ⟨k,hk⟩ := onto i
    have hhit := hf k
    change (row (f k) &&& incident m).testBit (neighbor G m k).val = true at hhit
    rw [hk] at hhit
    change row i = x at hi
    rw [hi] at hhit
    exact ⟨neighbor G m k,hhit,fun q hq => Fin.ext (thin_unique (hb.2.2.2 x hx m) hq hhit)⟩
  · intro i j hne
    apply Nat.eq_of_testBit_eq
    intro p
    change (row i &&& row j).testBit p = (0 : Nat).testBit p
    simp only [Nat.zero_testBit]
    apply Bool.eq_false_iff.mpr
    intro both
    rw [Nat.testBit_and, Bool.and_eq_true] at both
    obtain ⟨hi, hj⟩ := both
    have hp := is_allowed (row i) (row_mem i) p hi
    let P : Fin 60 := ⟨p, allowed_lt hp⟩
    obtain ⟨m,hm,hip⟩ := has_endpoint G P hp
    obtain ⟨f,hf,onto⟩ := at_vertex m hm
    obtain ⟨k,hk⟩ := onto i
    obtain ⟨l,hl⟩ := onto j
    have pos (a : Fin 6) (idx : Fin 6) (he : f a = idx) (here : (row idx).testBit p = true) :
        (neighbor G m a).val = p := by
      have hv := hf a
      rw [he] at hv
      apply thin_unique (hb.2.2.2 _ (row_mem idx) m) hv
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨here, hip⟩
    have same := (six_neighbors G m hm).2 k l (Fin.ext ((pos k i hk hi).trans (pos l j hl hj).symm))
    exact hne (hk.symm.trans ((congrArg f same).trans hl))

theorem legal_rows_in_catalogue {g : Nat} (hg : g < 15) {b : List Nat} (hb : legal g b)
    (catalogue : Nat → List Nat) (complete : ∀ x, perfectRow g x → x ∈ catalogue g) :
    ∀ x ∈ b, x ∈ catalogue g := fun x hx => complete x ((legal_factors hg hb).1 x hx)

end MatchingRows

namespace MatchingRows.Orbit

private theorem image_bits_aux (s : Action) (w pos : Nat) (vs : List (Fin 60)) :
    ((vs.foldr (fun p acc => if w.testBit p.val then (1 <<< (map60 s.points p).val) ||| acc else acc) 0).testBit pos = true) ↔
      ∃ p ∈ vs, w.testBit p.val = true ∧ (map60 s.points p).val = pos := by
  induction vs with
  | nil => simp
  | cons p ps ih =>
    by_cases h : w.testBit p.val = true
    · have one : (1 <<< (map60 s.points p).val).testBit pos = decide ((map60 s.points p).val = pos) := by
        simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
      simp [h, one, ih]
    · simp [h, ih]

theorem image_bits (s : Action) (w pos : Nat) :
    (maskImage s w).testBit pos = true ↔
      ∃ p : Fin 60, w.testBit p.val = true ∧ (map60 s.points p).val = pos := by
  simpa only [maskImage, List.mem_finRange, true_and] using image_bits_aux s w pos (List.finRange 60)

private theorem inj_points {s : Action} (hs : Valid s) {a b : Fin 60}
    (h : (map60 s.points a).val = (map60 s.points b).val) : a = b := by
  have eq := congrArg (map60 s.inversePoints) (Fin.ext h)
  simpa only [(hs.2.1 a).1, (hs.2.1 b).1] using eq

private theorem thin_of_unique {w : Nat}
    (h : ∀ i j, w.testBit i = true → w.testBit j = true → i = j) : thin w := by
  by_cases hn : ∃ i, w.testBit i = true
  · obtain ⟨i, hi⟩ := hn
    have heq : w = 2^i := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_two_pow]
      by_cases hj : w.testBit j = true
      · simp [hj, h i j hi hj]
      · have ij : i ≠ j := fun eq => hj (eq ▸ hi)
        simp [hj, ij]
    rw [heq]
    exact (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (Nat.ne_of_gt (Nat.two_pow_pos i))).mpr ⟨i,rfl⟩
  · have heq : w = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      have hj : w.testBit j ≠ true := fun hit => hn ⟨j,hit⟩
      simp [hj]
    simp [thin, heq]

private theorem ins_mem (k a : Nat) (xs : List Nat) : k ∈ ins a xs ↔ k = a ∨ k ∈ xs := by
  induction xs with
  | nil => simp [ins]
  | cons b bs ih => by_cases h : a ≤ b <;> simp [ins,h,ih] <;> grind

private theorem ins_len (a : Nat) (xs : List Nat) : (ins a xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih => by_cases h : a ≤ b <;> simp [ins,h,ih]

private theorem sorted_mem (k : Nat) (xs : List Nat) : k ∈ sorted xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [sorted]
  | cons x xs ih => simp [sorted, ins_mem, ih]

private theorem sorted_len (xs : List Nat) : (sorted xs).length = xs.length := by
  induction xs <;> simp [sorted, ins_len, *]

private theorem ins_sorted (a : Nat) (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    (ins a xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => simp [ins]
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp h
    by_cases hab : a ≤ b
    · simp only [ins,if_pos hab, List.pairwise_cons]
      exact ⟨fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht
        · exact hab
        · exact Nat.le_trans hab (hb t ht), hb, hs⟩
    · simp only [ins,if_neg hab, List.pairwise_cons]
      exact ⟨fun t ht => by
        rcases (ins_mem t a bs).mp ht with rfl | ht
        · omega
        · exact hb t ht, ih hs⟩

private theorem sorted_ok (xs : List Nat) : (sorted xs).Pairwise (· ≤ ·) := by
  induction xs with
  | nil => exact .nil
  | cons a as ih => exact ins_sorted a _ ih

private theorem ins_perm (a : Nat) (xs : List Nat) : (ins a xs).Perm (a :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons x xs ih =>
    by_cases h : a ≤ x
    · simp [ins,h]
    · simp only [ins,if_neg h]
      exact (ih.cons x).trans (.swap a x xs)

theorem sorted_perm (xs : List Nat) : (sorted xs).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih => exact (ins_perm a (sorted as)).trans (ih.cons a)

theorem sorted_eq_of_perm {xs b : List Nat} (h : xs.Perm b) (hb : b.Pairwise (· ≤ ·)) :
    sorted xs = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (sorted_ok xs) hb
    ((sorted_perm xs).trans h)

theorem factor_mem (s : Action) (b : List Nat) (y : Nat) :
    y ∈ factorImage s b ↔ ∃ x ∈ b, maskImage s x = y := by
  simp [factorImage,sorted_mem]

private theorem image_lookup {s : Action} (hs : Valid s) (w : Nat) (p : Fin 60) :
    (maskImage s w).testBit (map60 s.points p).val = true ↔ w.testBit p.val = true := by
  rw [image_bits]
  constructor
  · rintro ⟨i, hi, hep⟩
    exact inj_points hs hep ▸ hi
  · exact fun hp => ⟨p, hp, rfl⟩

theorem legal_image {s : Action} (hs : Valid s) (g : Fin 15) {b : List Nat} (hb : legal g b) :
    legal (map15 s.groups g) (factorImage s b) := by
  obtain ⟨hlen, _, hunion, hthin⟩ := hb
  refine ⟨by simpa [factorImage,sorted_len] using hlen, ?_, ?_, ?_⟩
  · exact sorted_ok _
  · apply Nat.eq_of_testBit_eq
    intro pos
    apply Bool.eq_iff_iff.mpr
    rw [fold_or_bits]
    constructor
    · rintro ⟨y, hy, hyp⟩
      obtain ⟨x, hx, rfl⟩ := (factor_mem s b y).mp hy
      obtain ⟨i, hi, rfl⟩ := (image_bits ..).mp hyp
      rw [← (hs.2.2 g i).1, ← hunion, fold_or_bits]
      exact ⟨x, hx, hi⟩
    · intro hpos
      let p : Fin 60 := ⟨pos, allowed_lt hpos⟩
      let i := map60 s.inversePoints p
      have ei : map60 s.points i = p := (hs.2.1 p).2
      have hit : (allowed g).testBit i.val = true := by rw [(hs.2.2 g i).1, ei]; exact hpos
      rw [← hunion, fold_or_bits] at hit
      obtain ⟨x, hx, hxi⟩ := hit
      exact ⟨maskImage s x, (factor_mem ..).mpr ⟨x,hx,rfl⟩, (image_bits ..).mpr ⟨i,hxi, congrArg Fin.val ei⟩⟩
  · intro y hy m
    obtain ⟨x, hx, rfl⟩ := (factor_mem s b y).mp hy
    let v := map15 s.inverseVertices m
    have hv : map15 s.vertices v = m := (hs.1 m).2.1
    apply thin_of_unique
    intro p q hp hq
    simp only [Nat.testBit_and, Bool.and_eq_true_iff] at hp hq
    obtain ⟨i, hxi, rfl⟩ := (image_bits ..).mp hp.1
    obtain ⟨j, hxj, rfl⟩ := (image_bits ..).mp hq.1
    have hit (i : Fin 60) (h : (incident m).testBit (map60 s.points i).val = true) :
        (incident v).testBit i.val = true := by rw [(hs.2.2 v i).2, hv]; exact h
    have eq := thin_unique (i := i.val) (j := j.val) (hthin x hx v)
      (by simpa [Nat.testBit_and, hxi] using hit i hp.2)
      (by simpa [Nat.testBit_and, hxj] using hit j hq.2)
    exact congrArg (fun p : Fin 60 => (map60 s.points p).val) (Fin.ext eq)

def Compatible (b c : List Nat) := ∀ x ∈ b, ∀ y ∈ c, thin (x &&& y)

theorem compat_image {s : Action} (hs : Valid s) {b c : List Nat} (h : Compatible b c) :
    Compatible (factorImage s b) (factorImage s c) := by
  intro a ha d hd
  obtain ⟨x, hx, rfl⟩ := (factor_mem ..).mp ha
  obtain ⟨y, hy, rfl⟩ := (factor_mem ..).mp hd
  apply thin_of_unique
  intro p q hp hq
  simp only [Nat.testBit_and, Bool.and_eq_true_iff] at hp hq
  obtain ⟨i,hxi,rfl⟩ := (image_bits ..).mp hp.1
  obtain ⟨j,hxj,rfl⟩ := (image_bits ..).mp hq.1
  have hi := (image_lookup hs y i).mp hp.2
  have hj := (image_lookup hs y j).mp hq.2
  have eq := thin_unique (i := i.val) (j := j.val) (h x hx y hy)
    (by simp [Nat.testBit_and,hxi,hi]) (by simp [Nat.testBit_and,hxj,hj])
  exact congrArg (fun p : Fin 60 => (map60 s.points p).val) (Fin.ext eq)

def Extends (x : List Nat) (b c : Nat) : Prop :=
  ∃ y z, legal b y ∧ legal c z ∧ Compatible x y ∧ Compatible x z ∧ Compatible y z

theorem extension_image (s : Action) (hs : Valid s) (b c : Fin 15) (x : List Nat)
    (h : Extends x b c) : Extends (factorImage s x) (map15 s.groups b) (map15 s.groups c) := by
  obtain ⟨y, z, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨factorImage s y, factorImage s z, legal_image hs b hy, legal_image hs c hz,
    compat_image hs hxy, compat_image hs hxz, compat_image hs hyz⟩

theorem extension_comm (x : List Nat) (b c : Nat) (h : Extends x b c) : Extends x c b := by
  obtain ⟨y, z, hy, hz, hxy, hxz, hyz⟩ := h
  exact ⟨z, y, hz, hy, hxz, hxy, fun a ha d hd => by simpa [Nat.and_comm] using hyz d hd a ha⟩

def Viable (g : Nat) (x : List Nat) : Prop := legal g x ∧ ∀ t ∈ pairSet g, Extends x t.1 t.2

private theorem partner_bounds (g : Fin 15) : ∀ t ∈ pairSet g.val, t.1 < 15 ∧ t.2 < 15 := by
  revert g
  decide +kernel

theorem viable_zero (s : Action) (hs : Valid s) (g : Fin 15) (hzero : ToZero s g)
    (x : List Nat) (h : Viable g.val x) : Viable 0 (factorImage s x) := by
  refine ⟨by simpa [hzero.1] using legal_image hs g h.1, ?_⟩
  intro t ht
  obtain ⟨e,he,hor⟩ := hzero.2.2 t ht
  have ⟨ha,hb⟩ := partner_bounds g e he
  let a := Fin.ofNat 15 e.1
  let b := Fin.ofNat 15 e.2
  have ae : a.val = e.1 := Nat.mod_eq_of_lt ha
  have be : b.val = e.2 := Nat.mod_eq_of_lt hb
  have ext := extension_image s hs a b x (by simpa only [ae,be] using h.2 e he)
  rcases hor with eq | eq
  · rw [←eq]
    exact ext
  · rw [←eq]
    exact extension_comm _ _ _ ext


end MatchingRows.Orbit

namespace PlaneCases

open MatchingRows MatchingRows.Orbit

theorem forbidden_if_checked
    (goodAt : ∀ (xs c d : List Nat), (∀ i ∈ xs, i < 344) → legal 9 c → legal 14 d →
      (∀ i ∈ xs, ∀ x ∈ c, thin (PlaneData.rootRow i &&& x)) →
      (∀ i ∈ xs, ∀ x ∈ d, thin (PlaneData.rootRow i &&& x)) → Compatible c d →
      ∃ W, EC.Family PlaneData.tables W ∧ EC.Good PlaneData.tables W (PlaneData.init xs))
    (k : Fin 1013) (cert : Nat)
    (checked : PlaneData.check (indices (factorCode k.val)) cert = true) :
    ¬ Extends (factor k.val) 9 14 := by
  rintro ⟨c,d,hc,hd,hrc,hrd,hcd⟩
  obtain ⟨W,family,good⟩ := goodAt _ c d (index_bound k) hc hd
    (fun i hi => hrc _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    (fun i hi => hrd _ (List.mem_map.mpr ⟨i,hi,rfl⟩)) hcd
  apply EC.visit_forbids (EC.Good PlaneData.tables W)
    (fun _ h => EC.good_step family h) 13 _ cert 0 good
  rw [← PlaneData.search_eq_visit]
  exact beq_iff_eq.mp checked

end PlaneCases

namespace MatchingRows

/-- The two endpoints of each edge, packed in low-to-high edge index order. -/
def endLow (p : Fin 60) : Fin 15 :=
  Fin.ofNat 15 (((0xbbaa99888877776666555555444444333333222222221111111100000000 : Nat) >>> (4*p.val)) % 16)
def endHigh (p : Fin 60) : Fin 15 :=
  Fin.ofNat 15 (((0xdcecedeca9dcb9edbaeda976dcba86ecb987edb98643ecba7653dca98754 : Nat) >>> (4*p.val)) % 16)

def otherEnd (m : Fin 15) (p : Fin 60) : Fin 15 :=
  if endLow p = m then endHigh p else endLow p

set_option maxHeartbeats 12000000 in
theorem otherEnd_valid : ∀ (g m : Fin 15) (k : Fin 6), active g.val m →
    let p := neighbor g m k
    active g.val (otherEnd m p) ∧ (incident (otherEnd m p)).testBit p.val = true := by decide

set_option maxHeartbeats 12000000 in
theorem mem_neighbors : ∀ (g m : Fin 15) (p : Fin 60),
    (allowed g.val &&& incident m).testBit p.val = true → ∃ k : Fin 6, neighbor g m k = p := by decide

/-- Scan the active vertices in increasing order, choosing an incident edge when
the vertex is uncovered. The other endpoint must still be free. -/
def enumerateRows (g : Fin 15) : List (Fin 15) → Nat → List Nat
  | [], row => [row]
  | m :: ms, row =>
    if row &&& incident m = 0 then
      (List.finRange 6).flatMap fun k =>
        let p := neighbor g m k
        if row &&& incident (otherEnd m p) = 0 then
          enumerateRows g ms (row ||| 2^p.val) else []
    else enumerateRows g ms row

def catalogue (g : Fin 15) : List Nat :=
  enumerateRows g ((List.finRange 15).filter (fun m => decide (active g.val m))) 0

private theorem row_edge_unique {g : Fin 15} {x y : Nat} (hx : perfectRow g.val x)
    (sub : ∀ j, y.testBit j = true → x.testBit j = true)
    {m : Fin 15} (hm : active g.val m) {p : Fin 60}
    (xp : (x &&& incident m).testBit p.val = true) (used : y &&& incident m ≠ 0) :
    y.testBit p.val = true := by
  obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero used
  rw [Nat.testBit_and, Bool.and_eq_true] at hq
  have hqx := sub q hq.1
  let Q : Fin 60 := ⟨q, allowed_lt (hx.1 _ hqx)⟩
  have hQ : (x &&& incident m).testBit Q.val = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hqx,hq.2⟩
  obtain ⟨r,_,hr⟩ := hx.2 m hm
  have e : Q = p := (hr _ hQ).trans (hr _ xp).symm
  exact (congrArg Fin.val e) ▸ hq.1

private theorem enumeration_complete {g : Fin 15} {x : Nat} (hx : perfectRow g.val x)
    (vs : List (Fin 15)) (row : Nat)
    (sub : ∀ j, row.testBit j = true → x.testBit j = true)
    (past : ∀ m, active g.val m → m ∉ vs → row &&& incident m ≠ 0)
    (act : ∀ m ∈ vs, active g.val m) : x ∈ enumerateRows g vs row := by
  induction vs generalizing row with
  | nil =>
    have e : x = row := by
      apply Nat.eq_of_testBit_eq
      intro j
      apply Bool.eq_iff_iff.mpr
      refine ⟨?_,sub j⟩
      intro h
      let p : Fin 60 := ⟨j, allowed_lt (hx.1 _ h)⟩
      obtain ⟨m,hm,hep⟩ := has_endpoint g p (hx.1 _ h)
      apply row_edge_unique hx sub hm (p := p) _ (past m hm (by simp))
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨h,hep⟩
    simp [enumerateRows,e]
  | cons m ms ih =>
    have hm : active g.val m := act m (by simp)
    have restact : ∀ v ∈ ms, active g.val v := fun v hv => act v (.tail m hv)
    rw [enumerateRows]
    split
    next free =>
      obtain ⟨p,xp,_⟩ := hx.2 m hm
      have both := (Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ xp))
      have allowedInc : (allowed g.val &&& incident m).testBit p.val = true := by
        rw [Nat.testBit_and, Bool.and_eq_true]
        exact ⟨hx.1 _ both.1,both.2⟩
      obtain ⟨k,hk⟩ := mem_neighbors g m p allowedInc
      apply List.mem_flatMap.mpr
      refine ⟨k,List.mem_finRange _,?_⟩
      dsimp only
      rw [hk]
      have valid := otherEnd_valid g m k hm
      dsimp only at valid
      rw [hk] at valid
      have otherFree : row &&& incident (otherEnd m p) = 0 := by
        apply Classical.byContradiction
        intro hbad
        have mem := row_edge_unique hx sub valid.1 (p := p) (by
          rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨both.1,valid.2⟩) hbad
        have overlap : (row &&& incident m).testBit p.val = true := by
          rw [Nat.testBit_and, Bool.and_eq_true]; exact ⟨mem,both.2⟩
        simp [free] at overlap
      rw [if_pos otherFree]
      apply ih _ ?_ ?_ restact
      · intro j hit
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hit
        rcases hit with hpast | rfl
        · exact sub _ hpast
        · exact both.1
      · intro v hv hvs he
        by_cases hvm : v = m
        · subst v
          have hh := congrArg (fun q : Nat => q.testBit p.val) he
          simpa [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, both.2] using hh
        · have hpast := past v hv (by simpa [hvm] using hvs)
          obtain ⟨q,hq⟩ := Nat.exists_testBit_of_ne_zero hpast
          have bits := Bool.and_eq_true_iff.mp ((Nat.testBit_and ..) ▸ hq)
          have hh := congrArg (fun v : Nat => v.testBit q) he
          simpa [Nat.testBit_and,Nat.testBit_or,bits.1,bits.2] using hh
    next used =>
      apply ih _ sub ?_ restact
      intro v hv hvs
      by_cases hvm : v = m
      · exact hvm ▸ used
      · exact past v hv (by simpa [hvm] using hvs)

theorem catalogue_complete (g : Fin 15) {x : Nat} (hx : perfectRow g.val x) :
    x ∈ catalogue g := by
  apply enumeration_complete hx
  · simp
  · intro m hm
    simp [List.mem_finRange,hm]
  · simp

end MatchingRows

namespace EC

open MatchingRows

/-- Build an initial exact-cover witness from two compatible legal groups, allowing the
initial option table to have already screened rows against a central group. -/
theorem good_of_legal {t : Tables} {s : State} (groups : Bool → Fin 15) (b : Bool → List Nat)
    (legalB : ∀ a, legal (groups a).val (b a))
    (compatible : ∀ a x, x ∈ b a → ∀ y, y ∈ b (!a) → thin (x &&& y))
    (rowsList : ∀ a x, x ∈ catalogue (groups a) → ∃ i : Fin 344, t.rows a i.val = x)
    (pointOK : ∀ a (i : Fin 344) (p : Fin 60), (t.rows a i.val).testBit p.val = true →
      (t.point a p.val).testBit i.val = true)
    (sameOK : ∀ a (i j : Fin 344), t.rows a i.val &&& t.rows a j.val = 0 →
      (t.disj a i.val).testBit j.val = true)
    (crossOK : ∀ a (i j : Fin 344), thin (t.rows a i.val &&& t.rows (!a) j.val) →
      (t.cross a i.val).testBit j.val = true)
    (optsOK : ∀ a (i : Fin 344), t.rows a i.val ∈ b a → (s.opts a).testBit i.val = true)
    (remOK : ∀ a, s.rem a = allowed (groups a).val) :
    ∃ W : Bool → Nat → Prop, Family t W ∧ Good t W s := by
  let row (a : Bool) := blockAt (b a) (legalB a).1
  have hm a k : row a k ∈ b a := blockAt_mem .. 
  have perfect a k := (legal_factors (groups a).isLt (legalB a)).1 _ (hm a k)
  have listed a k := rowsList a _ (catalogue_complete (groups a) (perfect a k))
  let code (a : Bool) (k : Fin 6) := Classical.choose (listed a k)
  have hcode a k : t.rows a (code a k).val = row a k := Classical.choose_spec (listed a k)
  let W (a : Bool) (i : Nat) := ∃ k : Fin 6, (code a k).val = i
  refine ⟨W, ?_, ?_⟩
  · have separate : ∀ a i j, W a i → W a j → i ≠ j → t.rows a i &&& t.rows a j = 0 := by
      rintro a i j ⟨k,rfl⟩ ⟨l,rfl⟩ hne
      rw [hcode,hcode]
      exact (legal_factors (groups a).isLt (legalB a)).2 k l (fun eq => hne (eq ▸ rfl))
    refine ⟨?_, separate, ?_, ?_⟩
    · rintro a i p ⟨k,rfl⟩ hp
      have hp' : (row a k).testBit p = true := hcode a k ▸ hp
      exact pointOK a (code a k) ⟨p,allowed_lt ((perfect a k).1 p hp')⟩ hp
    · rintro a i j hi hj hne
      have hd := separate a i j hi hj hne
      obtain ⟨k,rfl⟩ := hi
      obtain ⟨l,rfl⟩ := hj
      exact sameOK a (code a k) (code a l) hd
    · rintro a i j ⟨k,rfl⟩ ⟨l,rfl⟩
      apply crossOK a (code a k) (code (!a) l)
      rw [hcode,hcode]
      exact compatible a _ (hm a k) _ (hm (!a) l)
  · apply good_initial
    · rintro a i ⟨k,rfl⟩
      apply optsOK a (code a k)
      rw [hcode]
      exact hm a k
    · intro a p
      rw [remOK, ← (legalB a).2.2.1, fold_or_bits]
      constructor
      · rintro ⟨x,hx,hp⟩
        obtain ⟨k,hk⟩ := to_index _ (legalB a).1 x hx
        refine ⟨(code a k).val, ⟨k,rfl⟩, ?_⟩
        rw [hcode]
        change row a k = x at hk
        exact hk.symm ▸ hp
      · rintro ⟨_,⟨k,rfl⟩,hp⟩
        exact ⟨row a k,hm a k,hcode a k ▸ hp⟩


end EC

namespace PlaneData

/-- Up to six present bit positions, each removed as it is returned. -/
def positions : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => if x = 0 then [] else x.log2 :: positions n (x ^^^ (2 ^ x.log2))

private theorem removed_at {x p : Nat} (hx : x ≠ 0)
    (hp : (x ^^^ (2 ^ x.log2)).testBit p = true) : p ≠ x.log2 ∧ x.testBit p = true := by
  by_cases e : p = x.log2
  · subst p
    simp [Nat.testBit_log2 hx] at hp
  · have ne : x.log2 ≠ p := fun eq => e eq.symm
    exact ⟨e, by simpa [Nat.testBit_xor, Nat.testBit_two_pow, ne, e] using hp⟩

theorem positions_sound (n x : Nat) :
    (positions n x).Nodup ∧ ∀ p ∈ positions n x, x.testBit p = true := by
  induction n generalizing x with
  | zero => simp [positions]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [positions,hx]
    · obtain ⟨hd,hbits⟩ := ih (x ^^^ 2 ^ x.log2)
      simp only [positions,if_neg hx,List.nodup_cons,List.mem_cons]
      refine ⟨⟨fun h => (removed_at hx (hbits _ h)).1 rfl, hd⟩, ?_⟩
      intro p h
      rcases h with rfl | h
      · exact Nat.testBit_log2 hx
      · exact (removed_at hx (hbits _ h)).2

/-- For all candidate rows simultaneously, masks having one hit, or at least two. -/
def blockers (s : Bool) : List Nat → Nat × Nat
  | [] => (0,0)
  | p :: ps =>
    let prev := blockers s ps
    (point s p ||| prev.1, (point s p &&& prev.1) ||| prev.2)

theorem one_sound (s : Bool) (ps : List Nat) (j : Nat) :
    (blockers s ps).1.testBit j = true → ∃ p ∈ ps, (point s p).testBit j = true := by
  induction ps with
  | nil => simp [blockers]
  | cons p ps ih =>
    simp only [blockers, Nat.testBit_or, Bool.or_eq_true]
    rintro (hp | hr)
    · exact ⟨p,by simp,hp⟩
    · obtain ⟨q,hq,hb⟩ := ih hr
      exact ⟨q,List.Mem.tail _ hq,hb⟩

theorem two_sound (s : Bool) (ps : List Nat) (hd : ps.Nodup) (j : Nat) :
    (blockers s ps).2.testBit j = true →
    ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ (point s p).testBit j = true ∧ (point s q).testBit j = true := by
  induction ps with
  | nil => simp [blockers]
  | cons p ps ih =>
    obtain ⟨hnot,hd⟩ := List.nodup_cons.mp hd
    simp only [blockers, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true]
    rintro (⟨hp,hr⟩ | hr)
    · obtain ⟨q,hq,hb⟩ := one_sound s ps j hr
      exact ⟨p,by simp,q,List.Mem.tail _ hq,fun e => hnot (e ▸ hq),hp,hb⟩
    · obtain ⟨q,hq,r,hr,hne,hb,hc⟩ := ih hd hr
      exact ⟨q,List.Mem.tail _ hq,r,List.Mem.tail _ hr,hne,hb,hc⟩

def full : Nat := 2^344-1

theorem finish_flag {flags bad : Nat} (h : (flags ||| bad) &&& full = full)
    (j : Fin 344) (safe : bad.testBit j.val ≠ true) : flags.testBit j.val = true := by
  have bits := congrArg (fun w : Nat => w.testBit j.val) h
  have hf : full.testBit j.val = true := by simp [full, Nat.testBit_two_pow_sub_one, j.isLt]
  change ((flags ||| bad) &&& full).testBit j.val = full.testBit j.val at bits
  simp only [Nat.testBit_and,Nat.testBit_or,hf,Bool.and_true,Bool.or_eq_true] at bits
  exact bits.elim id (fun hb => False.elim (safe hb))

end PlaneData

namespace PlaneData

abbrev flagsForRow (a : Bool) (i : Nat) : Prop :=
    row a i < 2^60 ∧ rootRow i < 2^60 ∧
    (disj a i ||| (blockers a (positions 6 (row a i))).1) &&& full = full ∧
    (cross a i ||| (blockers (!a) (positions 6 (row a i))).2) &&& full = full ∧
    (rootOpts a i ||| (blockers a (positions 6 (rootRow i))).2) &&& full = full
end PlaneData

namespace PlaneData

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk0 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (0 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk1 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (43 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk2 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (86 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk3 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (129 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk4 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (172 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk5 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (215 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk6 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (258 + i.val) := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 12000000 in
private theorem chunk7 : ∀ a : Bool, ∀ i : Fin 43, flagsForRow a (301 + i.val) := by decide +kernel

theorem allFlags (a : Bool) (i : Fin 344) : flagsForRow a i.val := by
  by_cases h0 : i.val < 43
  · have h := chunk0 a ⟨i.val - 0, by omega⟩
    change flagsForRow a (0 + (i.val - 0)) at h
    simpa only [show 0 + (i.val - 0) = i.val by omega] using h
  by_cases h1 : i.val < 86
  · have h := chunk1 a ⟨i.val - 43, by omega⟩
    change flagsForRow a (43 + (i.val - 43)) at h
    simpa only [show 43 + (i.val - 43) = i.val by omega] using h
  by_cases h2 : i.val < 129
  · have h := chunk2 a ⟨i.val - 86, by omega⟩
    change flagsForRow a (86 + (i.val - 86)) at h
    simpa only [show 86 + (i.val - 86) = i.val by omega] using h
  by_cases h3 : i.val < 172
  · have h := chunk3 a ⟨i.val - 129, by omega⟩
    change flagsForRow a (129 + (i.val - 129)) at h
    simpa only [show 129 + (i.val - 129) = i.val by omega] using h
  by_cases h4 : i.val < 215
  · have h := chunk4 a ⟨i.val - 172, by omega⟩
    change flagsForRow a (172 + (i.val - 172)) at h
    simpa only [show 172 + (i.val - 172) = i.val by omega] using h
  by_cases h5 : i.val < 258
  · have h := chunk5 a ⟨i.val - 215, by omega⟩
    change flagsForRow a (215 + (i.val - 215)) at h
    simpa only [show 215 + (i.val - 215) = i.val by omega] using h
  by_cases h6 : i.val < 301
  · have h := chunk6 a ⟨i.val - 258, by omega⟩
    change flagsForRow a (258 + (i.val - 258)) at h
    simpa only [show 258 + (i.val - 258) = i.val by omega] using h
  have h := chunk7 a ⟨i.val - 301, by omega⟩
  change flagsForRow a (301 + (i.val - 301)) at h
  simpa only [show 301 + (i.val - 301) = i.val by omega] using h
end PlaneData

namespace PlaneData

abbrev PointExact := ∀ (s : Bool) (j : Fin 344) (p : Fin 60),
    (row s j.val).testBit p.val = (point s p.val).testBit j.val

private theorem small_index {x p : Nat} (hx : x < 2^60) (hp : x.testBit p = true) : p < 60 := by
  by_cases h : p < 60
  · exact h
  have hle : 60 ≤ p := by omega
  have hfalse := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hle))
  simp [hp] at hfalse

private theorem one_safe (pointExact : PointExact) (s : Bool) (x : Nat) (j : Fin 344)
    (hx : x < 2^60) (h : x &&& row s j.val = 0) :
    ((blockers s (positions 6 x)).1).testBit j.val ≠ true := by
  intro bad
  obtain ⟨p, hp, hflag⟩ := one_sound s _ j.val bad
  have hit := (positions_sound 6 x).2 p hp
  have target := (pointExact s j ⟨p,small_index hx hit⟩).trans hflag
  have shared : (x &&& row s j.val).testBit p = true := by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hit,target⟩
  simp [h] at shared

private theorem two_safe (pointExact : PointExact) (s : Bool) (x : Nat) (j : Fin 344)
    (hx : x < 2^60) (h : MatchingRows.thin (x &&& row s j.val)) :
    ((blockers s (positions 6 x)).2).testBit j.val ≠ true := by
  intro bad
  obtain ⟨p,hp,q,hq,hne,hpflag,hqflag⟩ := two_sound s _ (positions_sound 6 x).1 _ bad
  have shared (k : Nat) (hk : k ∈ positions 6 x) (hflag : (point s k).testBit j.val = true) :
      (x &&& row s j.val).testBit k = true := by
    have hit := (positions_sound 6 x).2 k hk
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨hit,(pointExact s j ⟨k,small_index hx hit⟩).trans hflag⟩
  exact hne (MatchingRows.thin_unique h (shared p hp hpflag) (shared q hq hqflag))

theorem sameOK_of_exact (hp : PointExact) (s : Bool) (i j : Fin 344)
    (h : row s i.val &&& row s j.val = 0) : (disj s i.val).testBit j.val = true :=
  finish_flag (allFlags s i).2.2.1 j (one_safe hp s (row s i.val) j (allFlags s i).1 h)

theorem crossOK_of_exact (hp : PointExact) (s : Bool) (i j : Fin 344)
    (h : MatchingRows.thin (row s i.val &&& row (!s) j.val)) :
    (cross s i.val).testBit j.val = true :=
  finish_flag (allFlags s i).2.2.2.1 j (two_safe hp (!s) (row s i.val) j (allFlags s i).1 h)

theorem rootOK_of_exact (hp : PointExact) (s : Bool) (i j : Fin 344)
    (h : MatchingRows.thin (rootRow i.val &&& row s j.val)) :
    (rootOpts s i.val).testBit j.val = true :=
  finish_flag (allFlags s i).2.2.2.2 j (two_safe hp s (rootRow i.val) j (allFlags s i).2.1 h)

end PlaneData

namespace PlaneData

private def group (a : Bool) : Fin 15 := if a then 14 else 9

private theorem opts_fold {s : Bool} {xs : List Nat} {j : Fin 344} {w : Nat}
    (initial : w.testBit j.val = true)
    (good : ∀ i ∈ xs, (rootOpts s i).testBit j.val = true) :
    (xs.foldl (fun mask i => mask &&& rootOpts s i) w).testBit j.val = true := by
  induction xs generalizing w with
  | nil => exact initial
  | cons i is ih =>
    apply ih
    · rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨initial,good i (by simp)⟩
    · exact fun k hk => good k (List.Mem.tail _ hk)

theorem good_at_root_of_tables
    (pointExact : PointExact)
    (rowCovers : ∀ a x, x ∈ MatchingRows.catalogue (group a) → ∃ i : Fin 344, row a i.val = x)
    (xs c d : List Nat) (bounds : ∀ i ∈ xs, i < 344)
    (hc : MatchingRows.legal 9 c) (hd : MatchingRows.legal 14 d)
    (rc : ∀ i ∈ xs, ∀ x ∈ c, MatchingRows.thin (rootRow i &&& x))
    (rd : ∀ i ∈ xs, ∀ x ∈ d, MatchingRows.thin (rootRow i &&& x))
    (cd : ∀ x ∈ c, ∀ y ∈ d, MatchingRows.thin (x &&& y)) :
    ∃ W, EC.Family tables W ∧ EC.Good tables W (init xs) := by
  let b (a : Bool) := if a then d else c
  apply EC.good_of_legal group b
  · intro a
    cases a <;> assumption
  · intro a
    cases a with
    | false => exact cd
    | true =>
      intro x hx y hy
      rw [Nat.and_comm]
      exact cd y hy x hx
  · exact rowCovers
  · intro a i p h
    exact (pointExact a i p).symm.trans h
  · exact sameOK_of_exact pointExact
  · exact crossOK_of_exact pointExact
  · intro a j hj
    apply opts_fold
    · simp [Nat.testBit_two_pow_sub_one,j.isLt]
    · intro i hi
      apply rootOK_of_exact pointExact a ⟨i,bounds i hi⟩ j
      cases a with
      | false => exact rc i hi _ hj
      | true => exact rd i hi _ hj
  · intro a
    cases a <;> rfl

end PlaneData

namespace MatchingRows

private abbrev Included (xs : List Nat) (table : Nat → Nat) : Prop :=
  ∀ x ∈ xs, ∃ i : Fin 344, table i.val = x

private def sectionFit (table : Nat → Nat) (i : Nat) : List Nat → Bool
  | [] => true
  | x :: rest => decide (i < 344) && (table i == x) && sectionFit table (i+1) rest

private theorem sectionFit_included {xs : List Nat} {table : Nat → Nat} {i : Nat}
    (h : sectionFit table i xs = true) : Included xs table := by
  induction xs generalizing i with
  | nil => simp [Included]
  | cons x xs ih =>
    simp only [sectionFit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨⟨i,h.1.1⟩,h.1.2⟩
    · exact ih h.2 y hy

private theorem coverFree {g m : Fin 15} {ms : List (Fin 15)} {row : Nat} {T : Nat → Nat}
    (free : row &&& incident m = 0)
    (branches : ∀ k : Fin 6, let p := neighbor g m k
      row &&& incident (otherEnd m p) = 0 → Included (enumerateRows g ms (row ||| 2^p.val)) T) :
    Included (enumerateRows g (m::ms) row) T := by
  intro x hx
  simp only [enumerateRows,if_pos free,List.mem_flatMap] at hx
  obtain ⟨k,_,hm⟩ := hx
  split at hm
  next h => exact branches k h x hm
  next => simp at hm

private theorem coverUsed {g m : Fin 15} {ms : List (Fin 15)} {row : Nat} {T : Nat → Nat}
    (used : row &&& incident m ≠ 0) (next : Included (enumerateRows g ms row) T) :
    Included (enumerateRows g (m::ms) row) T := by
  simpa only [enumerateRows,if_neg used] using next

private theorem pruneRow {w : Nat} {P : Prop} (h : w ≠ 0) : w = 0 → P :=
  fun eq => (h eq).elim

private theorem sixBranches {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ k, P k := by
  intro k
  have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
private theorem tableBranch0_2 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x41000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 0) (by decide)
private theorem tableBranch0_3 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x81000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 8) (by decide)
private theorem tableBranch0_4 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x101000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 18) (by decide)
private theorem tableBranch0_5 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x201000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 26) (by decide)
private theorem tableBranch0_6 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x401000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 36) (by decide)
private theorem tableBranch0_7 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x801000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 46) (by decide)
private theorem tableBranch0_1 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x1000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_2
  · exact fun _ => tableBranch0_3
  · exact fun _ => tableBranch0_4
  · exact fun _ => tableBranch0_5
  · exact fun _ => tableBranch0_6
  · exact fun _ => tableBranch0_7
private theorem tableBranch0_9 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x42000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 56) (by decide)
private theorem tableBranch0_10 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x102000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 66) (by decide)
private theorem tableBranch0_11 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x202000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 76) (by decide)
private theorem tableBranch0_12 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x402000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 88) (by decide)
private theorem tableBranch0_13 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x802000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 102) (by decide)
private theorem tableBranch0_8 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x2000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_9
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch0_10
  · exact fun _ => tableBranch0_11
  · exact fun _ => tableBranch0_12
  · exact fun _ => tableBranch0_13
private theorem tableBranch0_15 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x44000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 112) (by decide)
private theorem tableBranch0_16 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x84000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 120) (by decide)
private theorem tableBranch0_17 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x104000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 132) (by decide)
private theorem tableBranch0_18 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x204000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 140) (by decide)
private theorem tableBranch0_19 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x404000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 150) (by decide)
private theorem tableBranch0_20 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x804000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 158) (by decide)
private theorem tableBranch0_14 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x4000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_15
  · exact fun _ => tableBranch0_16
  · exact fun _ => tableBranch0_17
  · exact fun _ => tableBranch0_18
  · exact fun _ => tableBranch0_19
  · exact fun _ => tableBranch0_20
private theorem tableBranch0_22 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x48000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 168) (by decide)
private theorem tableBranch0_23 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x88000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 180) (by decide)
private theorem tableBranch0_24 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x108000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 192) (by decide)
private theorem tableBranch0_25 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x408000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 202) (by decide)
private theorem tableBranch0_26 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x808000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 216) (by decide)
private theorem tableBranch0_21 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x8000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_22
  · exact fun _ => tableBranch0_23
  · exact fun _ => tableBranch0_24
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch0_25
  · exact fun _ => tableBranch0_26
private theorem tableBranch0_28 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x50000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 228) (by decide)
private theorem tableBranch0_29 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x90000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 236) (by decide)
private theorem tableBranch0_30 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x110000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 250) (by decide)
private theorem tableBranch0_31 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x210000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 260) (by decide)
private theorem tableBranch0_32 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x810000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 274) (by decide)
private theorem tableBranch0_27 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x10000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_28
  · exact fun _ => tableBranch0_29
  · exact fun _ => tableBranch0_30
  · exact fun _ => tableBranch0_31
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch0_32
private theorem tableBranch0_34 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x60000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 284) (by decide)
private theorem tableBranch0_35 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0xa0000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 294) (by decide)
private theorem tableBranch0_36 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x120000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 306) (by decide)
private theorem tableBranch0_37 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x220000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 316) (by decide)
private theorem tableBranch0_38 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x420000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 326) (by decide)
private theorem tableBranch0_39 : Included (enumerateRows 0 [5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x820000000) PlaneData.rootRow := by
  exact sectionFit_included (i := 336) (by decide)
private theorem tableBranch0_33 : Included (enumerateRows 0 [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x20000000) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_34
  · exact fun _ => tableBranch0_35
  · exact fun _ => tableBranch0_36
  · exact fun _ => tableBranch0_37
  · exact fun _ => tableBranch0_38
  · exact fun _ => tableBranch0_39
private theorem tableBranch0_0 : Included (enumerateRows 0 [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] 0x0) PlaneData.rootRow := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch0_1
  · exact fun _ => tableBranch0_8
  · exact fun _ => tableBranch0_14
  · exact fun _ => tableBranch0_21
  · exact fun _ => tableBranch0_27
  · exact fun _ => tableBranch0_33
theorem tableCoverage0 {x : Nat} (h : x ∈ catalogue 0) :
    ∃ i : Fin 344, PlaneData.rootRow i.val = x := tableBranch0_0 x h
private theorem tableBranch9_2 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x20100) (PlaneData.row false) := by
  exact sectionFit_included (i := 0) (by decide)
private theorem tableBranch9_3 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x40100) (PlaneData.row false) := by
  exact sectionFit_included (i := 10) (by decide)
private theorem tableBranch9_4 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x80100) (PlaneData.row false) := by
  exact sectionFit_included (i := 26) (by decide)
private theorem tableBranch9_5 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x100100) (PlaneData.row false) := by
  exact sectionFit_included (i := 38) (by decide)
private theorem tableBranch9_6 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x400100) (PlaneData.row false) := by
  exact sectionFit_included (i := 50) (by decide)
private theorem tableBranch9_1 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x100) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch9_2
  · exact fun _ => tableBranch9_3
  · exact fun _ => tableBranch9_4
  · exact fun _ => tableBranch9_5
  · exact fun _ => tableBranch9_6
private theorem tableBranch9_8 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x10200) (PlaneData.row false) := by
  exact sectionFit_included (i := 60) (by decide)
private theorem tableBranch9_9 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x20200) (PlaneData.row false) := by
  exact sectionFit_included (i := 70) (by decide)
private theorem tableBranch9_10 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x40200) (PlaneData.row false) := by
  exact sectionFit_included (i := 78) (by decide)
private theorem tableBranch9_11 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x80200) (PlaneData.row false) := by
  exact sectionFit_included (i := 90) (by decide)
private theorem tableBranch9_12 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x100200) (PlaneData.row false) := by
  exact sectionFit_included (i := 98) (by decide)
private theorem tableBranch9_13 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x400200) (PlaneData.row false) := by
  exact sectionFit_included (i := 108) (by decide)
private theorem tableBranch9_7 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x200) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_8
  · exact fun _ => tableBranch9_9
  · exact fun _ => tableBranch9_10
  · exact fun _ => tableBranch9_11
  · exact fun _ => tableBranch9_12
  · exact fun _ => tableBranch9_13
private theorem tableBranch9_15 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x10400) (PlaneData.row false) := by
  exact sectionFit_included (i := 116) (by decide)
private theorem tableBranch9_16 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x20400) (PlaneData.row false) := by
  exact sectionFit_included (i := 132) (by decide)
private theorem tableBranch9_17 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x80400) (PlaneData.row false) := by
  exact sectionFit_included (i := 144) (by decide)
private theorem tableBranch9_18 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x100400) (PlaneData.row false) := by
  exact sectionFit_included (i := 154) (by decide)
private theorem tableBranch9_19 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x400400) (PlaneData.row false) := by
  exact sectionFit_included (i := 164) (by decide)
private theorem tableBranch9_14 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x400) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_15
  · exact fun _ => tableBranch9_16
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch9_17
  · exact fun _ => tableBranch9_18
  · exact fun _ => tableBranch9_19
private theorem tableBranch9_21 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x10800) (PlaneData.row false) := by
  exact sectionFit_included (i := 176) (by decide)
private theorem tableBranch9_22 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x20800) (PlaneData.row false) := by
  exact sectionFit_included (i := 188) (by decide)
private theorem tableBranch9_23 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x40800) (PlaneData.row false) := by
  exact sectionFit_included (i := 196) (by decide)
private theorem tableBranch9_24 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x80800) (PlaneData.row false) := by
  exact sectionFit_included (i := 206) (by decide)
private theorem tableBranch9_25 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x100800) (PlaneData.row false) := by
  exact sectionFit_included (i := 214) (by decide)
private theorem tableBranch9_26 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x400800) (PlaneData.row false) := by
  exact sectionFit_included (i := 222) (by decide)
private theorem tableBranch9_20 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x800) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_21
  · exact fun _ => tableBranch9_22
  · exact fun _ => tableBranch9_23
  · exact fun _ => tableBranch9_24
  · exact fun _ => tableBranch9_25
  · exact fun _ => tableBranch9_26
private theorem tableBranch9_28 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x11000) (PlaneData.row false) := by
  exact sectionFit_included (i := 232) (by decide)
private theorem tableBranch9_29 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x21000) (PlaneData.row false) := by
  exact sectionFit_included (i := 242) (by decide)
private theorem tableBranch9_30 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x41000) (PlaneData.row false) := by
  exact sectionFit_included (i := 250) (by decide)
private theorem tableBranch9_31 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x81000) (PlaneData.row false) := by
  exact sectionFit_included (i := 262) (by decide)
private theorem tableBranch9_32 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x101000) (PlaneData.row false) := by
  exact sectionFit_included (i := 272) (by decide)
private theorem tableBranch9_33 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x401000) (PlaneData.row false) := by
  exact sectionFit_included (i := 280) (by decide)
private theorem tableBranch9_27 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x1000) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_28
  · exact fun _ => tableBranch9_29
  · exact fun _ => tableBranch9_30
  · exact fun _ => tableBranch9_31
  · exact fun _ => tableBranch9_32
  · exact fun _ => tableBranch9_33
private theorem tableBranch9_35 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x14000) (PlaneData.row false) := by
  exact sectionFit_included (i := 288) (by decide)
private theorem tableBranch9_36 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x24000) (PlaneData.row false) := by
  exact sectionFit_included (i := 300) (by decide)
private theorem tableBranch9_37 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x44000) (PlaneData.row false) := by
  exact sectionFit_included (i := 310) (by decide)
private theorem tableBranch9_38 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x84000) (PlaneData.row false) := by
  exact sectionFit_included (i := 320) (by decide)
private theorem tableBranch9_39 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x104000) (PlaneData.row false) := by
  exact sectionFit_included (i := 328) (by decide)
private theorem tableBranch9_40 : Included (enumerateRows 9 [3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x404000) (PlaneData.row false) := by
  exact sectionFit_included (i := 336) (by decide)
private theorem tableBranch9_34 : Included (enumerateRows 9 [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x4000) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_35
  · exact fun _ => tableBranch9_36
  · exact fun _ => tableBranch9_37
  · exact fun _ => tableBranch9_38
  · exact fun _ => tableBranch9_39
  · exact fun _ => tableBranch9_40
private theorem tableBranch9_0 : Included (enumerateRows 9 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13] 0x0) (PlaneData.row false) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch9_1
  · exact fun _ => tableBranch9_7
  · exact fun _ => tableBranch9_14
  · exact fun _ => tableBranch9_20
  · exact fun _ => tableBranch9_27
  · exact fun _ => tableBranch9_34
theorem tableCoverage9 {x : Nat} (h : x ∈ catalogue 9) :
    ∃ i : Fin 344, (PlaneData.row false) i.val = x := tableBranch9_0 x h
private theorem tableBranch14_2 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x20200) (PlaneData.row true) := by
  exact sectionFit_included (i := 0) (by decide)
private theorem tableBranch14_3 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x80200) (PlaneData.row true) := by
  exact sectionFit_included (i := 8) (by decide)
private theorem tableBranch14_4 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x100200) (PlaneData.row true) := by
  exact sectionFit_included (i := 16) (by decide)
private theorem tableBranch14_5 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x200200) (PlaneData.row true) := by
  exact sectionFit_included (i := 24) (by decide)
private theorem tableBranch14_6 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x400200) (PlaneData.row true) := by
  exact sectionFit_included (i := 34) (by decide)
private theorem tableBranch14_7 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x800200) (PlaneData.row true) := by
  exact sectionFit_included (i := 44) (by decide)
private theorem tableBranch14_1 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x200) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_2
  · exact fun _ => tableBranch14_3
  · exact fun _ => tableBranch14_4
  · exact fun _ => tableBranch14_5
  · exact fun _ => tableBranch14_6
  · exact fun _ => tableBranch14_7
private theorem tableBranch14_9 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x20800) (PlaneData.row true) := by
  exact sectionFit_included (i := 56) (by decide)
private theorem tableBranch14_10 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x80800) (PlaneData.row true) := by
  exact sectionFit_included (i := 64) (by decide)
private theorem tableBranch14_11 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x100800) (PlaneData.row true) := by
  exact sectionFit_included (i := 72) (by decide)
private theorem tableBranch14_12 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x200800) (PlaneData.row true) := by
  exact sectionFit_included (i := 82) (by decide)
private theorem tableBranch14_13 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x400800) (PlaneData.row true) := by
  exact sectionFit_included (i := 94) (by decide)
private theorem tableBranch14_14 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x800800) (PlaneData.row true) := by
  exact sectionFit_included (i := 102) (by decide)
private theorem tableBranch14_8 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x800) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_9
  · exact fun _ => tableBranch14_10
  · exact fun _ => tableBranch14_11
  · exact fun _ => tableBranch14_12
  · exact fun _ => tableBranch14_13
  · exact fun _ => tableBranch14_14
private theorem tableBranch14_16 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x21000) (PlaneData.row true) := by
  exact sectionFit_included (i := 112) (by decide)
private theorem tableBranch14_17 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x81000) (PlaneData.row true) := by
  exact sectionFit_included (i := 122) (by decide)
private theorem tableBranch14_18 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x101000) (PlaneData.row true) := by
  exact sectionFit_included (i := 130) (by decide)
private theorem tableBranch14_19 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x201000) (PlaneData.row true) := by
  exact sectionFit_included (i := 138) (by decide)
private theorem tableBranch14_20 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x401000) (PlaneData.row true) := by
  exact sectionFit_included (i := 148) (by decide)
private theorem tableBranch14_21 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x801000) (PlaneData.row true) := by
  exact sectionFit_included (i := 156) (by decide)
private theorem tableBranch14_15 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x1000) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_16
  · exact fun _ => tableBranch14_17
  · exact fun _ => tableBranch14_18
  · exact fun _ => tableBranch14_19
  · exact fun _ => tableBranch14_20
  · exact fun _ => tableBranch14_21
private theorem tableBranch14_23 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x22000) (PlaneData.row true) := by
  exact sectionFit_included (i := 168) (by decide)
private theorem tableBranch14_24 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x82000) (PlaneData.row true) := by
  exact sectionFit_included (i := 180) (by decide)
private theorem tableBranch14_25 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x102000) (PlaneData.row true) := by
  exact sectionFit_included (i := 190) (by decide)
private theorem tableBranch14_26 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x402000) (PlaneData.row true) := by
  exact sectionFit_included (i := 200) (by decide)
private theorem tableBranch14_27 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x802000) (PlaneData.row true) := by
  exact sectionFit_included (i := 212) (by decide)
private theorem tableBranch14_22 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x2000) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_23
  · exact fun _ => tableBranch14_24
  · exact fun _ => tableBranch14_25
  · exact pruneRow (by decide)
  · exact fun _ => tableBranch14_26
  · exact fun _ => tableBranch14_27
private theorem tableBranch14_29 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x24000) (PlaneData.row true) := by
  exact sectionFit_included (i := 228) (by decide)
private theorem tableBranch14_30 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x84000) (PlaneData.row true) := by
  exact sectionFit_included (i := 236) (by decide)
private theorem tableBranch14_31 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x104000) (PlaneData.row true) := by
  exact sectionFit_included (i := 246) (by decide)
private theorem tableBranch14_32 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x204000) (PlaneData.row true) := by
  exact sectionFit_included (i := 254) (by decide)
private theorem tableBranch14_33 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x404000) (PlaneData.row true) := by
  exact sectionFit_included (i := 266) (by decide)
private theorem tableBranch14_34 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x804000) (PlaneData.row true) := by
  exact sectionFit_included (i := 274) (by decide)
private theorem tableBranch14_28 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x4000) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_29
  · exact fun _ => tableBranch14_30
  · exact fun _ => tableBranch14_31
  · exact fun _ => tableBranch14_32
  · exact fun _ => tableBranch14_33
  · exact fun _ => tableBranch14_34
private theorem tableBranch14_36 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x28000) (PlaneData.row true) := by
  exact sectionFit_included (i := 284) (by decide)
private theorem tableBranch14_37 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x88000) (PlaneData.row true) := by
  exact sectionFit_included (i := 294) (by decide)
private theorem tableBranch14_38 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x108000) (PlaneData.row true) := by
  exact sectionFit_included (i := 306) (by decide)
private theorem tableBranch14_39 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x208000) (PlaneData.row true) := by
  exact sectionFit_included (i := 318) (by decide)
private theorem tableBranch14_40 : Included (enumerateRows 14 [4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x408000) (PlaneData.row true) := by
  exact sectionFit_included (i := 334) (by decide)
private theorem tableBranch14_35 : Included (enumerateRows 14 [2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x8000) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_36
  · exact fun _ => tableBranch14_37
  · exact fun _ => tableBranch14_38
  · exact fun _ => tableBranch14_39
  · exact fun _ => tableBranch14_40
  · exact pruneRow (by decide)
private theorem tableBranch14_0 : Included (enumerateRows 14 [1, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14] 0x0) (PlaneData.row true) := by
  apply coverFree (by decide)
  apply sixBranches
  · exact fun _ => tableBranch14_1
  · exact fun _ => tableBranch14_8
  · exact fun _ => tableBranch14_15
  · exact fun _ => tableBranch14_22
  · exact fun _ => tableBranch14_28
  · exact fun _ => tableBranch14_35
theorem tableCoverage14 {x : Nat} (h : x ∈ catalogue 14) :
    ∃ i : Fin 344, (PlaneData.row true) i.val = x := tableBranch14_0 x h
end MatchingRows

namespace PlaneData

theorem rowCovers (a : Bool) (x : Nat) :
    x ∈ MatchingRows.catalogue (if a then 14 else 9) → ∃ i : Fin 344, row a i.val = x := by
  cases a
  · exact MatchingRows.tableCoverage9
  · exact MatchingRows.tableCoverage14

theorem rootRowCovers (x : Nat) :
    x ∈ MatchingRows.catalogue 0 → ∃ i : Fin 344, rootRow i.val = x :=
  MatchingRows.tableCoverage0

end PlaneData

namespace PlaneData
private def pointChunk (a : Bool) (k : Nat) : Prop :=
  ∀ (i : Fin 8) (p : Fin 60), (row a (8 * k + i.val)).testBit p.val = (point a p.val).testBit (8 * k + i.val)
private instance (a : Bool) (k : Nat) : Decidable (pointChunk a k) := by unfold pointChunk; infer_instance
private theorem pc_false_0 : pointChunk false 0 := by decide
private theorem pc_false_1 : pointChunk false 1 := by decide
private theorem pc_false_2 : pointChunk false 2 := by decide
private theorem pc_false_3 : pointChunk false 3 := by decide
private theorem pc_false_4 : pointChunk false 4 := by decide
private theorem pc_false_5 : pointChunk false 5 := by decide
private theorem pc_false_6 : pointChunk false 6 := by decide
private theorem pc_false_7 : pointChunk false 7 := by decide
private theorem pc_false_8 : pointChunk false 8 := by decide
private theorem pc_false_9 : pointChunk false 9 := by decide
private theorem pc_false_10 : pointChunk false 10 := by decide
private theorem pc_false_11 : pointChunk false 11 := by decide
private theorem pc_false_12 : pointChunk false 12 := by decide
private theorem pc_false_13 : pointChunk false 13 := by decide
private theorem pc_false_14 : pointChunk false 14 := by decide
private theorem pc_false_15 : pointChunk false 15 := by decide
private theorem pc_false_16 : pointChunk false 16 := by decide
private theorem pc_false_17 : pointChunk false 17 := by decide
private theorem pc_false_18 : pointChunk false 18 := by decide
private theorem pc_false_19 : pointChunk false 19 := by decide
private theorem pc_false_20 : pointChunk false 20 := by decide
private theorem pc_false_21 : pointChunk false 21 := by decide
private theorem pc_false_22 : pointChunk false 22 := by decide
private theorem pc_false_23 : pointChunk false 23 := by decide
private theorem pc_false_24 : pointChunk false 24 := by decide
private theorem pc_false_25 : pointChunk false 25 := by decide
private theorem pc_false_26 : pointChunk false 26 := by decide
private theorem pc_false_27 : pointChunk false 27 := by decide
private theorem pc_false_28 : pointChunk false 28 := by decide
private theorem pc_false_29 : pointChunk false 29 := by decide
private theorem pc_false_30 : pointChunk false 30 := by decide
private theorem pc_false_31 : pointChunk false 31 := by decide
private theorem pc_false_32 : pointChunk false 32 := by decide
private theorem pc_false_33 : pointChunk false 33 := by decide
private theorem pc_false_34 : pointChunk false 34 := by decide
private theorem pc_false_35 : pointChunk false 35 := by decide
private theorem pc_false_36 : pointChunk false 36 := by decide
private theorem pc_false_37 : pointChunk false 37 := by decide
private theorem pc_false_38 : pointChunk false 38 := by decide
private theorem pc_false_39 : pointChunk false 39 := by decide
private theorem pc_false_40 : pointChunk false 40 := by decide
private theorem pc_false_41 : pointChunk false 41 := by decide
private theorem pc_false_42 : pointChunk false 42 := by decide
private theorem pc_false : ∀ k : Fin 43, pointChunk false k.val := Fin.cases pc_false_0 (Fin.cases pc_false_1 (Fin.cases pc_false_2 (Fin.cases pc_false_3 (Fin.cases pc_false_4 (Fin.cases pc_false_5 (Fin.cases pc_false_6 (Fin.cases pc_false_7 (Fin.cases pc_false_8 (Fin.cases pc_false_9 (Fin.cases pc_false_10 (Fin.cases pc_false_11 (Fin.cases pc_false_12 (Fin.cases pc_false_13 (Fin.cases pc_false_14 (Fin.cases pc_false_15 (Fin.cases pc_false_16 (Fin.cases pc_false_17 (Fin.cases pc_false_18 (Fin.cases pc_false_19 (Fin.cases pc_false_20 (Fin.cases pc_false_21 (Fin.cases pc_false_22 (Fin.cases pc_false_23 (Fin.cases pc_false_24 (Fin.cases pc_false_25 (Fin.cases pc_false_26 (Fin.cases pc_false_27 (Fin.cases pc_false_28 (Fin.cases pc_false_29 (Fin.cases pc_false_30 (Fin.cases pc_false_31 (Fin.cases pc_false_32 (Fin.cases pc_false_33 (Fin.cases pc_false_34 (Fin.cases pc_false_35 (Fin.cases pc_false_36 (Fin.cases pc_false_37 (Fin.cases pc_false_38 (Fin.cases pc_false_39 (Fin.cases pc_false_40 (Fin.cases pc_false_41 (Fin.cases pc_false_42 (fun q => Fin.elim0 q)))))))))))))))))))))))))))))))))))))))))))
private theorem pc_true_0 : pointChunk true 0 := by decide
private theorem pc_true_1 : pointChunk true 1 := by decide
private theorem pc_true_2 : pointChunk true 2 := by decide
private theorem pc_true_3 : pointChunk true 3 := by decide
private theorem pc_true_4 : pointChunk true 4 := by decide
private theorem pc_true_5 : pointChunk true 5 := by decide
private theorem pc_true_6 : pointChunk true 6 := by decide
private theorem pc_true_7 : pointChunk true 7 := by decide
private theorem pc_true_8 : pointChunk true 8 := by decide
private theorem pc_true_9 : pointChunk true 9 := by decide
private theorem pc_true_10 : pointChunk true 10 := by decide
private theorem pc_true_11 : pointChunk true 11 := by decide
private theorem pc_true_12 : pointChunk true 12 := by decide
private theorem pc_true_13 : pointChunk true 13 := by decide
private theorem pc_true_14 : pointChunk true 14 := by decide
private theorem pc_true_15 : pointChunk true 15 := by decide
private theorem pc_true_16 : pointChunk true 16 := by decide
private theorem pc_true_17 : pointChunk true 17 := by decide
private theorem pc_true_18 : pointChunk true 18 := by decide
private theorem pc_true_19 : pointChunk true 19 := by decide
private theorem pc_true_20 : pointChunk true 20 := by decide
private theorem pc_true_21 : pointChunk true 21 := by decide
private theorem pc_true_22 : pointChunk true 22 := by decide
private theorem pc_true_23 : pointChunk true 23 := by decide
private theorem pc_true_24 : pointChunk true 24 := by decide
private theorem pc_true_25 : pointChunk true 25 := by decide
private theorem pc_true_26 : pointChunk true 26 := by decide
private theorem pc_true_27 : pointChunk true 27 := by decide
private theorem pc_true_28 : pointChunk true 28 := by decide
private theorem pc_true_29 : pointChunk true 29 := by decide
private theorem pc_true_30 : pointChunk true 30 := by decide
private theorem pc_true_31 : pointChunk true 31 := by decide
private theorem pc_true_32 : pointChunk true 32 := by decide
private theorem pc_true_33 : pointChunk true 33 := by decide
private theorem pc_true_34 : pointChunk true 34 := by decide
private theorem pc_true_35 : pointChunk true 35 := by decide
private theorem pc_true_36 : pointChunk true 36 := by decide
private theorem pc_true_37 : pointChunk true 37 := by decide
private theorem pc_true_38 : pointChunk true 38 := by decide
private theorem pc_true_39 : pointChunk true 39 := by decide
private theorem pc_true_40 : pointChunk true 40 := by decide
private theorem pc_true_41 : pointChunk true 41 := by decide
private theorem pc_true_42 : pointChunk true 42 := by decide
private theorem pc_true : ∀ k : Fin 43, pointChunk true k.val := Fin.cases pc_true_0 (Fin.cases pc_true_1 (Fin.cases pc_true_2 (Fin.cases pc_true_3 (Fin.cases pc_true_4 (Fin.cases pc_true_5 (Fin.cases pc_true_6 (Fin.cases pc_true_7 (Fin.cases pc_true_8 (Fin.cases pc_true_9 (Fin.cases pc_true_10 (Fin.cases pc_true_11 (Fin.cases pc_true_12 (Fin.cases pc_true_13 (Fin.cases pc_true_14 (Fin.cases pc_true_15 (Fin.cases pc_true_16 (Fin.cases pc_true_17 (Fin.cases pc_true_18 (Fin.cases pc_true_19 (Fin.cases pc_true_20 (Fin.cases pc_true_21 (Fin.cases pc_true_22 (Fin.cases pc_true_23 (Fin.cases pc_true_24 (Fin.cases pc_true_25 (Fin.cases pc_true_26 (Fin.cases pc_true_27 (Fin.cases pc_true_28 (Fin.cases pc_true_29 (Fin.cases pc_true_30 (Fin.cases pc_true_31 (Fin.cases pc_true_32 (Fin.cases pc_true_33 (Fin.cases pc_true_34 (Fin.cases pc_true_35 (Fin.cases pc_true_36 (Fin.cases pc_true_37 (Fin.cases pc_true_38 (Fin.cases pc_true_39 (Fin.cases pc_true_40 (Fin.cases pc_true_41 (Fin.cases pc_true_42 (fun q => Fin.elim0 q)))))))))))))))))))))))))))))))))))))))))))
theorem pointExact (a : Bool) (i : Fin 344) (p : Fin 60) :
    (row a i.val).testBit p.val = (point a p.val).testBit i.val := by
  let k : Fin 43 := ⟨i.val / 8, by omega⟩
  let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have all : pointChunk a k.val := by cases a <;> first | exact pc_false k | exact pc_true k
  have h := all j p
  have e : 8*k.val + j.val = i.val := by dsimp [k,j]; omega
  rwa [e] at h
end PlaneData

namespace PlaneData

theorem good_at_root
    (xs c d : List Nat) (bounds : ∀ i ∈ xs, i < 344)
    (hc : MatchingRows.legal 9 c) (hd : MatchingRows.legal 14 d)
    (rc : ∀ i ∈ xs, ∀ x ∈ c, MatchingRows.thin (rootRow i &&& x))
    (rd : ∀ i ∈ xs, ∀ x ∈ d, MatchingRows.thin (rootRow i &&& x))
    (cd : ∀ x ∈ c, ∀ y ∈ d, MatchingRows.thin (x &&& y)) :
    ∃ W, EC.Family tables W ∧ EC.Good tables W (init xs) :=
  good_at_root_of_tables pointExact rowCovers xs c d bounds hc hd rc rd cd


end PlaneData

namespace PlaneCases

theorem rejected (k : Fin 1013) : ¬ MatchingRows.Orbit.Extends (factor k.val) 9 14 :=
  forbidden_if_checked PlaneData.good_at_root k (cert k.val) (allChecked k)

end PlaneCases

namespace MatchingRows.Orbit

def inverse (s : Action) : Action := ⟨s.inverseVertices, s.vertices, s.inverseGroups, s.groups,
  s.inversePoints, s.points⟩

theorem inverse_mask (s : Action) (hs : Valid s) (x : Nat)
    (low : ∀ i, x.testBit i = true → i < 60) :
    maskImage (inverse s) (maskImage s x) = x := by
  apply Nat.eq_of_testBit_eq
  intro pos
  apply Bool.eq_iff_iff.mpr
  rw [image_bits]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i,hi,he⟩ := (image_bits ..).mp hy
    have eq : map60 s.points i = y := Fin.ext he
    subst y
    change x.testBit (map60 s.inversePoints (map60 s.points i)).val = true
    simpa only [(hs.2.1 i).1] using hi
  · intro hx
    let i : Fin 60 := ⟨pos, low pos hx⟩
    refine ⟨map60 s.points i, (image_bits ..).mpr ⟨i,hx,rfl⟩, ?_⟩
    exact congrArg Fin.val (hs.2.1 i).1

theorem inverse_factor (s : Action) (hs : Valid s) {g : Nat} {f : List Nat} (hf : legal g f) :
    factorImage (inverse s) (factorImage s f) = f := by
  apply sorted_eq_of_perm _ hf.2.1
  have p := (sorted_perm (f.map (maskImage s))).map (maskImage (inverse s))
  change ((factorImage s f).map (maskImage (inverse s))).Perm
    ((f.map (maskImage s)).map (maskImage (inverse s))) at p
  rw [List.map_map] at p
  have hsame : f.map ((maskImage (inverse s)) ∘ (maskImage s)) = f := by
    calc
      _ = f.map id := by
        apply List.map_congr_left
        intro z hz
        apply inverse_mask s hs
        intro i hi
        have hbit := (fold_or_bits f i).mpr ⟨z,hz,hi⟩
        rw [hf.2.2.1] at hbit
        exact allowed_lt hbit
      _ = f := List.map_id f
  rwa [hsame] at p

end MatchingRows.Orbit

namespace MatchingRows.Orbit.Separated

def allSurvivors : List (List Nat) := [
  [1273269093138432,9306824830353408,20301537448296448,72629617646632960,432417033590669312,616993221980979200],
  [1273269093138432,9306824830353408,22526936500666368,72164248947523584,432908790166192128,614741435052195840],
  [1284797053796352,9087468166971392,108649418353278976,166633324859621376,290517669591908352,576748826564493312],
  [1302406151274496,5075625383559168,81082531574710272,162411132563226624,326512073586507776,576537735330791424],
  [1302925842317312,4592119440211968,20277210636091392,81628019331956736,324263743049433088,720857486290059264],
  [1302925842317312,27026150563774464,40541776871686144,72147762614894592,291045402407337984,720857486290059264],
  [1412881568497664,2825762130362368,27162886350569472,148689259660836864,324276907124195328,648553807755608064],
  [1414006447276032,5075625383559168,38422435174809600,81082531574710272,306280510953357312,720646395056357376],
  [1425525952217088,2358469755666432,18161735483523072,108095358982160384,297800598441426944,725079815975075840],
  [1427170522038272,2850217875472384,81205633927348224,162138537330737152,324264672893075456,581035272041398272],
  [1695464244117504,2551150981152768,108227231658016768,144195454840602624,315252524762267648,580999678103912448],
  [1695464244117504,38298335316017152,72234617624592384,144405768416788480,315252524762267648,581034794226286592],
  [1724592846536704,4593764010033152,108096288825802752,162270410006593536,297242145318764544,578994303582339072],
  [2332081879252992,5073155307601920,18190872541659136,145522666172841984,297255446782148608,684547281906565120],
  [2332081879252992,9165808370450432,18302472837660672,149181815033167872,289392044562972672,684547281906565120],
  [2341968625532928,5102013259972608,36175049278881792,81073761251491840,450360033620787200,577868678553403392],
  [2358469755666432,9298054507134976,18161735483523072,148636663373889536,324822196172095488,649644385297760256],
  [2410422082732032,9086948475928576,18302479179448320,108649412011491328,289392564254015488,725079678586454016],
  [2410422082732032,18306872930992128,40537902811185152,73218850249768960,297801076256538624,720646380258852864],
  [2412345758318592,9574830990950400,22553324377079808,72137861071110144,433471567230402560,612771575162208256],
  [2428031180210176,9579512303976448,40550130700517376,162411138905014272,288306245138382848,649646446361968640],
  [2428031180210176,40542296562728960,72147756273106944,162411138905014272,289919777378402304,585472504290607104],
  [2544304333520896,4579475056492544,36187678865096704,145804123969683456,306280100800757760,657525821564518400],
  [2551150981152768,27030535859601408,108227231658016768,148690257166991360,288799925389492224,577622403534815232],
  [2823838454775808,36328422561021952,73218850249768960,148760625844060160,306251373895221248,585538393585221632],
  [2823838454775808,36328422561021952,81135265250279424,148760625844060160,306251373895221248,577621978584711168],
  [2823838454775808,40536966625755136,73219786435198976,162270395209089024,288320540433711104,585749977431539712],
  [2823838454775808,40537902811185152,73218850249768960,162270395209089024,288320540433711104,585749977431539712],
  [2825762130362368,22659286991634432,73218850249768960,144414538740006912,324264672893075456,585538393585221632],
  [2850217875472384,18305222019383296,81135265250279424,148760625844060160,324276907124195328,577593266476679168],
  [2850226331189248,18305222019383296,40537902811185152,145381928818704384,288320540433711104,657525684175896576],
  [2850226331189248,18305222019383296,108104129305378816,148760625844060160,289362907504836608,585538393585221632],
  [2850226331189248,18306872930992128,40537902811185152,145381928818704384,288318889522102272,657525684175896576],
  [2850226331189248,22659286991634432,108104129305378816,144406560871809024,289362907504836608,585538393585221632],
  [4579475056492544,36601095237140480,73218850249768960,144273809841586176,308498774588653568,585749499616428032],
  [4580599935270912,9298574198177792,20407022247739392,72656011864834048,324277317276794880,721701979067252736],
  [4580599935270912,20301528992579584,81206631433502720,144687226213629952,324277317276794880,577868200738291712],
  [4583868808036352,36328422561021952,73218850249768960,162270395209089024,291047326082924544,585472641679228928],
  [4583868808036352,36328422561021952,73748644129406976,162270395209089024,290517532203286528,585472641679228928],
  [4583868808036352,38843624363917312,72233825169571840,145258834921783296,306251373895221248,585749977431539712],
  [4583868808036352,38843624363917312,73218850249768960,144273809841586176,306251373895221248,585749977431539712],
  [4592119440211968,27162408535457792,72631541322219520,145523663678996480,324263743049433088,578748028563750912],
  [4593764010033152,18305222019383296,108649418353278976,145382926324858880,290517532203286528,585472641679228928],
  [4610256684449792,18305222019383296,38843624363917312,144273809841586176,289362907504836608,657525684175896576],
  [4610256684449792,18305222019383296,108104129305378816,145381928818704384,291047326082924544,585472641679228928],
  [4610256684449792,20547751146160128,36601095237140480,144273809841586176,289362907504836608,657525684175896576],
  [4610256684449792,27030960809705472,108104129305378816,145381928818704384,291047326082924544,576746902888906752],
  [4664132687101952,9083074415427584,20275149571883008,72656005523046400,433471567230402560,612771575162208256],
  [4680105670475776,9574839446667264,36320171928846336,73203293760782336,308496713524445184,720646380258852864],
  [4680625361518592,9293381649825792,36601110034644992,145258826466066432,308498774588653568,648588786489360384],
  [4680625361518592,18305222019383296,38843624363917312,145258834921783296,288307376358948864,657525821564518400],
  [5102013259972608,9153451548213248,36319652237803520,73201232696573952,450360033620787200,578785121226719232],
  [9087468166971392,40550547194904576,73218850249768960,162270410006593536,291047326082924544,576746902888906752],
  [9298574198177792,22524603813330944,38843632819634176,72216201274589184,288336513417084928,721701979067252736],
  [9574839446667264,18305222019383296,38421437668655104,73219786435198976,288320540433711104,725079678586454016],
  [9579512303976448,22522542749122560,38562175022792704,144273795044081664,288337033108127744,649646446361968640],
  [18190887339163648,40550130700517376,81073898640113664,145804115513966592,288306245138382848,578996227257925632],
  [18302479179448320,38298343771734016,81205633927348224,144687211416125440,289392564254015488,581035272041398272],
  [18305222019383296,38298335316017152,73748644129406976,148759628337905664,288337033108127744,585472641679228928],
  [18305222019383296,38843624363917312,72233825169571840,148690257166991360,289376071579598848,585472504290607104],
  [18305222019383296,38843624363917312,73218850249768960,148760625844060160,288320540433711104,585472641679228928],
  [18305222019383296,38843632819634176,72147762614894592,148760625844060160,297242282707386368,577621978584711168],
  [18305222019383296,40536966625755136,73219786435198976,144273809841586176,291047326082924544,585538393585221632],
  [18305222019383296,40536966625755136,81206631433502720,145804115513966592,288320540433711104,578748028563750912],
  [18305222019383296,40537902811185152,72233825169571840,145258834921783296,291047326082924544,585538393585221632],
  [18305222019383296,40537902811185152,73218850249768960,144273809841586176,291047326082924544,585538393585221632],
  [18305222019383296,40537902811185152,73748644129406976,144273809841586176,290517532203286528,585538393585221632],
  [18305222019383296,40537902811185152,81135265250279424,144273809841586176,291047326082924544,577621978584711168],
  [18306872930992128,38843624363917312,73218850249768960,148760625844060160,288318889522102272,585472641679228928],
  [20277210636091392,36315778177302528,81628019331956736,148759628337905664,289374010515390464,576566857591422976],
  [20407022247739392,36315771835514880,72656011864834048,148627755662049280,289376071579598848,585538871400333312],
  [20547751146160128,36601095237140480,73218850249768960,148760625844060160,288320540433711104,585472641679228928],
  [20547751146160128,40542296562728960,73218850249768960,144273809841586176,288799925389492224,585538871400333312],
  [20549873531092992,36187693662601216,73746521744474112,144195454840602624,297242282707386368,580999678103912448],
  [22524603813330944,36187693662601216,73218850249768960,144406560871809024,291045402407337984,585538393585221632],
  [22528997564874752,36187678865096704,72164255289311232,145804123969683456,297242145318764544,578994303582339072],
  [22528997564874752,38421437668655104,72164255289311232,144414532398219264,297801076256538624,577591205412470784],
  [22553740871467008,38298343771734016,73325332555366400,144687211416125440,288307376358948864,585749499616428032],
  [22658809176522752,36601110034644992,81136262756433920,145258826466066432,290517669591908352,576748826564493312],
  [22658809176522752,38289564992798720,81136262756433920,144414538740006912,288829062447628288,577593266476679168],
  [22659286991634432,38843624363917312,73218850249768960,144406560871809024,288320540433711104,585472641679228928],
  [27030960809705472,36315778177302528,73218850249768960,144273795044081664,291047326082924544,581034794226286592],
  [27030960809705472,38843624363917312,73218850249768960,148760625844060160,288320540433711104,576746902888906752],
  [27162408535457792,40537902811185152,73218850249768960,144687226213629952,288318889522102272,578996227257925632],
  [27162886350569472,36320171928846336,73203293760782336,148689259660836864,288798001713905664,578747891175129088],
  [27303145889595392,40550547194904576,72138992291676160,145382926324858880,288798001713905664,578747891175129088]]

def chosen9 : Action := ⟨0x2a7194dce85b630,0x6873da5c2491eb0,0x912560ac37bd48e,0x3748e15ab26cd9,0x30b52e4605b1da3e303a25f93f74f3c9fd359e5266a2956f361efa4aa29eb2d92b41821a71d65b1421001c60c1,0x658b31ab3925a27d3073849341679f8e0891cae6b699428b20c24eb75779a57dcfaef6fbe9584d0c21c5046004⟩

set_option maxHeartbeats 4000000 in
theorem chosen9_valid : Valid chosen9 ∧ ToZero chosen9 9 := by decide +kernel

def chosen14 : Action := ⟨0xedcb85a72941630,0xedcb85a72941630,0x1526937ac48bde,0x1526937ac48bde,0xefad74a68e78ce7c70be55d6553df6ca6b948e285f8113ce34930bb6cae4a9278a75c6d96106881c60c1142100,0xefad74a68e78ce7c70be55d6553df6ca6b948e285f8113ce34930bb6cae4a9278a75c6d96106881c60c1142100⟩

set_option maxHeartbeats 4000000 in
theorem chosen14_valid : Valid chosen14 ∧ ToZero chosen14 14 := by decide +kernel

def allAt (g : Nat) : List (List Nat) :=
  if g = 0 then allSurvivors else
    allSurvivors.map (factorImage (inverse (if g = 9 then chosen9 else chosen14)))

theorem inverse_mem (s : Action) {g : Fin 15} (h : Valid s ∧ ToZero s g)
    (cover : ∀ f, Viable 0 f → f ∈ allSurvivors) {f : List Nat} (hf : Viable g.val f) :
    f ∈ allSurvivors.map (factorImage (inverse s)) :=
  List.mem_map.mpr ⟨_, cover _ (viable_zero s h.1 g h.2 f hf), inverse_factor s h.1 hf.1⟩

theorem at_mem (g : Fin 15) (hg : g.val ∈ [0,9,14]) (f : List Nat)
    (cover : ∀ f, Viable 0 f → f ∈ allSurvivors) (hv : Viable g.val f) : f ∈ allAt g.val := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with h|h|h
  · have eq : g = 0 := Fin.ext h
    subst g
    exact cover f hv
  · have eq : g = 9 := Fin.ext h
    subst g
    exact inverse_mem chosen9 chosen9_valid cover hv
  · have eq : g = 14 := Fin.ext h
    subst g
    exact inverse_mem chosen14 chosen14_valid cover hv
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def c0_0 : List Action := [
  ⟨0xedcba9876543210, 0xedcba9876543210, 0xedcba9876543210, 0xedcba9876543210, 0xefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040, 0xefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040⟩,
  ⟨0xe47b589c6ad3210, 0xe47b589c6ad3210, 0xeabcd9341278560, 0xeabcd9341278560, 0x86fa65d5fdee9b28b0eb4b5eae4e609f3e2a8f1ee8dac7586d969c5d15535125903cb34938a308002043106147, 0x86fa65d5fdee9b28b0eb4b5eae4e609f3e2a8f1ee8dac7586d969c5d15535125903cb34938a308002043106147⟩,
  ⟨0xb9aecd453786210, 0xb9aecd453786210, 0xeabcd9785634120, 0xeabcd9785634120, 0xdf9eb8ef68608a39a7a686da75cbeec31958cb3d747d9aeab6c7a45545d64504d234c3ce2482ca105187001083, 0xdf9eb8ef68608a39a7a686da75cbeec31958cb3d747d9aeab6c7a45545d64504d234c3ce2482ca105187001083⟩,
  ⟨0xb85e74da3c96210, 0xb85e74da3c96210, 0xedcba9432187650, 0xedcba9432187650, 0xd69be585fee8c63ce7e606d9758eb4c22e1cca6deed9aae4b5eb2a5535d15905123493cb30838a0c10801c5184, 0xd69be585fee8c63ce7e606d9758eb4c22e1cca6deed9aae4b5eb2a5535d15905123493cb30838a0c10801c5184⟩,
  ⟨0x69c3ad47e58b210, 0x69c3ad47e58b210, 0x9acbde123456780, 0x9acbde123456780, 0x69cab8b367a2823bb0631b777799269e8969cb46737f5afa6fb86f4944164574d528e20c2cf24d106147002043, 0x69cab8b367a2823bb0631b777799269e8969cb46737f5afa6fb86f4944164574d528e20c2cf24d106147002043⟩,
  ⟨0x687354dcea9b210, 0x687354dcea9b210, 0x9dbcae658721430, 0x9dbcae658721430, 0x65892579fb31a23d30722b75769ab39e0e39cae6a6db7aef6e1efa49341159751528b20938f30d0c20401c6144, 0x65892579fb31a23d30722b75769ab39e0e39cae6a6db7aef6e1efa49341159751528b20938f30d0c20401c6144⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_0 : ∀ s ∈ c0_0, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_1 : List Action := [
  ⟨0x3da6c985b74e210, 0x3da6c985b74e210, 0x9dbcae214365870, 0x9dbcae214365870, 0xb2a7386b6673d32a279266fbafa631c2e96f8e07a27e1779b77d694164944d545720c28e24d2cf1c51840c1080, 0xb2a7386b6673d32a279266fbafa631c2e96f8e07a27e1779b77d694164944d545720c28e24d2cf1c51840c1080⟩,
  ⟨0x3456789abcde210, 0x3456789abcde210, 0x9acbde567812340, 0x9acbde567812340, 0x7a462565f6a6bb2827ab36e1aef722c34e3a8e8b31dbb769b75df941149351559720928b30d38f001083105187, 0x7a462565f6a6bb2827ab36e1aef722c34e3a8e8b31dbb769b75df941149351559720928b30d38f001083105187⟩,
  ⟨0xba9edc786453120, 0xba9edc786453120, 0xecdab9786534210, 0xecdab9786534210, 0xe77ef6eb8beec70cf2d74aeab6c8608e27de9e6a689646da75c61934c3ce2ca2485545d64d24501441c6083001, 0xe77ef6eb8beec70cf2d74aeab6c8608e27de9e6a689646da75c61934c3ce2ca2485545d64d24501441c6083001⟩,
  ⟨0xb58e47c96da3120, 0xb58e47c96da3120, 0xebadc9431287560, 0xebadc9431287560, 0xa7585fbe5eb48b09b2deeae4b5eee88f1dac9f3e60e2a6d975871a3493cb38a3085535d15125900430021841c5, 0xa7585fbe5eb48b09b2deeae4b5eee88f1dac9f3e60e2a6d975871a3493cb38a3085535d15125900430021841c5⟩,
  ⟨0xecdb9a543876120, 0xecdb9a543876120, 0xebadc9875643120, 0xebadc9875643120, 0xebbdf6e78a689a78a386075c6dad74cb37d9c31bee958b6caea91e3ce34c2482ca5d65544504d21871050400c2, 0xebbdf6e78a689a78a386075c6dad74cb37d9c31bee958b6caea91e3ce34c2482ca5d65544504d21871050400c2⟩,
  ⟨0xe74b85ad39c6120, 0xe74b85ad39c6120, 0xecdab9342178650, 0xecdab9342178650, 0xbe1d5fa65e60ce7c63ee87586d9deeca6d9ac22eb4e1cb5eae4aac3cb34930838a5d15535905120800c1147106, 0xbe1d5fa65e60ce7c63ee87586d9deeca6d9ac22eb4e1cb5eae4aac3cb34930838a5d15535905120800c1147106⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_1 : ∀ s ∈ c0_1, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_2 : List Action := [
  ⟨0x3ad69c74e85b120, 0x6c93da58b47e120, 0x9cadbe213465780, 0x9bdace124356870, 0xaac6b6738631bb08237a2779b77673cb47f59e89269696fbafabe120c28e2cf24d4164944574d51471060800c1, 0x71ab36ab8926a27d32673afa6fb7a28e07e1c2e63196fb77779a7528e20c24d2cf4944164d54571841c5043002⟩,
  ⟨0x354687cde9ab120, 0x678345a9bdce120, 0x9bdace568712430, 0x9cadbe657821340, 0x91e65f625722d30a23b31769b756a6caedb79e0ab3e396e1aefebb20928b38f30d4114935975150400c2187105, 0x61979f925ab3827bb26a6aef6e1b318e8dbbc34722e3ab75769e7728b20930d38f4934115155970830011441c6⟩,
  ⟨0x6c93da58b47e120, 0x3ad69c74e85b120, 0x9bdace124356870, 0x9cadbe213465780, 0x71ab36ab8926a27d32673afa6fb7a28e07e1c2e63196fb77779a7528e20c24d2cf4944164d54571841c5043002, 0xaac6b6738631bb08237a2779b77673cb47f59e89269696fbafabe120c28e2cf24d4164944574d51471060800c1⟩,
  ⟨0x678345a9bdce120, 0x354687cde9ab120, 0x9cadbe657821340, 0x9bdace568712430, 0x61979f925ab3827bb26a6aef6e1b318e8dbbc34722e3ab75769e7728b20930d38f4934115155970830011441c6, 0x91e65f625722d30a23b31769b756a6caedb79e0ab3e396e1aefebb20928b38f30d4114935975150400c2187105⟩,
  ⟨0xdec876ba9534201, 0xdec876ba9534201, 0xdecb9a867542310, 0xdecb9a867542310, 0xd74c70b2defabebe78ceadb7caea299649e675c6586da8e27de8605974d25544111c60c21440403ce2ca34c248, 0xd74c70b2defabebe78ceadb7caea299649e675c6586da8e27de8605974d25544111c60c21440403ce2ca34c248⟩,
  ⟨0xd3a85b6c97e4201, 0x4e79c6b58a3d201, 0xd9bcea241368570, 0xaebc9d314275860, 0x673a27edbb2a92b738d3ad9aca6c5896fc2e779d69b778e07e17a25904d54945d11c50c118408020c24d28e2cf, 0xdee8b07ad86feaba659a47f5cb4839e2a9f375869c6d98f1dacee84575125534160021060431473cb38a349308⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_2 : ∀ s ∈ c0_2, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_3 : List Action := [
  ⟨0x9ba453ecd768201, 0x867dce354ab9201, 0xaebc9d758631420, 0xd9bcea685724130, 0x8609a769bdf9a5deb889cdbb8e8baf958c31aea7a4b6ccb37d9d745154505d649310500118708334c2483ce2ca, 0xb31d30d6d65871d925a297de8e2ceae399e0aefefa6e1caedb76a64d25974115540c21c604014428b38f20930d⟩,
  ⟨0x96c47e3ad5b8201, 0x96c47e3ad5b8201, 0xa9cbed132457680, 0xa9cbed132457680, 0x7a2bb0ded69c61dab8839dac8f19a49699e8afa86f6fbcb47f567351245741655310600214704328e2cf20c24d, 0x7a2bb0ded69c61dab8839dac8f19a49699e8afa86f6fbcb47f567351245741655310600214704328e2cf20c24d⟩,
  ⟨0x8b5da3e74c69201, 0x8b5da3e74c69201, 0xdecb9a423186750, 0xdecb9a423186750, 0xee8ce765bd69e5dbe5c587e18e0d3ae1cc22ae4b2ab5eca6d9adee4d55905d14940c11c50801843493083cb38a, 0xee8ce765bd69e5dbe5c587e18e0d3ae1cc22ae4b2ab5eca6d9adee4d55905d14940c11c50801843493083cb38a⟩,
  ⟨0x867dce354ab9201, 0x9ba453ecd768201, 0xd9bcea685724130, 0xaebc9d758631420, 0xb31d30d6d65871d925a297de8e2ceae399e0aefefa6e1caedb76a64d25974115540c21c604014428b38f20930d, 0x8609a769bdf9a5deb889cdbb8e8baf958c31aea7a4b6ccb37d9d745154505d649310500118708334c2483ce2ca⟩,
  ⟨0x4e79c6b58a3d201, 0xd3a85b6c97e4201, 0xaebc9d314275860, 0xd9bcea241368570, 0xdee8b07ad86feaba659a47f5cb4839e2a9f375869c6d98f1dacee84575125534160021060431473cb38a349308, 0x673a27edbb2a92b738d3ad9aca6c5896fc2e779d69b778e07e17a25904d54945d11c50c118408020c24d28e2cf⟩,
  ⟨0x4359ab678ced201, 0x4359ab678ced201, 0xa9cbed576813240, 0xa9cbed576813240, 0x6a682785b7a4aab625baf7d9cb389ce3ac34769df9b758e8dbbb314505154935d600110508318720930d28b38f, 0x6a682785b7a4aab625baf7d9cb389ce3ac34769df9b758e8dbbb314505154935d600110508318720930d28b38f⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_3 : ∀ s ∈ c0_3, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_4 : List Action := [
  ⟨0x876decab9354021, 0xab9786edc435102, 0xdce9ba687524310, 0xceda9b768532410, 0xc6cd6dd30ceae78bebefacaedb765875c6da964a299e67de8e28210c21c61440404d25975544112ca3ce30d209, 0xbeecf2aabe77d6def6c6ce3ac348217de8e26da61975c9e6964a6830d2ca3ce2091440831c60015544d25d6450⟩,
  ⟨0x85bd3ac69e74021, 0x5b8c96e47d3a102, 0xdb9eca421386570, 0xbead9c413285760, 0xa3b65bce7d3a73892bb2aca6d9ad69779b7796fc58c2e7e18e089e0c11c51840804d55904945d124d20c38a3cb, 0xeb49b292ba75ded85f89e96fc2ea3bdac8f16d971a7589f3e2ae6024d38a3cb20c0431840021c55535125d1590⟩,
  ⟨0x47e96ca3db58021, 0xc6958b3da4e7102, 0xac9ebd312475680, 0xb9daec142358670, 0xbb77ad8b0839ab861d69c8f1dac86fafa6fb9699a49e87f5cb4cd90021061470434575124165532cf28e308349, 0x926d32eab71a65bb36a3be2a9f389e7e18e0b77a75779c2e96f63138a24d20c3cb1840431c50024944d5416457⟩,
  ⟨0x4539baced678021, 0x768a9b345dec102, 0xabe9cd578613420, 0xc9adeb675823140, 0x99a85b82789ceb8a5ddf98e8dbb7a4aeab6c958bafc317d9cb3d350011051870834505155d649324834c38f28b, 0xab3bb2beb61969b79f8219649e6c6cdbb8e8b75e77769c34e3a7222ca30d2093ce0831440011c6493515411597⟩,
  ⟨0xdce867534ba9021, 0xced543b9a867102, 0xdb9eca865742130, 0xbead9c857641320, 0xd35b2dc70a2992571d6588e27deefaaef6e1e39cea9e0db7cae99a1c60c20401445974d241155438f28b24834c, 0xa688a371debb85bdf699ae399e0d357d9cb3b6c91eaeac31958bee38f24834c28b1870401050c25d64505544d2⟩,
  ⟨0xda38b57e46c9021, 0x7e4ad3b8596c102, 0xdce9ba243168750, 0xceda9b324176850, 0xcd9edba27c58be5e5dd698e07e1b2aae4b5ee1cd3ac22d9aca6bb71c50c10801845904d55d14943083492cf28e, 0xe60c6361dbe1edbd5fcd99699e8bb7d9aca6b5eaacae4c22e1ceb42cf30834928e0801470c11065d1590553512⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_4 : ∀ s ∈ c0_4, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_5 : List Action := [
  ⟨0x9c64e75b83ad021, 0xa3d74e69c8b5102, 0xabe9cd134257860, 0xc9adeb231467580, 0x89ededbb09a4a65eab86fcb47f569c7586d9e2a8399f3dac8f1a3b10600204314751245755341638a3cb24d20c, 0x631823e5daac7ad6b6bb7e1cc22cd97f5cb46fbbe1afa9e89699263082cf28e3491470801060c14164574944d5⟩,
  ⟨0x9ab435768ecd021, 0x534cde6879ba102, 0xac9ebd756831240, 0xb9daec586714230, 0x82169b9a7baf625aab7a4cb37d9df9769b75e3a89cc34dbb8e8c6c1050010831875154504935d630d2092ca3ce, 0x722a23a5d91eb2d65fd35958c3199adb7cae6e1ebbaef9e0e39ab324838f28b34c0401870c2105411597493515⟩,
  ⟨0xab9786edc435102, 0x876decab9354021, 0xceda9b768532410, 0xdce9ba687524310, 0xbeecf2aabe77d6def6c6ce3ac348217de8e26da61975c9e6964a6830d2ca3ce2091440831c60015544d25d6450, 0xc6cd6dd30ceae78bebefacaedb765875c6da964a299e67de8e28210c21c61440404d25975544112ca3ce30d209⟩,
  ⟨0xa3d74e69c8b5102, 0x9c64e75b83ad021, 0xc9adeb231467580, 0xabe9cd134257860, 0x631823e5daac7ad6b6bb7e1cc22cd97f5cb46fbbe1afa9e89699263082cf28e3491470801060c14164574944d5, 0x89ededbb09a4a65eab86fcb47f569c7586d9e2a8399f3dac8f1a3b10600204314751245755341638a3cb24d20c⟩,
  ⟨0xced543b9a867102, 0xdce867534ba9021, 0xbead9c857641320, 0xdb9eca865742130, 0xa688a371debb85bdf699ae399e0d357d9cb3b6c91eaeac31958bee38f24834c28b1870401050c25d64505544d2, 0xd35b2dc70a2992571d6588e27deefaaef6e1e39cea9e0db7cae99a1c60c20401445974d241155438f28b24834c⟩,
  ⟨0xc6958b3da4e7102, 0x47e96ca3db58021, 0xb9daec142358670, 0xac9ebd312475680, 0x926d32eab71a65bb36a3be2a9f389e7e18e0b77a75779c2e96f63138a24d20c3cb1840431c50024944d5416457, 0xbb77ad8b0839ab861d69c8f1dac86fafa6fb9699a49e87f5cb4cd90021061470434575124165532cf28e308349⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_5 : ∀ s ∈ c0_5, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_6 : List Action := [
  ⟨0x5b8c96e47d3a102, 0x85bd3ac69e74021, 0xbead9c413285760, 0xdb9eca421386570, 0xeb49b292ba75ded85f89e96fc2ea3bdac8f16d971a7589f3e2ae6024d38a3cb20c0431840021c55535125d1590, 0xa3b65bce7d3a73892bb2aca6d9ad69779b7796fc58c2e7e18e089e0c11c51840804d55904945d124d20c38a3cb⟩,
  ⟨0x534cde6879ba102, 0x9ab435768ecd021, 0xb9daec586714230, 0xac9ebd756831240, 0x722a23a5d91eb2d65fd35958c3199adb7cae6e1ebbaef9e0e39ab324838f28b34c0401870c2105411597493515, 0x82169b9a7baf625aab7a4cb37d9df9769b75e3a89cc34dbb8e8c6c1050010831875154504935d630d2092ca3ce⟩,
  ⟨0x7e4ad3b8596c102, 0xda38b57e46c9021, 0xceda9b324176850, 0xdce9ba243168750, 0xe60c6361dbe1edbd5fcd99699e8bb7d9aca6b5eaacae4c22e1ceb42cf30834928e0801470c11065d1590553512, 0xcd9edba27c58be5e5dd698e07e1b2aae4b5ee1cd3ac22d9aca6bb71c50c10801845904d55d14943083492cf28e⟩,
  ⟨0x768a9b345dec102, 0x4539baced678021, 0xc9adeb675823140, 0xabe9cd578613420, 0xab3bb2beb61969b79f8219649e6c6cdbb8e8b75e77769c34e3a7222ca30d2093ce0831440011c6493515411597, 0x99a85b82789ceb8a5ddf98e8dbb7a4aeab6c958bafc317d9cb3d350011051870834505155d649324834c38f28b⟩,
  ⟨0x786ab9dec345012, 0x786ab9dec345012, 0xcde9ab678523410, 0xcde9ab678523410, 0xceabebbb2c6cef6d6de77c34e3a6196da75c7de8218e29649e6a290831441c60012ca30d3ce2094d2554597411, 0xceabebbb2c6cef6d6de77c34e3a6196da75c7de8218e29649e6a290831441c60012ca30d3ce2094d2554597411⟩,
  ⟨0x74ea3d96cb85012, 0xc965b84e73da012, 0xca9edb321476580, 0xbae9dc143258760, 0x83961dc63bb76b67adaacc22e1cbe16fbafa7f5cd9cb49699e89a40801471060c12cf30828e349457416512553, 0x9a4eabd3289e85fdeda75c2e96f71a6d9758daca3b8f1e2a9f38391840430021c538a24d3cb20c512553457416⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_6 : ∀ s ∈ c0_6, Valid s ∧ ToZero s 0 := by decide +kernel

def c0_7 : List Action := [
  ⟨0x58bc69d3ae47012, 0x58bc69d3ae47012, 0xbd9eac412385670, 0xbd9eac412385670, 0xd3a92b9b2a3bb3665b71a9f3e2aa75b777797e189e8e096fc2ec580431841c500224d38a20c3cb4d54945905d1, 0xd3a92b9b2a3bb3665b71a9f3e2aa75b777797e189e8e096fc2ec580431841c500224d38a20c3cb4d54945905d1⟩,
  ⟨0x543ced9ba687012, 0xa9b768435edc012, 0xbae9dc587614320, 0xca9edb765832140, 0x89ca5da2399adf685bebb9e0e3991eb6caea7d9d35cb3958c31baf0401871050c224838f34c28b4505d6515493, 0xbafaabcf282179f69b6199e6964e77b75769dbbc6c8e8e3ac3489c1440830011c630d2ca2093ce5154934505d6⟩,
  ⟨0xcde534867b9a012, 0xcde534867b9a012, 0xbd9eac856741230, 0xbd9eac856741230, 0xa2971d8a3d3565fb2d91ec31958ebb6e1aefdb799acaee399e0cea1870400c210538f24828b34c5974114d2554, 0xa2971d8a3d3565fb2d91ec31958ebb6e1aefdb799acaee399e0cea1870400c210538f24828b34c5974114d2554⟩,
  ⟨0xc965b84e73da012, 0x74ea3d96cb85012, 0xbae9dc143258760, 0xca9edb321476580, 0x9a4eabd3289e85fdeda75c2e96f71a6d9758daca3b8f1e2a9f38391840430021c538a24d3cb20c512553457416, 0x83961dc63bb76b67adaacc22e1cbe16fbafa7f5cd9cb49699e89a40801471060c12cf30828e349457416512553⟩,
  ⟨0xad37e48b569c012, 0xad37e48b569c012, 0xcde9ab234167850, 0xcde9ab234167850, 0xc58e5d823cd9d5fedbbe19e8969aacb5eae4d9abb7ca6e1cc22d3a1470800c11063082cf34928e5905d14d5494, 0xc58e5d823cd9d5fedbbe19e8969aacb5eae4d9abb7ca6e1cc22d3a1470800c11063082cf34928e5905d14d5494⟩,
  ⟨0xa9b768435edc012, 0x543ced9ba687012, 0xca9edb765832140, 0xbae9dc587614320, 0xbafaabcf282179f69b6199e6964e77b75769dbbc6c8e8e3ac3489c1440830011c630d2ca2093ce5154934505d6, 0x89ca5da2399adf685bebb9e0e3991eb6caea7d9d35cb3958c31baf0401871050c224838f34c28b4505d6515493⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked_c0_7 : ∀ s ∈ c0_7, Valid s ∧ ToZero s 0 := by decide +kernel

def actions : List Action := c0_0 ++ (c0_1 ++ (c0_2 ++ (c0_3 ++ (c0_4 ++ (c0_5 ++ (c0_6 ++ (c0_7)))))))

theorem actions_valid : ∀ a ∈ actions, Valid a ∧ ToZero a 0 := by
  intro a ha
  simp only [actions,List.mem_append] at ha
  rcases ha with h | h | h | h | h | h | h | h
  · exact checked_c0_0 a h
  · exact checked_c0_1 a h
  · exact checked_c0_2 a h
  · exact checked_c0_3 a h
  · exact checked_c0_4 a h
  · exact checked_c0_5 a h
  · exact checked_c0_6 a h
  · exact checked_c0_7 a h

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

/-- One root row from each of the eight selected row orbits. -/
def roots : List Nat :=
  [0xa10004041000000, 0x920004041000000, 0x890008041000000, 0x460008041000000,
   0x640001081000000, 0x980001081000000, 0x440060081000000, 0x90050201000000]

end MatchingRows.Orbit.Separated

namespace MatchingRows

theorem active_some : ∀ g : Fin 15, ∃ m : Fin 15, active g.val m := by decide

theorem row_nonzero {g x : Nat} (hg : g < 15) (h : perfectRow g x) : x ≠ 0 := by
  obtain ⟨m,hm⟩ := active_some ⟨g,hg⟩
  obtain ⟨p,hp,_⟩ := h.2 m hm
  intro hx
  simp [hx] at hp

theorem legal_strict {g : Nat} (hg : g < 15) {b : List Nat} (h : legal g b) :
    b.Pairwise (· < ·) := by
  obtain ⟨perfect,disj⟩ := legal_factors hg h
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hle := List.pairwise_iff_getElem.mp h.2.1 i j hi hj hij
  apply Nat.lt_of_le_of_ne hle
  intro eq
  let u : Fin 6 := ⟨i,h.1 ▸ hi⟩
  let v : Fin 6 := ⟨j,h.1 ▸ hj⟩
  have d := disj u v (fun he => (Nat.ne_of_lt hij) (congrArg Fin.val he))
  change b[i] &&& b[j] = 0 at d
  rw [← eq, Nat.and_self] at d
  exact row_nonzero hg (perfect b[i] (List.getElem_mem ..)) d


end MatchingRows

namespace MatchingRows.RF

open MatchingRows.Orbit

/-- All branches fill the highest uncovered point, consuming only completely unused rows. -/
def walk (byPoint : Nat → List Nat) (check : List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0, rem, acc => if rem = 0 then check (sorted acc) else true
  | fuel + 1, rem, acc =>
    if rem = 0 then true else
      (byPoint rem.log2).all fun x =>
        if x &&& rem = x then walk byPoint check fuel (rem ^^^ x) (x :: acc) else true

/-- Start on a marked row. The remaining five rows are recovered by exact cover. -/
def certify (marked : List Nat) (byPoint : Nat → List Nat) (check : List Nat → Bool)
    (allMask : Nat) : Bool :=
  marked.all fun x => walk byPoint check 5 (allMask ^^^ x) [x]

private abbrev union (xs : List Nat) : Nat := xs.foldr Nat.lor 0
private abbrev Apart (xs : List Nat) : Prop := xs.Pairwise (fun x y => x &&& y = 0)

private theorem legal_apart {g : Fin 15} {b : List Nat} (h : legal g.val b) : Apart b := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply (legal_factors g.isLt h).2
    (⟨i,h.1 ▸ hi⟩ : Fin 6) (⟨j,h.1 ▸ hj⟩ : Fin 6)
  exact fun eq => (Nat.ne_of_lt hij) (congrArg Fin.val eq)

private theorem union_perm {xs ys : List Nat} (hp : xs.Perm ys) : union xs = union ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [fold_or_bits, fold_or_bits]
  exact exists_congr fun x => and_congr_left fun _ => hp.mem_iff

private theorem extract {x : Nat} {xs : List Nat} (hx : x ∈ xs) (hd : Apart xs) :
    x &&& union xs = x ∧ union xs ^^^ x = union (xs.erase x) ∧ Apart (xs.erase x) := by
  have perm := List.perm_cons_erase hx
  have eq : union xs = x ||| union (xs.erase x) := union_perm perm
  have pair := List.pairwise_cons.mp (perm.pairwise hd (fun {a b} h => (Nat.and_comm b a) ▸ h))
  have disj : x &&& union (xs.erase x) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_imp]
    intro xp
    apply Bool.eq_false_iff.mpr
    intro bit
    obtain ⟨y,hy,hp⟩ := (fold_or_bits _ _).mp bit
    have := congrArg (fun m : Nat => m.testBit p) (pair.1 y hy)
    simp [Nat.testBit_and, xp, hp] at this
  rw [eq]
  refine ⟨?_,?_,pair.2⟩
  · apply Nat.eq_of_testBit_eq
    intro p
    simp only [Nat.testBit_and,Nat.testBit_or]
    cases x.testBit p <;> simp
  · apply Nat.eq_of_testBit_eq
    intro p
    have d := congrArg (fun m : Nat => m.testBit p) disj
    simp only [Nat.testBit_and,Nat.zero_testBit] at d
    rw [Nat.testBit_xor,Nat.testBit_or]
    cases hxbit : x.testBit p <;> cases hrbit : (union (xs.erase x)).testBit p <;> simp_all

private theorem walk_covers (byPoint : Nat → List Nat) (check : List Nat → Bool) (fuel : Nat)
    (rest acc : List Nat) (hlen : rest.length = fuel) (hd : Apart rest)
    (hnz : ∀ y ∈ rest, y ≠ 0)
    (htable : ∀ y ∈ rest, ∀ p, y.testBit p = true → y ∈ byPoint p)
    (hc : walk byPoint check fuel (union rest) acc = true) :
    ∃ out, out.Perm (rest ++ acc) ∧ check (sorted out) = true := by
  induction fuel generalizing rest acc with
  | zero =>
    have := List.length_eq_zero_iff.mp hlen
    subst rest
    exact ⟨acc,by simp,by simpa [walk] using hc⟩
  | succ fuel ih =>
    have nrest : rest ≠ [] := fun eq => by simp [eq] at hlen
    have nonzero : union rest ≠ 0 := by
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil rest nrest
      obtain ⟨p,hp⟩ := Nat.exists_testBit_of_ne_zero (hnz y hy)
      have bit := (fold_or_bits rest p).mpr ⟨y,hy,hp⟩
      intro zero
      change (union rest).testBit p = true at bit
      simp [zero] at bit
    let p := (union rest).log2
    obtain ⟨x,hx,hbit⟩ := (fold_or_bits rest p).mp (Nat.testBit_log2 nonzero)
    have listed := htable x hx p hbit
    obtain ⟨subset, step, disj⟩ := extract hx hd
    rw [walk, if_neg nonzero, List.all_eq_true] at hc
    have hchild := hc x listed
    rw [if_pos subset,step] at hchild
    have hl : (rest.erase x).length = fuel := by rw [List.length_erase_of_mem hx,hlen]; rfl
    obtain ⟨out,hperm,hpass⟩ := ih (rest.erase x) (x :: acc) hl disj
      (fun y hy => hnz _ (List.mem_of_mem_erase hy))
      (fun y hy => htable _ (List.mem_of_mem_erase hy)) hchild
    have move : ((rest.erase x) ++ x :: acc).Perm (rest ++ acc) :=
      List.perm_middle.trans ((List.perm_cons_erase hx).symm.append_right acc)
    exact ⟨out,hperm.trans move,hpass⟩

/-- Completeness per marked root, with a permutation result independent of a sorting library. -/
theorem root_covers {g : Fin 15} {b : List Nat} (hb : legal g.val b)
    {x : Nat} (hx : x ∈ b) (byPoint : Nat → List Nat) (check : List Nat → Bool)
    (byPoint_complete : ∀ y ∈ catalogue g, ∀ p, y.testBit p = true → y ∈ byPoint p)
    (hc : walk byPoint check 5 (allowed g.val ^^^ x) [x] = true) :
    ∃ out, out.Perm b ∧ check (sorted out) = true := by
  have al : union b = allowed g.val := hb.2.2.1
  have apart := legal_apart hb
  obtain ⟨_, step, disj⟩ := extract hx apart
  rw [←al,step] at hc
  have hl : (b.erase x).length = 5 := by rw [List.length_erase_of_mem hx,hb.1]
  have perfect := (legal_factors g.isLt hb).1
  obtain ⟨out,perm,pass⟩ := walk_covers byPoint check 5 (b.erase x) [x] hl disj
    (fun y hy => row_nonzero g.isLt (perfect y (List.mem_of_mem_erase hy)))
    (fun y hy => byPoint_complete y (catalogue_complete g (perfect y (List.mem_of_mem_erase hy)))) hc
  exact ⟨out, perm.trans (List.perm_middle.trans (by simpa using (List.perm_cons_erase hx).symm)),pass⟩

/-- A check certified for the marked root row holds for the original numerically sorted factor. -/
theorem root_sound {g : Fin 15} {b : List Nat} (hb : legal g.val b)
    {x : Nat} (hx : x ∈ b) (byPoint : Nat → List Nat) (check : List Nat → Bool)
    (byPoint_complete : ∀ y ∈ catalogue g, ∀ p, y.testBit p = true → y ∈ byPoint p)
    (hc : walk byPoint check 5 (allowed g.val ^^^ x) [x] = true) : check b = true := by
  obtain ⟨out,perm,pass⟩ := root_covers hb hx byPoint check byPoint_complete hc
  rwa [sorted_eq_of_perm perm hb.2.1] at pass

/-- If a proposed row table would cover every row of a legal group, the
corresponding exhaustive search cannot reject all its leaves. -/
theorem contradiction_of_walk {g : Fin 15} {b : List Nat} (hb : legal g.val b)
    (byPoint : Nat → List Nat)
    (table : ∀ y ∈ b, ∀ p, y.testBit p = true → y ∈ byPoint p)
    (noCover : walk byPoint (fun _ => false) 6 (allowed g.val) [] = true) : False := by
  have pass : walk byPoint (fun _ => false) 6 (union b) [] = true := by
    change walk byPoint (fun _ => false) 6 (b.foldr Nat.lor 0) [] = true
    rwa [hb.2.2.1]
  obtain ⟨_,_,bad⟩ := walk_covers byPoint (fun _ => false) 6 b [] hb.1
    (legal_apart hb) (fun y hy => row_nonzero g.isLt ((legal_factors g.isLt hb).1 y hy))
    table pass
  contradiction

end MatchingRows.RF

namespace SeparatedAnchors
open MatchingRows

def anchorRows : List Nat := [0xa10004041000000,0x920004041000000,0x890008041000000,0x460008041000000,0x604010041000000,0x488010041000000,0x904020041000000,0x448020041000000,0x640001081000000,0x980001081000000,0x600104081000000,0x480108081000000,0x480050081000000,0x440060081000000,0x890001101000000,0x460001101000000,0x420104101000000,0x810204101000000,0x90090101000000,0x404210101000000,0x500a0101000000,0x404120101000000,0x250001201000000,0x210104201000000,0x120104201000000,0x90108201000000,0x90050201000000,0x50060201000000,0x104120201000000,0xa04001401000000,0x888001401000000,0x820044401000000,0x808204401000000,0x88090401000000,0x804060401000000,0x480a0401000000,0x604001801000000,0x488001801000000,0x420044801000000,0x210084801000000,0x408204801000000,0x404060801000000,0x640002042000000,0x980002042000000,0xa01004042000000,0x602004042000000,0x881008042000000,0x482008042000000,0x600410042000000,0x180810042000000,0x900420042000000,0x881001102000000,0x482001102000000,0x480102102000000,0x402204102000000,0x81090102000000,0x400610102000000,0x400520102000000,0x241001202000000,0x182001202000000,0x180102202000000,0x201104202000000,0x102204202000000,0x81108202000000,0x81050202000000,0x100610202000000,0x41060202000000,0x100520202000000,0xa00401402000000,0x240801402000000,0x880042402000000,0x202084402000000,0x200904402000000,0x82088402000000,0x80908402000000,0x800608402000000,0x80850402000000,0x200490402000000,0x800460402000000,0x40860402000000,0x600401802000000,0x180801802000000,0x480042802000000,0x400460802000000,0xa10002044000000,0x920002044000000,0x821008044000000,0x422008044000000,0x210810044000000,0x120810044000000,0x809020044000000,0x40a020044000000,0xa01001084000000,0x602001084000000,0x801060084000000,0x402060084000000,0x100920084000000,0x821001104000000,0x422001104000000,0x420102104000000,0x810202104000000,0x21090104000000,0x10a10104000000,0x120a0104000000,0x10920104000000,0x212001204000000,0x122001204000000,0x210102204000000,0x120102204000000,0x21108204000000,0x12208204000000,0x21050204000000,0x12060204000000,0x9120204000000,0x820042404000000,0x808202404000000,0x22088404000000,0x20908404000000,0x20850404000000,0x8a10404000000,0xa0a0404000000,0x8920404000000,0x210801804000000,0x120801804000000,0x420042804000000,0x10860804000000,0x212004048000000,0x122004048000000,0x210410048000000,0x120410048000000,0x89010048000000,0x92001108000000,0x90102108000000,0x21104108000000,0x12204108000000,0x10610108000000,0x10520108000000,0x206001408000000,0x8a001408000000,0x88102408000000,0x22044408000000,0xa204408000000,0x20450408000000,0x8610408000000,0x6060408000000,0x8520408000000,0x210401808000000,0x10460808000000,0xa04002050000000,0x888002050000000,0x820408050000000,0x60808050000000,0x204810050000000,0x88810050000000,0x808420050000000,0x48820050000000,0xa00401090000000,0x240801090000000,0x202084090000000,0x200904090000000,0x80908090000000,0x80850090000000,0x200490090000000,0x800460090000000,0x40860090000000,0x820401110000000,0x60801110000000,0x22084110000000,0x20904110000000,0x20490110000000,0x4a10110000000,0x4920110000000,0x206001210000000,0x8a001210000000,0x60042210000000,0x204102210000000,0x88102210000000,0x22044210000000,0xa204210000000,0x20508210000000,0x20450210000000,0x8610210000000,0x6060210000000,0x8520210000000,0x204801810000000,0x88801810000000,0x20844810000000,0x8a04810000000,0x4860810000000,0x84a0810000000,0x809004060000000,0x40a004060000000,0x810408060000000,0x408410060000000,0x4020440a0000000,0x4004500a0000000,0x810401120000000,0x50801120000000,0x406001120000000,0x12084120000000,0x10904120000000,0x10490120000000,0x12044220000000,0x9104220000000,0x10508220000000,0x10450220000000,0x808401420000000,0x48801420000000,0xa084420000000,0x8904420000000,0x4850420000000,0x8490420000000]

private def outsideRows : List Nat := [0x900204081000000,0x440208081000000,0x180090081000000,0x1400a0081000000,0x160001201000000,0x50208201000000,0x104210201000000,0x60088401000000,0x804208401000000,0x204090401000000,0x120084801000000,0x90088801000000,0x404208801000000,0x1040a0801000000,0x140820042000000,0x440202102000000,0x801204102000000,0x410a0102000000,0x140202202000000,0x41208202000000,0x240082402000000,0x40a08402000000,0x180082802000000,0x201084802000000,0x100a04802000000,0x81088802000000,0x400608802000000,0x1004a0802000000,0x600102084000000,0x900202084000000,0x801208084000000,0x402208084000000,0x201090084000000,0x100a10084000000,0x1020a0084000000,0x9210204000000,0x210082804000000,0x120082804000000,0x408202804000000,0x21088804000000,0x10a08804000000,0x90a0804000000,0x250002048000000,0x160002048000000,0x61008048000000,0x92008048000000,0x205010048000000,0x49020048000000,0x106020048000000,0x241001088000000,0x182001088000000,0x180102088000000,0x140202088000000,0x201104088000000,0x102204088000000,0x81108088000000,0x41208088000000,0x81050088000000,0x100610088000000,0x41060088000000,0x100520088000000,0x61001108000000,0x50202108000000,0x5210108000000,0x5120108000000,0x60042408000000,0x204102408000000,0x48202408000000,0x20508408000000,0x6208408000000,0x120401808000000,0x205001808000000,0x89001808000000,0x90042808000000,0x104202808000000,0x21044808000000,0x9204808000000,0x10608808000000,0x5208808000000,0x5060808000000,0x880042090000000,0x240082090000000,0x82088090000000,0x800608090000000,0x40a08090000000,0x60082110000000,0x804202110000000,0x60a0110000000,0x48202210000000,0x6208210000000,0x204082810000000,0x88082810000000,0x20488810000000,0x4a08810000000,0x904002060000000,0x448002060000000,0x50808060000000,0x805008060000000,0x406008060000000,0x104810060000000,0x9004010a0000000,0x1408010a0000000,0x4400420a0000000,0x1400820a0000000,0x8010440a0000000,0x1020840a0000000,0x1009040a0000000,0x410880a0000000,0x4005080a0000000,0x1004900a0000000,0x805001120000000,0x50082120000000,0x404102120000000,0x5090120000000,0x49001220000000,0x106001220000000,0x50042220000000,0x104102220000000,0x5108220000000,0x5050220000000,0x804042420000000,0x48082420000000,0x6088420000000,0x4908420000000,0x408401820000000,0x104801820000000,0x404042820000000,0x104082820000000,0x10844820000000,0x9084820000000,0x10488820000000,0x5088820000000]

private def outsideAt (p : Nat) : List Nat := outsideRows.filter (fun w => w.testBit p)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem classes : ∀ i : Fin 344,
    PlaneData.rootRow i.val ∈ anchorRows ∨ PlaneData.rootRow i.val ∈ outsideRows := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 60000000 in
private theorem noCover : RF.walk outsideAt (fun _ => false) 6 (allowed 0) [] = true := by
  decide +kernel

theorem hits {f : List Nat} (hf : legal 0 f) : ∃ x ∈ f, x ∈ anchorRows := by
  apply Classical.byContradiction
  intro missing
  apply RF.contradiction_of_walk (g := 0) hf outsideAt _ noCover
  intro y hy p hp
  obtain ⟨i,hi⟩ := PlaneData.rootRowCovers y (catalogue_complete 0 ((legal_factors (g := 0) (by decide) hf).1 y hy))
  have e := classes i
  rw [hi] at e
  exact List.mem_filter.mpr ⟨e.resolve_left (fun h => missing ⟨y,hy,h⟩),hp⟩

end SeparatedAnchors

namespace MatchingRows.Orbit.Separated

structure RouteData where
  src : Nat
  dest : Nat
  idx : Nat

def routeAction (r : RouteData) := actions[r.idx]?.getD ⟨0,0,0,0,0,0⟩

abbrev GoodRoute (r : RouteData) : Prop :=
  r.idx < actions.length ∧ maskImage (routeAction r) r.src = r.dest ∧ r.dest ∈ roots ∧
  ∀ f ∈ allSurvivors, r.dest ∈ f → factorImage (inverse (routeAction r)) f ∈ allSurvivors

abbrev RoutesGood (rs : List RouteData) : Prop := ∀ r ∈ rs, GoodRoute r

theorem goodAppend {a b : List RouteData} (ha : RoutesGood a) (hb : RoutesGood b) :
    RoutesGood (a++b) := fun r h => (List.mem_append.mp h).elim (ha r) (hb r)


end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route0 : List RouteData := [⟨0xa10004041000000,0xa10004041000000,0⟩,⟨0x920004041000000,0x920004041000000,0⟩,⟨0x890008041000000,0x890008041000000,0⟩,⟨0x460008041000000,0x460008041000000,0⟩,⟨0x604010041000000,0x890008041000000,10⟩,⟨0x488010041000000,0xa10004041000000,10⟩,⟨0x904020041000000,0x460008041000000,10⟩,⟨0x448020041000000,0x920004041000000,10⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route0Good : RoutesGood route0 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route1 : List RouteData := [⟨0x640001081000000,0x640001081000000,0⟩,⟨0x980001081000000,0x980001081000000,0⟩,⟨0x600104081000000,0x890008041000000,30⟩,⟨0x480108081000000,0x460008041000000,5⟩,⟨0x480050081000000,0x920004041000000,13⟩,⟨0x440060081000000,0x440060081000000,0⟩,⟨0x890001101000000,0xa10004041000000,42⟩,⟨0x460001101000000,0x890008041000000,25⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route1Good : RoutesGood route1 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route2 : List RouteData := [⟨0x420104101000000,0xa10004041000000,25⟩,⟨0x810204101000000,0x890008041000000,42⟩,⟨0x90090101000000,0x920004041000000,42⟩,⟨0x404210101000000,0x460008041000000,42⟩,⟨0x500a0101000000,0x460008041000000,25⟩,⟨0x404120101000000,0x920004041000000,25⟩,⟨0x250001201000000,0x890008041000000,29⟩,⟨0x210104201000000,0xa10004041000000,18⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route2Good : RoutesGood route2 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route3 : List RouteData := [⟨0x120104201000000,0x890008041000000,18⟩,⟨0x90108201000000,0x920004041000000,21⟩,⟨0x90050201000000,0x90050201000000,0⟩,⟨0x50060201000000,0x920004041000000,14⟩,⟨0x104120201000000,0x460008041000000,14⟩,⟨0xa04001401000000,0x890008041000000,15⟩,⟨0x888001401000000,0xa10004041000000,33⟩,⟨0x820044401000000,0x90050201000000,12⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route3Good : RoutesGood route3 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route4 : List RouteData := [⟨0x808204401000000,0x920004041000000,33⟩,⟨0x88090401000000,0x890008041000000,38⟩,⟨0x804060401000000,0x920004041000000,27⟩,⟨0x480a0401000000,0x460008041000000,27⟩,⟨0x604001801000000,0x640001081000000,41⟩,⟨0x488001801000000,0x890008041000000,13⟩,⟨0x420044801000000,0x920004041000000,30⟩,⟨0x210084801000000,0x980001081000000,29⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route4Good : RoutesGood route4 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route5 : List RouteData := [⟨0x408204801000000,0x460008041000000,46⟩,⟨0x404060801000000,0x440060081000000,40⟩,⟨0x640002042000000,0x980001081000000,5⟩,⟨0x980002042000000,0x640001081000000,8⟩,⟨0xa01004042000000,0x890008041000000,7⟩,⟨0x602004042000000,0xa10004041000000,41⟩,⟨0x881008042000000,0x640001081000000,33⟩,⟨0x482008042000000,0x890008041000000,5⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route5Good : RoutesGood route5 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route6 : List RouteData := [⟨0x600410042000000,0xa10004041000000,35⟩,⟨0x180810042000000,0x890008041000000,17⟩,⟨0x900420042000000,0x890008041000000,20⟩,⟨0x881001102000000,0x890008041000000,2⟩,⟨0x482001102000000,0xa10004041000000,2⟩,⟨0x480102102000000,0x920004041000000,5⟩,⟨0x402204102000000,0x890008041000000,46⟩,⟨0x81090102000000,0x460008041000000,35⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route6Good : RoutesGood route6 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route7 : List RouteData := [⟨0x400610102000000,0x920004041000000,35⟩,⟨0x400520102000000,0x90050201000000,8⟩,⟨0x241001202000000,0x460008041000000,2⟩,⟨0x182001202000000,0x920004041000000,2⟩,⟨0x180102202000000,0x440060081000000,8⟩,⟨0x201104202000000,0x920004041000000,18⟩,⟨0x102204202000000,0x460008041000000,18⟩,⟨0x81108202000000,0x440060081000000,32⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route7Good : RoutesGood route7 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route8 : List RouteData := [⟨0x81050202000000,0x920004041000000,17⟩,⟨0x100610202000000,0x460008041000000,17⟩,⟨0x41060202000000,0x460008041000000,6⟩,⟨0x100520202000000,0x920004041000000,6⟩,⟨0xa00401402000000,0xa10004041000000,8⟩,⟨0x240801402000000,0x920004041000000,8⟩,⟨0x880042402000000,0x890008041000000,22⟩,⟨0x202084402000000,0x920004041000000,41⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route8Good : RoutesGood route8 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route9 : List RouteData := [⟨0x200904402000000,0x90050201000000,4⟩,⟨0x82088402000000,0x460008041000000,38⟩,⟨0x80908402000000,0x920004041000000,22⟩,⟨0x800608402000000,0x980001081000000,20⟩,⟨0x80850402000000,0xa10004041000000,17⟩,⟨0x200490402000000,0x890008041000000,35⟩,⟨0x800460402000000,0xa10004041000000,27⟩,⟨0x40860402000000,0x890008041000000,27⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route9Good : RoutesGood route9 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route10 : List RouteData := [⟨0x600401802000000,0x890008041000000,8⟩,⟨0x180801802000000,0x460008041000000,8⟩,⟨0x480042802000000,0x460008041000000,13⟩,⟨0x400460802000000,0x920004041000000,28⟩,⟨0xa10002044000000,0x920004041000000,7⟩,⟨0x920002044000000,0x440060081000000,9⟩,⟨0x821008044000000,0x440060081000000,33⟩,⟨0x422008044000000,0x920004041000000,23⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route10Good : RoutesGood route10 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route11 : List RouteData := [⟨0x210810044000000,0x90050201000000,9⟩,⟨0x120810044000000,0x920004041000000,4⟩,⟨0x809020044000000,0x920004041000000,19⟩,⟨0x40a020044000000,0x90050201000000,5⟩,⟨0xa01001084000000,0x460008041000000,7⟩,⟨0x602001084000000,0x890008041000000,26⟩,⟨0x801060084000000,0x460008041000000,3⟩,⟨0x402060084000000,0x920004041000000,9⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route11Good : RoutesGood route11 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route12 : List RouteData := [⟨0x100920084000000,0x980001081000000,4⟩,⟨0x821001104000000,0x920004041000000,16⟩,⟨0x422001104000000,0xa10004041000000,16⟩,⟨0x420102104000000,0x890008041000000,16⟩,⟨0x810202104000000,0x460008041000000,16⟩,⟨0x21090104000000,0x460008041000000,34⟩,⟨0x10a10104000000,0x920004041000000,34⟩,⟨0x120a0104000000,0x890008041000000,34⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route12Good : RoutesGood route12 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route13 : List RouteData := [⟨0x10920104000000,0xa10004041000000,34⟩,⟨0x212001204000000,0xa10004041000000,26⟩,⟨0x122001204000000,0x890008041000000,23⟩,⟨0x210102204000000,0x890008041000000,21⟩,⟨0x120102204000000,0x640001081000000,9⟩,⟨0x21108204000000,0x640001081000000,32⟩,⟨0x12208204000000,0x980001081000000,21⟩,⟨0x21050204000000,0x890008041000000,3⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route13Good : RoutesGood route13 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route14 : List RouteData := [⟨0x12060204000000,0xa10004041000000,9⟩,⟨0x9120204000000,0x890008041000000,6⟩,⟨0x820042404000000,0x920004041000000,3⟩,⟨0x808202404000000,0x460008041000000,19⟩,⟨0x22088404000000,0x460008041000000,39⟩,⟨0x20908404000000,0x890008041000000,4⟩,⟨0x20850404000000,0xa10004041000000,3⟩,⟨0x8a10404000000,0x890008041000000,47⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route14Good : RoutesGood route14 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route15 : List RouteData := [⟨0xa0a0404000000,0x920004041000000,40⟩,⟨0x8920404000000,0xa10004041000000,40⟩,⟨0x210801804000000,0x920004041000000,29⟩,⟨0x120801804000000,0x460008041000000,12⟩,⟨0x420042804000000,0x460008041000000,9⟩,⟨0x10860804000000,0x890008041000000,9⟩,⟨0x212004048000000,0x890008041000000,41⟩,⟨0x122004048000000,0x460008041000000,23⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route15Good : RoutesGood route15 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route16 : List RouteData := [⟨0x210410048000000,0x920004041000000,36⟩,⟨0x120410048000000,0x460008041000000,20⟩,⟨0x89010048000000,0x980001081000000,17⟩,⟨0x92001108000000,0x890008041000000,45⟩,⟨0x90102108000000,0x460008041000000,21⟩,⟨0x21104108000000,0x980001081000000,16⟩,⟨0x12204108000000,0x640001081000000,16⟩,⟨0x10610108000000,0x440060081000000,16⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route16Good : RoutesGood route16 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route17 : List RouteData := [⟨0x10520108000000,0x920004041000000,37⟩,⟨0x206001408000000,0x460008041000000,41⟩,⟨0x8a001408000000,0x920004041000000,38⟩,⟨0x88102408000000,0x460008041000000,22⟩,⟨0x22044408000000,0x920004041000000,39⟩,⟨0xa204408000000,0x440060081000000,18⟩,⟨0x20450408000000,0x890008041000000,44⟩,⟨0x8610408000000,0x640001081000000,17⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route17Good : RoutesGood route17 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route18 : List RouteData := [⟨0x6060408000000,0x460008041000000,40⟩,⟨0x8520408000000,0x890008041000000,40⟩,⟨0x210401808000000,0x460008041000000,45⟩,⟨0x10460808000000,0x460008041000000,44⟩,⟨0xa04002050000000,0x460008041000000,15⟩,⟨0x888002050000000,0x890008041000000,19⟩,⟨0x820408050000000,0x920004041000000,20⟩,⟨0x60808050000000,0x460008041000000,4⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route18Good : RoutesGood route18 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route19 : List RouteData := [⟨0x204810050000000,0x920004041000000,24⟩,⟨0x88810050000000,0xa10004041000000,24⟩,⟨0x808420050000000,0xa10004041000000,19⟩,⟨0x48820050000000,0x890008041000000,31⟩,⟨0xa00401090000000,0x920004041000000,15⟩,⟨0x240801090000000,0x440060081000000,1⟩,⟨0x202084090000000,0x460008041000000,26⟩,⟨0x200904090000000,0x920004041000000,11⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route19Good : RoutesGood route19 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route20 : List RouteData := [⟨0x80908090000000,0x460008041000000,1⟩,⟨0x80850090000000,0x890008041000000,24⟩,⟨0x200490090000000,0x460008041000000,24⟩,⟨0x800460090000000,0x890008041000000,28⟩,⟨0x40860090000000,0x640001081000000,1⟩,⟨0x820401110000000,0x90050201000000,1⟩,⟨0x60801110000000,0x920004041000000,12⟩,⟨0x22084110000000,0x890008041000000,39⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route20Good : RoutesGood route20 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route21 : List RouteData := [⟨0x20904110000000,0xa10004041000000,11⟩,⟨0x20490110000000,0x920004041000000,43⟩,⟨0x4a10110000000,0x460008041000000,43⟩,⟨0x4920110000000,0x890008041000000,11⟩,⟨0x206001210000000,0x920004041000000,26⟩,⟨0x8a001210000000,0x90050201000000,13⟩,⟨0x60042210000000,0x980001081000000,1⟩,⟨0x204102210000000,0x460008041000000,11⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route21Good : RoutesGood route21 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route22 : List RouteData := [⟨0x88102210000000,0x920004041000000,1⟩,⟨0x22044210000000,0xa10004041000000,32⟩,⟨0xa204210000000,0x920004041000000,32⟩,⟨0x20508210000000,0x890008041000000,1⟩,⟨0x20450210000000,0xa10004041000000,43⟩,⟨0x8610210000000,0x890008041000000,43⟩,⟨0x6060210000000,0x890008041000000,14⟩,⟨0x8520210000000,0xa10004041000000,1⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route22Good : RoutesGood route22 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route23 : List RouteData := [⟨0x204801810000000,0x440060081000000,41⟩,⟨0x88801810000000,0x920004041000000,31⟩,⟨0x20844810000000,0x890008041000000,12⟩,⟨0x8a04810000000,0x460008041000000,47⟩,⟨0x4860810000000,0x640001081000000,40⟩,⟨0x84a0810000000,0x980001081000000,28⟩,⟨0x809004060000000,0x460008041000000,33⟩,⟨0x40a004060000000,0x920004041000000,46⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route23Good : RoutesGood route23 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route24 : List RouteData := [⟨0x810408060000000,0x460008041000000,36⟩,⟨0x408410060000000,0x890008041000000,36⟩,⟨0x4020440a0000000,0x460008041000000,30⟩,⟨0x4004500a0000000,0x460008041000000,28⟩,⟨0x810401120000000,0x920004041000000,45⟩,⟨0x50801120000000,0x460008041000000,29⟩,⟨0x406001120000000,0x980001081000000,25⟩,⟨0x12084120000000,0x640001081000000,25⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route24Good : RoutesGood route24 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route25 : List RouteData := [⟨0x10904120000000,0x890008041000000,37⟩,⟨0x10490120000000,0x440060081000000,24⟩,⟨0x12044220000000,0x890008041000000,32⟩,⟨0x9104220000000,0x460008041000000,32⟩,⟨0x10508220000000,0x460008041000000,37⟩,⟨0x10450220000000,0x920004041000000,44⟩,⟨0x808401420000000,0x890008041000000,33⟩,⟨0x48801420000000,0x460008041000000,31⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route25Good : RoutesGood route25 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def route26 : List RouteData := [⟨0xa084420000000,0x440060081000000,26⟩,⟨0x8904420000000,0x920004041000000,47⟩,⟨0x4850420000000,0x980001081000000,24⟩,⟨0x8490420000000,0x640001081000000,24⟩]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 50000000 in
theorem route26Good : RoutesGood route26 := by decide +kernel

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

def allRoutes : List RouteData := route0 ++ route1 ++ route2 ++ route3 ++ route4 ++ route5 ++ route6 ++ route7 ++ route8 ++ route9 ++ route10 ++ route11 ++ route12 ++ route13 ++ route14 ++ route15 ++ route16 ++ route17 ++ route18 ++ route19 ++ route20 ++ route21 ++ route22 ++ route23 ++ route24 ++ route25 ++ route26

theorem allRoutesGood : RoutesGood allRoutes :=
  goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (goodAppend (route0Good) route1Good) route2Good) route3Good) route4Good) route5Good) route6Good) route7Good) route8Good) route9Good) route10Good) route11Good) route12Good) route13Good) route14Good) route15Good) route16Good) route17Good) route18Good) route19Good) route20Good) route21Good) route22Good) route23Good) route24Good) route25Good) route26Good

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem routed : ∀ x ∈ SeparatedAnchors.anchorRows, x ∈ allRoutes.map RouteData.src := by
  decide +kernel

theorem cover_from_roots
    (rooted : ∀ f, Viable 0 f → ∀ y ∈ roots, y ∈ f → f ∈ allSurvivors)
    (f : List Nat) (hf : Viable 0 f) : f ∈ allSurvivors := by
  obtain ⟨x,hx,hr⟩ := SeparatedAnchors.hits hf.1
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp (routed x hr)
  obtain ⟨index,moved,sel,closed⟩ := allRoutesGood r hr
  have inner : routeAction r = actions[r.idx] := by simp [routeAction,List.getElem?_eq_getElem index]
  have hm : routeAction r ∈ actions := inner ▸ List.getElem_mem index
  have hv := actions_valid _ hm
  have pushed := viable_zero (routeAction r) hv.1 0 hv.2 f hf
  have dest_mem : r.dest ∈ factorImage (routeAction r) f :=
    (factor_mem ..).mpr ⟨x,hx,eq ▸ moved⟩
  have retract := closed _ (rooted _ pushed r.dest sel dest_mem) dest_mem
  rwa [inverse_factor _ hv.1 hf.1] at retract


end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated

private def rowIdx (b s : Nat) (salt slots : Nat → Nat) (k : Nat) : Nat :=
  let q := k / b
  slots ((q % s + salt (k % b) * (1 + q / s % (s-1))) % s)

def rowS0 (i : Nat) : Nat :=
  (0x18228f18900309510a04f1017634402d614e2c211c21100004370023310018000534504640b2c71030c07c304104134a1c00d054008404700030014a00d3841490c60c8001010301082041 >>> (6 * i)) % 64

def rowE0 (i : Nat) : Nat :=
  (0x1b6c327802651f3e888c53c1ac11a815532cc00cb2d3600032a100000000646d62cf0024124ab3e0014800818025c2ba4861c0d733bd4005506af570723c2066e009c000000052caa0a2953d3c00988f5148a0069ad014aa891b992c542144331a908004b25080d8a000001b15cfa3182e442a00258010ba3802885c00000bed5002140033004d218f6003ac011398010005d1dc6000a96720d3ce8a7099a468003bc983a7f801c92300152388687230434a5c922acfc39d4a9a004980000b79b0c178a2a19c532372c90c340017002908200134008f5db9d2e0200228010f002e8e876002bd98e384001e00009002aa61378e4010d84bc488461445cea8e0b4cc000098800000060800260094c74b62d9d4b0fe70210017c277cb700658a5c18000870a1c00d100375647a61001bc009580134f73500205001ecbc00f3328026a0000101109400002a0054485048ec00000bc1d00334ac47048005e4a001ddd3146800000009694c1c00002560e8d904927e4107802721f3f000c831002a0d2006227cc000a300000521a444013b45805b29b600022a9100001cc0600000cc0063a84009caa001e8207692400f20000140000e4a1f600851b40101003587941a6001dcb02b81dca7b004424eea0037d46386d06d6c80a8cf4d6e2a9ab13a23a00000000644f83d26000015a00ab8002200161e56b1925afc00176345800ca7c139fa001f801fc3e >>> (9 * i)) % 512

private def index0 := rowIdx 101 463 rowS0 rowE0

private theorem paint_union (s : Action) (u v : Nat) :
    maskImage s (u ||| v) = maskImage s u ||| maskImage s v := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_or, Bool.or_eq_true_iff, image_bits]
  constructor
  · rintro ⟨i,hy,hi⟩
    rcases hy with h|h
    · exact Or.inl ⟨i,h,hi⟩
    · exact Or.inr ⟨i,h,hi⟩
  · rintro (⟨i,h,hi⟩|⟨i,h,hi⟩)
    · exact ⟨i,by simp [h],hi⟩
    · exact ⟨i,by simp [h],hi⟩

private theorem paint_one (s : Action) (i : Fin 60) :
    maskImage s (1 <<< i.val) = (1 <<< (map60 s.points i).val) := by
  apply Nat.eq_of_testBit_eq
  intro p
  apply Bool.eq_iff_iff.mpr
  rw [image_bits]
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hij,e⟩
    exact (Fin.ext hij : i = j) ▸ e
  · intro eq
    exact ⟨i,rfl,eq⟩

private def coord (word offset : Nat) : Fin 60 := Fin.ofNat 60 ((word >>> offset) % 64)

private def six (emit : Fin 60 → Nat) (word : Nat) : Nat :=
  emit (coord word 0) ||| emit (coord word 6) ||| emit (coord word 12) |||
    emit (coord word 18) ||| emit (coord word 24) ||| emit (coord word 30)

private def oneBit (q : Fin 60) := 1 <<< q.val

private theorem image_six (a : Action) (word : Nat) :
    maskImage a (six oneBit word) = six (fun q => oneBit (map60 a.points q)) word := by
  simp only [six, oneBit, paint_union, paint_one]

def byRow (a : Action) (w : Nat) : Nat :=
  let p := PlaneData.pos0 (index0 w)
  if six oneBit p = w then six (fun q => oneBit (map60 a.points q)) p else maskImage a w

theorem byRow_eq (a : Action) : byRow a = maskImage a := by
  funext w
  let p := PlaneData.pos0 (index0 w)
  change (if six oneBit p = w then six (fun q => oneBit (map60 a.points q)) p else maskImage a w) = _
  by_cases hit : six oneBit p = w
  · rw [if_pos hit, ← image_six, hit]
  · rw [if_neg hit]

def rowFactor (a : Action) (f : List Nat) : List Nat := sorted (f.map (byRow a))

theorem rowFactor_eq (a : Action) (f : List Nat) : rowFactor a f = factorImage a f := by
  simp only [rowFactor, factorImage, byRow_eq]

end MatchingRows.Orbit.Separated



namespace MatchingRows.Orbit.Separated

def checkImage (image : Action → List Nat → List Nat) (f : List Nat) (w : Nat) : Bool :=
  if w < 48*1013 then
    match actions[w % 48]? with
    | none => false
    | some a => image a f == PlaneCases.factor (w/48)
  else allSurvivors[w-48*1013]? == some f

def accept (f : List Nat) : Bool :=
  (List.range 65536).any (checkImage factorImage f)

theorem tape_pass (f : List Nat) (w : Nat) (hw : w<65536)
    (h : checkImage rowFactor f w=true) : accept f=true := by
  have eq : rowFactor = factorImage := funext fun a => funext fun v => rowFactor_eq a v
  exact List.any_eq_true.mpr ⟨w,List.mem_range.mpr hw,eq ▸ h⟩

theorem accepted {f : List Nat} (hv : Viable 0 f) (ok : accept f = true)
    (reject : ∀ k : Fin 1013, ¬ Extends (PlaneCases.factor k.val) 9 14) :
    f ∈ allSurvivors := by
  obtain ⟨w, _, ok⟩ := List.any_eq_true.mp ok
  unfold checkImage at ok
  by_cases hw : w < 48*1013
  · rw [if_pos hw] at ok
    cases ha : actions[w % 48]? with
    | none => simp [ha] at ok
    | some a =>
      simp only [ha,beq_iff_eq] at ok
      have valid := actions_valid a (List.mem_of_getElem? ha)
      have vh := viable_zero a valid.1 0 valid.2 f hv
      have h := vh.2 (9,14) (by decide)
      change Extends (factorImage a f) 9 14 at h
      rw [ok] at h
      exact False.elim (reject ⟨w/48,by omega⟩ h)
  · rw [if_neg hw] at ok
    exact List.mem_of_getElem? (eq_of_beq ok)

end MatchingRows.Orbit.Separated

namespace MatchingRows.RootTables

private def hot : List Nat := [50,51,52,53,54,55,56,57,58,59]

private def point0 : Nat → List Nat
  | 50 => [0x604010041000000,0x904020041000000,0x404210101000000,0x404120101000000,0x104210201000000,0x104120201000000,0xa04001401000000,0x804208401000000,0x204090401000000,0x804060401000000,0x604001801000000,0x404208801000000,0x404060801000000,0x1040a0801000000,0x205010048000000,0x106020048000000,0x5210108000000,0x5120108000000,0x206001408000000,0x204102408000000,0x6208408000000,0x6060408000000,0x205001808000000,0x104202808000000,0x5208808000000,0x5060808000000,0xa04002050000000,0x204810050000000,0x804202110000000,0x4a10110000000,0x60a0110000000,0x4920110000000,0x206001210000000,0x204102210000000,0x6208210000000,0x6060210000000,0x204801810000000,0x204082810000000,0x4a08810000000,0x4860810000000,0x904002060000000,0x805008060000000,0x406008060000000,0x104810060000000,0x805001120000000,0x406001120000000,0x404102120000000,0x5090120000000,0x106001220000000,0x104102220000000,0x5108220000000,0x5050220000000,0x804042420000000,0x6088420000000,0x4908420000000,0x4850420000000,0x104801820000000,0x404042820000000,0x104082820000000,0x5088820000000]
  | 51 => [0x488010041000000,0x448020041000000,0x888001401000000,0x808204401000000,0x88090401000000,0x480a0401000000,0x488001801000000,0x408204801000000,0x809020044000000,0x40a020044000000,0x9210204000000,0x9120204000000,0x808202404000000,0x8a10404000000,0xa0a0404000000,0x8920404000000,0x408202804000000,0x90a0804000000,0x89010048000000,0x49020048000000,0x8a001408000000,0x88102408000000,0x48202408000000,0xa204408000000,0x8610408000000,0x8520408000000,0x89001808000000,0x9204808000000,0x888002050000000,0x88810050000000,0x808420050000000,0x48820050000000,0x8a001210000000,0x88102210000000,0x48202210000000,0xa204210000000,0x8610210000000,0x8520210000000,0x88801810000000,0x88082810000000,0x8a04810000000,0x84a0810000000,0x448002060000000,0x809004060000000,0x40a004060000000,0x408410060000000,0x49001220000000,0x9104220000000,0x808401420000000,0x48801420000000,0x48082420000000,0xa084420000000,0x8904420000000,0x8490420000000,0x408401820000000,0x9084820000000]
  | 52 => [0xa10004041000000,0x890008041000000,0x890001101000000,0x810204101000000,0x90090101000000,0x500a0101000000,0x250001201000000,0x210104201000000,0x90108201000000,0x50208201000000,0x90050201000000,0x50060201000000,0x210084801000000,0x90088801000000,0xa10002044000000,0x210810044000000,0x810202104000000,0x10a10104000000,0x120a0104000000,0x10920104000000,0x212001204000000,0x210102204000000,0x12208204000000,0x12060204000000,0x210801804000000,0x210082804000000,0x10a08804000000,0x10860804000000,0x250002048000000,0x212004048000000,0x92008048000000,0x210410048000000,0x92001108000000,0x90102108000000,0x50202108000000,0x12204108000000,0x10610108000000,0x10520108000000,0x210401808000000,0x90042808000000,0x10608808000000,0x10460808000000,0x810408060000000,0x50808060000000,0x810401120000000,0x50801120000000,0x50082120000000,0x12084120000000,0x10904120000000,0x10490120000000,0x50042220000000,0x12044220000000,0x10508220000000,0x10450220000000,0x10844820000000,0x10488820000000]
  | 53 => [0x920004041000000,0x460008041000000,0x460001101000000,0x420104101000000,0x160001201000000,0x120104201000000,0x820044401000000,0x60088401000000,0x420044801000000,0x120084801000000,0x920002044000000,0x821008044000000,0x422008044000000,0x120810044000000,0x821001104000000,0x422001104000000,0x420102104000000,0x21090104000000,0x122001204000000,0x120102204000000,0x21108204000000,0x21050204000000,0x820042404000000,0x22088404000000,0x20908404000000,0x20850404000000,0x120801804000000,0x420042804000000,0x120082804000000,0x21088804000000,0x160002048000000,0x122004048000000,0x61008048000000,0x120410048000000,0x61001108000000,0x21104108000000,0x60042408000000,0x22044408000000,0x20508408000000,0x20450408000000,0x120401808000000,0x21044808000000,0x820408050000000,0x60808050000000,0x820401110000000,0x60801110000000,0x60082110000000,0x22084110000000,0x20904110000000,0x20490110000000,0x60042210000000,0x22044210000000,0x20508210000000,0x20450210000000,0x20844810000000,0x20488810000000]
  | 54 => [0x460008041000000,0x448020041000000,0x640001081000000,0x440208081000000,0x440060081000000,0x1400a0081000000,0x460001101000000,0x500a0101000000,0x250001201000000,0x160001201000000,0x50208201000000,0x50060201000000,0x60088401000000,0x480a0401000000,0x640002042000000,0x140820042000000,0x440202102000000,0x410a0102000000,0x241001202000000,0x140202202000000,0x41208202000000,0x41060202000000,0x240801402000000,0x240082402000000,0x40a08402000000,0x40860402000000,0x250002048000000,0x160002048000000,0x61008048000000,0x49020048000000,0x241001088000000,0x140202088000000,0x41208088000000,0x41060088000000,0x61001108000000,0x50202108000000,0x60042408000000,0x48202408000000,0x60808050000000,0x48820050000000,0x240801090000000,0x240082090000000,0x40a08090000000,0x40860090000000,0x60801110000000,0x60082110000000,0x60042210000000,0x48202210000000,0x448002060000000,0x50808060000000,0x1408010a0000000,0x4400420a0000000,0x1400820a0000000,0x410880a0000000,0x50801120000000,0x50082120000000,0x49001220000000,0x50042220000000,0x48801420000000,0x48082420000000]
  | 55 => [0x890008041000000,0x488010041000000,0x980001081000000,0x480108081000000,0x480050081000000,0x180090081000000,0x890001101000000,0x90090101000000,0x90108201000000,0x90050201000000,0x888001401000000,0x88090401000000,0x488001801000000,0x90088801000000,0x980002042000000,0x881008042000000,0x482008042000000,0x180810042000000,0x881001102000000,0x482001102000000,0x480102102000000,0x81090102000000,0x182001202000000,0x180102202000000,0x81108202000000,0x81050202000000,0x880042402000000,0x82088402000000,0x80908402000000,0x80850402000000,0x180801802000000,0x480042802000000,0x180082802000000,0x81088802000000,0x92008048000000,0x89010048000000,0x182001088000000,0x180102088000000,0x81108088000000,0x81050088000000,0x92001108000000,0x90102108000000,0x8a001408000000,0x88102408000000,0x89001808000000,0x90042808000000,0x888002050000000,0x88810050000000,0x880042090000000,0x82088090000000,0x80908090000000,0x80850090000000,0x8a001210000000,0x88102210000000,0x88801810000000,0x88082810000000]
  | 56 => [0x920004041000000,0x904020041000000,0x980001081000000,0x900204081000000,0x180090081000000,0x1400a0081000000,0x160001201000000,0x120104201000000,0x104210201000000,0x104120201000000,0x120084801000000,0x1040a0801000000,0x980002042000000,0x180810042000000,0x900420042000000,0x140820042000000,0x182001202000000,0x180102202000000,0x140202202000000,0x102204202000000,0x100610202000000,0x100520202000000,0x180801802000000,0x180082802000000,0x100a04802000000,0x1004a0802000000,0x920002044000000,0x120810044000000,0x900202084000000,0x100a10084000000,0x1020a0084000000,0x100920084000000,0x122001204000000,0x120102204000000,0x120801804000000,0x120082804000000,0x160002048000000,0x122004048000000,0x120410048000000,0x106020048000000,0x182001088000000,0x180102088000000,0x140202088000000,0x102204088000000,0x100610088000000,0x100520088000000,0x120401808000000,0x104202808000000,0x904002060000000,0x104810060000000,0x9004010a0000000,0x1408010a0000000,0x1400820a0000000,0x1020840a0000000,0x1009040a0000000,0x1004900a0000000,0x106001220000000,0x104102220000000,0x104801820000000,0x104082820000000]
  | 57 => [0xa10004041000000,0x604010041000000,0x640001081000000,0x600104081000000,0x250001201000000,0x210104201000000,0xa04001401000000,0x204090401000000,0x604001801000000,0x210084801000000,0x640002042000000,0xa01004042000000,0x602004042000000,0x600410042000000,0x241001202000000,0x201104202000000,0xa00401402000000,0x240801402000000,0x240082402000000,0x202084402000000,0x200904402000000,0x200490402000000,0x600401802000000,0x201084802000000,0xa10002044000000,0x210810044000000,0xa01001084000000,0x602001084000000,0x600102084000000,0x201090084000000,0x212001204000000,0x210102204000000,0x210801804000000,0x210082804000000,0x250002048000000,0x212004048000000,0x210410048000000,0x205010048000000,0x241001088000000,0x201104088000000,0x206001408000000,0x204102408000000,0x210401808000000,0x205001808000000,0xa04002050000000,0x204810050000000,0xa00401090000000,0x240801090000000,0x240082090000000,0x202084090000000,0x200904090000000,0x200490090000000,0x206001210000000,0x204102210000000,0x204801810000000,0x204082810000000]
  | 58 => [0x460008041000000,0x604010041000000,0x488010041000000,0x448020041000000,0x640001081000000,0x600104081000000,0x480108081000000,0x440208081000000,0x480050081000000,0x440060081000000,0x460001101000000,0x420104101000000,0x404210101000000,0x404120101000000,0x604001801000000,0x488001801000000,0x420044801000000,0x408204801000000,0x404208801000000,0x404060801000000,0x640002042000000,0x602004042000000,0x482008042000000,0x600410042000000,0x482001102000000,0x480102102000000,0x440202102000000,0x402204102000000,0x400610102000000,0x400520102000000,0x600401802000000,0x480042802000000,0x400608802000000,0x400460802000000,0x422008044000000,0x40a020044000000,0x602001084000000,0x600102084000000,0x402208084000000,0x402060084000000,0x422001104000000,0x420102104000000,0x420042804000000,0x408202804000000,0x448002060000000,0x40a004060000000,0x406008060000000,0x408410060000000,0x4400420a0000000,0x4020440a0000000,0x4005080a0000000,0x4004500a0000000,0x406001120000000,0x404102120000000,0x408401820000000,0x404042820000000]
  | 59 => [0xa10004041000000,0x920004041000000,0x890008041000000,0x904020041000000,0x980001081000000,0x900204081000000,0x890001101000000,0x810204101000000,0xa04001401000000,0x888001401000000,0x820044401000000,0x808204401000000,0x804208401000000,0x804060401000000,0x980002042000000,0xa01004042000000,0x881008042000000,0x900420042000000,0x881001102000000,0x801204102000000,0xa00401402000000,0x880042402000000,0x800608402000000,0x800460402000000,0xa10002044000000,0x920002044000000,0x821008044000000,0x809020044000000,0xa01001084000000,0x900202084000000,0x801208084000000,0x801060084000000,0x821001104000000,0x810202104000000,0x820042404000000,0x808202404000000,0xa04002050000000,0x888002050000000,0x820408050000000,0x808420050000000,0xa00401090000000,0x880042090000000,0x800608090000000,0x800460090000000,0x820401110000000,0x804202110000000,0x904002060000000,0x809004060000000,0x810408060000000,0x805008060000000,0x9004010a0000000,0x8010440a0000000,0x810401120000000,0x805001120000000,0x808401420000000,0x804042420000000]
  | _ => []

def byPoint (g p : Nat) : List Nat :=
  if g = 0 ∧ p ∈ hot then point0 p else
    (catalogue (Fin.ofNat 15 g)).filter (fun x => x.testBit p)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
private theorem table0 : ∀ x ∈ catalogue 0, ∀ p ∈ hot,
    x.testBit p = true → x ∈ point0 p := by decide +kernel

theorem byPoint_complete (g : Fin 15) (_hg : g.val ∈ [0,9,14]) :
    ∀ x ∈ catalogue g, ∀ p, x.testBit p = true → x ∈ byPoint g p := by
  intro x hx p hp
  by_cases h : g.val = 0 ∧ p ∈ hot
  · rw [byPoint,if_pos h]
    have hg : g = 0 := Fin.ext h.1
    exact table0 x (hg ▸ hx) p h.2 hp
  · rw [byPoint,if_neg h,List.mem_filter]
    have eg : Fin.ofNat 15 g.val = g := Fin.ext (Nat.mod_eq_of_lt g.isLt)
    rw [eg]
    exact ⟨hx,hp⟩

end MatchingRows.RootTables

namespace MatchingRows.Orbit.Separated

theorem classified
    (checks : ∀ y ∈ roots, RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ y) [y] = true)
    (reject : ∀ k : Fin 1013, ¬ Extends (PlaneCases.factor k.val) 9 14)
    (f : List Nat) (hv : Viable 0 f) : f ∈ allSurvivors := by
  apply cover_from_roots _ f hv
  intro b hb y hy mem
  apply accepted hb _ reject
  apply RF.root_sound (g := 0) hb.1 mem (RootTables.byPoint 0) accept
    (RootTables.byPoint_complete 0 (by decide))
  exact checks y hy

end MatchingRows.Orbit.Separated

namespace Hi

/-- Inspect the upper half of a binary block. -/
def step (k : Nat) (rest : Nat → Nat) (x : Nat) : Nat :=
  let upper := x >>> k
  if upper = 0 then rest x else rest upper + k

/-- Highest set-bit index on integers fitting in 64 bits; zero maps to zero. -/
def index : Nat → Nat :=
  step 32 (step 16 (step 8 (step 4 (step 2 (step 1 (fun _ => 0))))))

private theorem step_correct (k : Nat) (rest : Nat → Nat)
    (hr : ∀ x, x < 2^k → rest x = x.log2) :
    ∀ x, x < 2^(k+k) → step k rest x = x.log2 := by
  intro x hx
  let q := x / 2^k
  have hp : 0 < 2^k := Nat.two_pow_pos _
  rw [Nat.pow_add] at hx
  have hq : q < 2^k := (Nat.div_lt_iff_lt_mul hp).2 hx
  simp only [step, Nat.shiftRight_eq_div_pow]
  change (if q = 0 then rest x else rest q + k) = x.log2
  split
  next h => exact hr x ((Nat.div_eq_zero_iff_lt hp).1 h)
  next h =>
    rw [hr q hq]
    symm
    apply (Nat.log2_eq_iff (by intro hz; simp [q,hz] at h)).2
    constructor
    · rw [Nat.pow_add]
      exact Nat.mul_le_of_le_div _ _ _ (Nat.log2_self_le h)
    · rw [show q.log2 + k + 1 = (q.log2+1) + k by omega, Nat.pow_add]
      exact Nat.lt_mul_of_div_lt Nat.lt_log2_self hp

theorem index_eq_log2 {x : Nat} (h : x < 2^60) : index x = x.log2 := by
  have base : ∀ y : Nat, y < 2^1 → 0 = y.log2 := by
    intro y hy
    have cases : y = 0 ∨ y = 1 := by omega
    rcases cases with rfl | rfl <;> decide
  have h64 : x < 2^64 := Nat.lt_of_lt_of_le h (by decide)
  exact step_correct 32 _ (step_correct 16 _ (step_correct 8 _ (step_correct 4 _
    (step_correct 2 _ (step_correct 1 _ base))))) x h64

end Hi

namespace Hi

def safe (x : Nat) := if x < 2^60 then index x else x.log2

theorem safe_eq (x : Nat) : safe x = x.log2 := by
  unfold safe
  split
  next h => exact index_eq_log2 h
  next => rfl
end Hi

namespace MatchingRows.RF
open MatchingRows.Orbit
def highWalk (byPoint : Nat → List Nat) (check : List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0, rem, acc => if rem = 0 then check (sorted acc) else true
  | fuel + 1, rem, acc =>
    if rem = 0 then true else
      (byPoint (Hi.safe rem)).all fun x =>
        if x &&& rem = x then highWalk byPoint check fuel (rem ^^^ x) (x :: acc) else true

theorem highWalk_eq (byPoint : Nat → List Nat) (check : List Nat → Bool) (fuel rem : Nat)
    (acc : List Nat) : highWalk byPoint check fuel rem acc = walk byPoint check fuel rem acc := by
  induction fuel generalizing rem acc with
  | zero => rfl
  | succ n ih => simp only [highWalk,walk,Hi.safe_eq,ih]

end MatchingRows.RF

namespace MatchingRows.Orbit.Separated

def nextRows (y : Nat) : List Nat :=
  RootTables.byPoint 0 (Hi.safe (allowed 0 ^^^ y))

def visitChild (check : List Nat → Bool) (y x : Nat) : Bool :=
  let rem := allowed 0 ^^^ y
  if x &&& rem = x then RF.highWalk (RootTables.byPoint 0) check 4 (rem ^^^ x) [x,y]
  else true

/-- Seven successive candidates for the row covering the highest remaining point. -/
def slice7 (check : List Nat → Bool) (y k : Nat) : Bool :=
  (((nextRows y).drop (7*k)).take 7).all (visitChild check y)

private theorem append_slice {xs : List Nat} {f : Nat → Bool} {k n : Nat}
    (before : ((xs.drop k).take n).all f = true)
    (after : (xs.drop (k+n)).all f = true) : (xs.drop k).all f = true := by
  have both := congrArg (fun l : List Nat => l.all f) (List.take_append_drop n (xs.drop k))
  simpa only [List.all_append, List.drop_drop, before, after, Bool.true_and] using both.symm

theorem root_from_slices (check : List Nat → Bool) (y : Nat) (nonzero : allowed 0 ^^^ y ≠ 0)
    (len : (nextRows y).length ≤ 56)
    (a : slice7 check y 0 = true) (b : slice7 check y 1 = true)
    (c : slice7 check y 2 = true) (d : slice7 check y 3 = true)
    (e : slice7 check y 4 = true) (f : slice7 check y 5 = true)
    (g : slice7 check y 6 = true) (h : slice7 check y 7 = true) :
    RF.walk (RootTables.byPoint 0) check 5 (allowed 0 ^^^ y) [y] = true := by
  rw [← RF.highWalk_eq]
  change (if allowed 0 ^^^ y = 0 then true else (nextRows y).all (visitChild check y)) = true
  rw [if_neg nonzero]
  have last : ((nextRows y).drop 56).all (visitChild check y) = true := by
    rw [List.drop_eq_nil_iff.mpr len]; rfl
  exact append_slice (k := 0) (n := 7) a (append_slice b (append_slice c (append_slice d
    (append_slice e (append_slice f (append_slice g (append_slice h last)))))))

end MatchingRows.Orbit.Separated

namespace MatchingRows.RF
open MatchingRows.Orbit

/-- After the other rows have been selected, any successful last row must
equal the uncovered mask. Testing that row directly suffices for coverage. -/
def forcedWalk (byPoint : Nat → List Nat) (check : List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0, rem, acc => if rem=0 then check (sorted acc) else true
  | 1, rem, acc => check (sorted (rem::acc))
  | n+2, rem, acc =>
    if rem=0 then true else
      (byPoint (Hi.safe rem)).all fun x =>
        if x &&& rem=x then forcedWalk byPoint check (n+1) (rem ^^^ x) (x::acc) else true

theorem forced_sound (byPoint : Nat → List Nat) (check : List Nat → Bool) (fuel rem : Nat)
    (acc : List Nat) (h : forcedWalk byPoint check fuel rem acc=true) :
    highWalk byPoint check fuel rem acc=true := by
  induction fuel generalizing rem acc with
  | zero => exact h
  | succ n ih =>
    rw [highWalk]
    split <;> rename_i hz
    · rfl
    · apply List.all_eq_true.mpr
      intro x hx
      split <;> rename_i fits
      · cases n with
        | zero =>
          rw [highWalk]
          split <;> rename_i last
          · have eq : rem=x := by
              have e := congrArg (fun a => a ^^^ x) last
              simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using e
            subst x
            exact h
          · rfl
        | succ n =>
          apply ih
          rw [forcedWalk,if_neg hz] at h
          simpa only [if_pos fits] using List.all_eq_true.mp h x hx
      · rfl

end MatchingRows.RF

namespace MatchingRows.RF
open MatchingRows.Orbit

/-- Sequential checks consume the witness stream only when reaching a complete factor. -/
def runChildren (exec : Nat → Nat → Option Nat) : List Nat → Nat → Option Nat
  | [], tape => some tape
  | x::xs, tape => match exec x tape with
    | none => none
    | some later => runChildren exec xs later

theorem tape_ran_child {exec : Nat → Nat → Option Nat} (xs : List Nat) {tape last : Nat}
    (ok : runChildren exec xs tape=some last) {x : Nat} (mem : x∈xs) :
    ∃ a b, exec x a=some b := by
  induction xs generalizing tape with
  | nil => contradiction
  | cons y ys ih =>
    rw [runChildren] at ok
    cases h : exec y tape with
    | none => simp [h] at ok
    | some b =>
      simp only [h] at ok
      rcases List.mem_cons.mp mem with rfl|m
      · exact ⟨tape,b,h⟩
      · exact ih ok m

private def verifyLeaf (cert : List Nat → Nat → Bool) (v : List Nat) (tape : Nat) : Option Nat :=
  if cert (sorted v) (tape%65536) then some (tape >>> 16) else none

def tapeWalk (byPoint : Nat → List Nat) (cert : List Nat → Nat → Bool) :
    Nat → Nat → List Nat → Nat → Option Nat
  | 0, rem, acc, tape => if rem=0 then verifyLeaf cert acc tape else some tape
  | 1, rem, acc, tape => verifyLeaf cert (rem::acc) tape
  | n+2, rem, acc, tape =>
    if rem=0 then some tape else
      runChildren (fun x prev =>
        if x &&& rem=x then tapeWalk byPoint cert (n+1) (rem^^^x) (x::acc) prev else some prev)
        (byPoint (Hi.safe rem)) tape

private theorem leaf_sound {cert : List Nat → Nat → Bool} {P : List Nat → Bool}
    (sound : ∀ f w, w<65536 → cert f w=true → P f=true) (xs : List Nat) {tape last : Nat}
    (h : verifyLeaf cert xs tape=some last) : P (sorted xs)=true := by
  unfold verifyLeaf at h
  split at h <;> rename_i passed
  · exact sound _ _ (Nat.mod_lt _ (by decide)) passed
  · contradiction

theorem tape_forced (byPoint : Nat → List Nat) (cert : List Nat → Nat → Bool) (P : List Nat → Bool)
    (sound : ∀ f w, w<65536 → cert f w=true → P f=true) (fuel rem : Nat) (acc : List Nat) {tape last : Nat}
    (h : tapeWalk byPoint cert fuel rem acc tape=some last) :
    forcedWalk byPoint P fuel rem acc=true := by
  induction fuel generalizing rem acc tape last with
  | zero =>
    by_cases z : rem=0
    · subst rem; simpa [forcedWalk] using leaf_sound sound acc
        (show verifyLeaf cert acc tape=some last by simpa [tapeWalk] using h)
    · simp [forcedWalk,z]
  | succ n ih =>
    cases n with
    | zero => exact leaf_sound sound _ h
    | succ n =>
      rw [forcedWalk]
      split <;>rename_i hz
      · rfl
      · rw [tapeWalk,if_neg hz] at h
        apply List.all_eq_true.mpr
        intro x hx
        obtain ⟨prev,after,run⟩ := tape_ran_child _ h hx
        split <;> rename_i fit
        · apply ih (tape:=prev) (last:=after)
          simpa only [if_pos fit] using run
        · rfl

end MatchingRows.RF

namespace MatchingRows.Orbit.Separated

def tapeSlice (y k tape : Nat) : Option Nat :=
  let rem := allowed 0 ^^^ y
  RF.runChildren (fun x prev => if x &&& rem=x then
    RF.tapeWalk (RootTables.byPoint 0) (checkImage rowFactor) 4 (rem^^^x) [x,y] prev else some prev)
    (((nextRows y).drop (7*k)).take 7) tape

theorem slice_success {y k tape : Nat} (ok : tapeSlice y k tape=some 0) : slice7 accept y k=true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨before,after,done⟩ := RF.tape_ran_child _ ok hx
  by_cases fit : x &&& (allowed 0 ^^^ y)=x
  · simp only [visitChild,if_pos fit]
    apply RF.forced_sound
    apply RF.tape_forced _ _ _ tape_pass (tape:=before) (last:=after)
    simpa only [if_pos fit] using done
  · simp [visitChild,fit]

end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first0 : Nat := 0xa10004041000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_0 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0xa10004041000000) [0xa10004041000000] = true := by
  exact root_from_slices accept first0 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x6195613360ef61034f4fb81760bfb6bcb90fb4ef0b0f2eb8620f5c193ba75fe0603f602fb978b483623f4cd9219761d9b6d9b257b6dc4d9cb250077c07dc4dccb2edb2e82760026cb5cd606747a75edf4277b38729770460173e09c9245e0c5e617350d7b8e0b3e28cddaabf3bfe49b24a15084250754f22aaa84922934e3f7e936714d58a0733b462778b572f12907e3dca43658ca648752ca22dd03c2d41e7406027f202d274f36f8357f533292c3988fa88fd88f988feabd8ac083b694974497107e24997083a3b154992abc888c988ca32d0ac7888ce88cd2be0af51af202c99499021594dc90f5a3b102160074a4d750f074d70a9b10f0006f006f2a9900f050f02270001e03b6d4976497307e02c4027e92759424542402790027008390f5902c10239216507490f5e49950f5d215d4dcd) (by decide +kernel))
    (slice_success (tape := 0x67cb9f517958793465117add306da14da17858ba7cbd6660585aa23dad162ebd4cda623c617650d044f93d763ef198ce976990b39743982b638e6c865d7b42b95cac31c4b9175e2c5bec5c4c5ea35e5c5e1e5deb5dbe5d0c5c1c09ccb8e7b3e529c1343a5d5e32635c7c101e04ae146425e75cdc74b474e4876f684a86da870fa1c2a0ed578232a8a0b85752b87abae4521933387e228df09edf885f901d3d3a31678c7131f722d324ca18b9750abb9a46cdb64bb74d6066ac31918896c8512d649a790078447ad8acb95e298be85050afc18f9e8fa8afe566677cb821c0aa11620c219061da173d232293ee6c976d8a6e776d3a64fa12d291de8c3e6cda4e5d101d110d918d2e1d9e094b2d1bba9f5442ba4229721057ed31aa30688bed5be93c9030ac9b489b728ba38bc52fb73ba0245d0c5d6c909f8340ad92f3a6a39e698f1792773d733ef443a329c42d2128716c4094d33cf0323a3ea7110e04ad03516c831461) (by decide +kernel))
    (slice_success (tape := 0x2eec7d06b5993afa0c1798cd982891dd6cd95d5d5c7994d63ea07bae3f4e7b261b70976a8c3d8ab643275edcb38042702970046712d54adc6c47b83e901e3d3931608c7631f090b69746968632663cf732392ca52dd73c2e406741e027f502d586bd2e994de986bea9f083ee83ed35b924193b790b80845d52b79f003e7052c73fc7ac88844e844d2d903cd0af802ce0b9aa137924294df952c049ea6c0083fd3fc00b700880a9e0129512922830031086cd13693e872940043812a549ef6c076c17b9af137abdf84a074a02087012a2845e83fe52b06c109f073cc02ea93e7786ce3e80136a2947043b2cd02da035c93fd73fd02820030068eb3829a60d36799c4951ba930a5ca940c9b016a6f53df2905954d956ca9f906fc0879aa06a44294aa0876a521a46ce885a9eda697b5cd9a54dad115d094f85a8d548a03a6940304de868e8681168b867f350361856610567c85d780be869312220690014256978685868704aa70a08684f24cf18bab64e60611422638d25e058f840372af20572) (by decide +kernel))
    (slice_success (tape := 0xaeb68f027dc6a44081196806a0ec6baf370aa0b96a137bad3f4d1b777b23505730af870a86dfa1c7a0bd575732ada0e85787a17da1485c499b4d9b7558bf5ea65e598ba64f254925aaad5072934d3f7d14d29360bcf0bcca7a2473c4336969079f976803aeb3a447811a8f077dc36fc756c9603a5fe7602cb97db4866936222754da8a0033b162702f7c67046d399270a0bc6a163709a0e96baa64f9bb44bbbf6e709d8795109cda606047a0b5cea856a6a69e6ababd8f10a5ae907d3dc943628ca14872) (by decide +kernel))
    (slice_success (tape := 0x649951b996cd930f9c4a60ec61044f4c619261342ee97d031bb918535033367a512e4b2e610268169e0a68bb67f4a60e8cd8aabc34887e388e358af07e3d8e32aa688af758ad4f094fc9a28dad6b5dbb45b145b434c934a129394191293a419403fc11c403f9b33e11c159fdb33d59fe4d6d58aea28e5db84f0a4fcaad6835f935fa9bfa9bf9aae97a23bcf5bcc9336c73c3795d7843b81260bcb90cb4ecb6bf0b0c2f796703b59a3af90c106516b91057ee7903721774b374e3793331c331a93bfd4a1249b50845b1be0b0907d906ea0bf909610931091306910991072106f10c010c060b7108b00c360db10c310db60df00cbd0bcd09d90a690c790b3b0a9d06310a090a9e08710e160e1106610a3905a108a10ade06e901ad069607ae0996b21eb1e107ad077d0e41084609660936b21d0d93b1bd0b0a0add0d3306130d030d630d040d64081107e1084109140d94b1e40b530cbe0bce0c7a09da0a6a0b3805d10cc60cc108e08fad905aa6f26d8f92f6a853a5adbabebbba9cd944fa343943a6b83d96838ab3879f685bb879750f333d585f5e1d5de88bc24f82a8d258fb74f68b508f9dafe1b01193ed9f869d80bb4195174ad94320a0696877bae122d6bb997e278df7b74ea2385dbd2fb06f862f1557f2) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first1 : Nat := 0x920004041000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_1 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x920004041000000) [0x920004041000000] = true := by
  exact root_from_slices accept first1 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x63bf4f7f36705d1a47e05cd06407626f62cf46c7629f62ff634063076007168064606430be064a77638f47805c0f42a7144229a7049063ef58202f473dfa1c5aaa88382091393d9d8d1943f748d5a5451cba7c2266bfa1174f52aa78a1124f573a6048a91cf81c8aa08344208a53350462a78a51350662a27a779d6047257a72472740c01c2a01b0913e3d9a43f58d1e48d72d022e003caa421540902852033266bb7c278cdaaab890793dcd8ca34367487774f18b52aaaf9362934950704f2714d03f7949278a0233b662723bfa49b74a1008472ca72dd23c2941e5406227f702d76f8157f02f17) (by decide +kernel))
    (slice_success (tape := 0xa6d18d4ba6cd91099e857c099e7f8d7b513019eda66bbe22b04da903a6b6a0069e9899518f6192c19df59b89a6809b6a9e55a9337337768a76ea704a717c71dc6c7a5cba636c60c717704f8c6a876397723c663c2070479e71ac720c30b16c3c714c729c4a91726c9169a7023d6a8f5da8e23077102da24787cfa402828fa3429baf7f2f0ead195d469e90aea6a2839a9dd8987a58ea150d2ec7981748f09e688f2d3d0a31978b80322763caa8526aba90f37bf31f950f6d7d438c6e97e37b6388537a019a53876369c762d77a315f1f67b75ff015c090508d3719bd8793699789d73414624715fd616a5d6a65365ee093038d6779d151817bd91fb01ea81ed890d96d6a1b4264b7ae671f68737110922347747d6cf773ea6ea76d0a64ca10f291ae8c0e6caa6f21774a6ec1a605a6fd9c405bd19122b03d915294825d008d029eaf87ffa8dd9ed373ae73d1b01f90c2969290f271315ca07bf26d5072d6440a5f56a6b79e998f4792a7917194a194fc47fd3d8748e96c609f373d50308a3ed7) (by decide +kernel))
    (slice_success (tape := 0xad81a5d5385aa5dd38529d30388a9d393882a0395a099c0c415aa4f156e9868e55aa5689554aa0306ff0ad88997e868797c79977554255a26ff9568056e0add8ab0cadd0ab0497ce5a00a4f89c05415256b85538555054a8532837f25598529853585628537255f852b65643225055b0547852f822975448570255084be1450053b853d7541853af53a756e8568854d80fc510c2454736052a650545a7cda7fda327aecd9a1d920d971d99ed75c776391ae25b2a759959a9a5609cf536c79e157d8b1325412228b0039082e79a9e41baae9aa50039379afea9651a42675a7c574c904cf0540f5437591011228656848c851c863c55f956421aa7693046674a40856685dc369785ac842c126540f2288003605fc142c01e3784900912845c501f68fa0e2083fc1bc585f652aa5566120584d0869c85e085460f92827c39f72d30375729d004b05f9157902fd7) (by decide +kernel))
    (slice_success (tape := 0xa7dc81ffadc2373a1db894999c3c3eed92bd5bb2a5f95f4d84c697539b73a9538ebf7dd0a470823968aa973e9b4919f75c4da14c6b7f36daa1796a5a928d3ebd1ba792d0111d4e6d7cc7174d4cb97d27881db0209ecd8dab6de0a747531f5467ad77a357a1d79640a3b6a8063a4146169d969e388047858043da921752ef52e7781aaedb7fb7962ea2c71d17) (by decide +kernel))
    (slice_success (tape := 0xa1576a2f871ba7ac7fefadb237991e18852f98ac9e082fab8bb96f1968107ae77b47aed27fbf8746a498303b9589a46844db994d4e948e24a01911adad18ad31a65788ae1d4da91d95e61de8a06295c199bd4ed97e513e3194413f219ad1777a6fa995d7117d521217ad50f251b251521f2d6973708d6b8340395b935bc379f377b377233463738309a76b532f5a63fc24403bba0c4078736ee91e4868e3705d6af31efd4aa978131e7079c376b244b922f422c4252120e421141b661a541b961bd41a241994139410641424115412a40fa412140ee4192515440dc71aa622512221228120711f94204120111a76256425e620b4a1826bdf86eb80b61d88a3f2945f807f9bbf75396dbd70e272cd71129f4d9eef7392570355c6796296161d286f3d58c0714d794a70bf6a66a932a57d741a70aa9d0995917569956157d09f6094b010bd4e0d668216ed621a66e20fcd97c66552586050ad97969db0a94d7ed78dc280569ebf9f9996a973b295016916769079a1744974269e296dda95474b10438056c27672734b6fc9702933c554d0af0676f0a4a098e9) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first2 : Nat := 0x890008041000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_2 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x890008041000000) [0x890008041000000] = true := by
  exact root_from_slices accept first2 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x89ab897b4b75613717f44c02895889284b5938b24c7143054c67431389b88978614117e24b83894b89184c144b3738c40d7188eb88c82a530d13053361a7180588bb88f80d670d052a450525182a61934d0f4c044b5f4bb94c4f4acf4bc24cdf1f1e176e4cafb659b5fd491f4bef4a9f42cb4c614b71b5bbb4f9b61b49f749df496449940cee09834a3f4d15b6aab40d0c6b494fb1b848072ac7b11a4ae34b2fb6754a6f) (by decide +kernel))
    (slice_success (tape := 0x69ab80ab978b6a9b57191f8f97bb208c55bb854884dd69db30591fcc873b809837a4374695db8891960b725e755a4eae8e3e719e5efc490c8c5146a3804b690b401a8b31ba7f13a6b71652584d1bb7e35c1f0a8b18ff8ad44d13525086ab5ebf8afb840f7d7015685bef7f788ad00ba36097162086a35be75eb715608af37d787f7084072909290140130bab116903e903e114040a8318f713aeb57511615c17ba77609f1628140dbc94b71e96fb801b93f896cb788e939b523499cb8138939883186ae87adb7cbb707e4e8e93fb51ed8fd88fab72f799fb80184ff450545a671bf091eb7f8882b85a37620a18ed8c1b8beb785e13dd7ef58e58131d91bb918b1f5074531b2693cb74856b246e6d8f7b84fb84ed1ac44d0d861b3a14593355785661825b57b3545468d8867b1e54113e5414858b849b4cad2ff4866850248578853b846b528855e285bb36b4377412260e3d83db29f3092e04d30fb16953467a4a631286840b410e28a303831be65f8c5fbc42e3843b860886032d53) (by decide +kernel))
    (slice_success (tape := 0x819b30da834b3910836638e27b3b7d1b43c77ca665dbbd69985830fb8ea659777c8b81b63a928c4b8b2b30e92d758e8b31160f7545d039002a1504f53c6365f63f9365a37d663fa465b47b867aab45c07d367b5643b797eb7b6b8c667d4b0f6598683a822d6538d22a0504e5324b8c81972b97797b0b7ceb43377bbd902d909b9838322a3d076c3794bb3eb04af11b6098be966b2f015eccb3704260298004573b09b5aa0c073f5d8a9b5c943d4a31e08c2e6cea91ce12c55d4eb84d31503c1d40572dc72cb541d0280502e520ec6b8b211c199c44b08b5b640e8d0b3f70969b7c2b472d20bc7a7b6b5b8a0b8a586afb90cb767a201879a81f9c7bfb90fb48dd47e9948b915b3d959508487e912b3dc5822b312b810b45aa95ba999b5174456bb7ae888b83ab1d55588b778759a7118598dbbd9445677ea1b78a7c5b82eb3632988841b52a92b0de157b31fa7bcb45da8a6b89fc8a463d378a2cb36120c15c77bc0a689c1fef165bb69c603b7d4566381a707b656466634665af8abc657815986b6667803f9f7aa57a9c3f403e487a40148b016b) (by decide +kernel))
    (slice_success (tape := 0x81fb1e08925d202c922d7d218bce7cf18ce84fc78de88f068ebb5de666233e43647867a37a4b9b1b1c078dea7ee686db6bee993b99a93e1b205c5514b54a550422f287fb8dfb7734bca35f2c20471ff4687bb67b6047166773646b2b683970275ff815c867bf7a395f17954b957b95ab951b8d9076d8b79e8a7ab52c451a996bbb7f454a87cbbb09828b7f2b594f39a2882bb899b94783989aeb81c046f563588a779a2b870b6a3e6e098d9b62df876b69cf7a099a5b885b3f0b9abb816b474b990b483b6e399a8b81604830) (by decide +kernel))
    (slice_success (tape := 0x5777466a6a6b6a2b6a017feb1da8924b5f5c7b4192f87b1193887fbb921b7bd71a93500351598d6b179960ee518979d97bd18d6f930b1fb892ab478a65e1927b7b9b933b1a3314c447ab66117e9b7e2177ce7ddb314d5e185ea5b8c6bce844554f0cbc507dc87ee87e687efb11f17d7b28d9413303b9134d525b0c9bb80fb3b27e3b71c375864eee6733660bb8bcb88c327b5b375b03534856124c225d3b72136f735f830d9772433c3366433e53658333ed66d35d62616315f5653e5ee85fb30935480bb9d71f3014a6b4fd1896150615f617a616e6174617e41806177614d61844190cb4eab4310a6cb497b48715c61686166db2ebb28b07810f310f010e84b22a012106c1b29eb2b8b2511566147615a3b35c015616b61716188818c6b3b9b40e16260ab6b45eb3e30db215361937574239e6196c80db6acb74c68ba88c9d9658bd047292449dbc365e5265738d3b710a6448ba06678b89df624f341d8f4b942b8f1b900b81cb6bdb6bbb2e43945b883dbd5d462bba5c66e667168ccdbd366fa7726289dbbbe8bc32bc5d750bba328d3f9058879b699f19b5906b991d46f9) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first3 : Nat := 0x460008041000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_3 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x460008041000000) [0x460008041000000] = true := by
  exact root_from_slices accept first3 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x31f874ea31688c7e74ba6069b74688529ed28dff7e2f33353d31901668478762a1cf578f32a58702a0e0a0b5575f86d718b324c722de5213bae9b871b64646c6bb917507509c1a649cd2a13f37005ba39a824742a05e9ab23f021df4a5a79ae2bb8eb94e9a7e25659d8e9a2278239a522574b7242497b21ca00794273e17989f41a72aa7b0f48b0d4177b3222927041f47a966147b99927993391a3414c365e48169990948399a898162483247496e3e81c990098f19487a91293dc0991946fd90698d9295198a7eb79c76dfb52eb9d548091f355fb60937986f3a802d6738d02a0704e7) (by decide +kernel))
    (slice_success (tape := 0x4fd45893587c5dd79be435e4792958dc31b95e7ea19f5c6e8e2fa271797f9f3642a6667c622064a4b8649df49b88a16f8cff74a9937c5730576560f9a0dfa10f2faaa25f2f288e0bbac68f8330d88302819f3644391681d6834f59638bdf53646a795f7292ea1e241dc45f6e30ff5dcf56247c727ca28b7265948aae94d2212e15b465c34276b77b8e8f7e9020febb18b951679616f7641f98cf6b4f6b999b02976866ff7ce0183569f06bc97b007c422ee87274) (by decide +kernel))
    (slice_success (tape := 0x85cd54b954aa68c9700abdfa9db271d741578550b5eb25279f0685de2537b6068560b1cd124532772a670547bc712467b1e57314b617328724779fc772f9123568ba70199dc241472a77055787d38ecb3039a49f37c6a210a20537c2a4392e6da3a92e68a7614475a7913014a7993010a1ed45f52feda047a300a889a767447645f6a1e8a2c5a2c68e9ebaf1a311303a87d72fe88e9bbaf28fe3a8a18e6b7600a739a4998ecea04136a6a5ef7c9da61f7c6da4d23e81a5bfa58f80a0857320d2a28f1e9755760c7b4c8f51cf94074c7f4b8f31079c71a62276295a6912f5567f5527566fa3e7384728920372a55c2e980b423cd11065bb5f1035a3b7a52c80d746278250984043099847430a1cc2825706301062a3b0bb5aa52f80d0bdc93ab037b01032462037b72b20b1383979a29735772bb0a290357026d000f0) (by decide +kernel))
    (slice_success (tape := 0x41249cf39ac341869cc394369bd63347a263b76b50b783afa566b962a596a7cfa7ff5b8f345f7ded51a7338f7da071b459d334237574312f5dfe5ac2a97f822fa67f33fe32283078a8ef31988b8f83913d018f2691633d61a70f8f5690a4a6afa85f6ab763c7981848ff98772ec815009e6258e79dd2a24887c21020a34f46940ea07f2282821950a40f9ba29c143614674937f45389677957aab5e350af9793537971779c07a4ffa4e9539f539740f450c4b5f79780676c673c3607718457bc40e737e7) (by decide +kernel))
    (slice_success (tape := 0x72e4966f9f711d99baac743366972f754542859d5339547a67e56fdabd76a91f98eda4a2581c22a9b5c7b8c0b890b5056e79584c6ed922799962451240048085444f96297eb997a980c979c694798ed980098219884192319269926190458ee1932957244d397544ba807f197df955d997d9841b) (by decide +kernel))
    (slice_success (tape := 0xb888327fb85b58654e9f70e975325a02676567357089bbc025444e17ba21642f10c770957959bbdd7755bccb669f2f7d2f58772563d576f570c56d95b82657ec25a4b41a73f5b6bd62550fd763a5127787a519d475159902bc2a8d4690758ca8903988229465670c66dc69a6bbf1ba5346e7bc42bd38bd5246352e386ba36be5ba3c89e572836fbebab5bad3bb005946436a6db66de6bb33bb766e1639aa69896c065916ba6f0d854c3769c66a376a1f230e6d306e4662d6635116a96306602e972f9b581a045c5a792258d3715aa6dfa017909fa691837276a37990664ca80796534607a3df3a306473bdfb64438a4034f762ce911e7120a94f8dc4a84e8ef79949a46f44d9958d80e6a1ffa37f39da7157bc27a76f447e6dc7798294e29fbf439a955da2ef83b96f47bd23963f1d1572d7967e9f827420ba9c1d7576966ac676b044bda51d394a72a74447bb22952d433a8fb7324f309d4fa031b25e706e3072b06e00bb4c5cf06a965e8fbb6b39907130bbb67100bbe464f077f07a0073af773077c03470654777007790) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first8 : Nat := 0x640001081000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_8 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x640001081000000) [0x640001081000000] = true := by
  exact root_from_slices accept first8 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x34a832f8332833580d3034c0346233ec336d3432336a33e833b734303415335c0d3232cc32c826b000d034603507350533b53417473801323aff3e503c373fa03c600e7047fc479f48e815452dd33c283e303f2045bf45ef4580467f46402e2d452f455f14aa47c0488b4820470c2d71476048503140320f15153260323f329030ef31102c082dbb2de82db827c92def27992deb2dec2e1c2e182c382d582a4e2d5b2d8b2a4d2d881c9006102ccf2c682cfb2cc82cf82c792ccc2d282d2b2c492ccb2c982d5c2d8c2a492d8f2a4a1c922d5f061226b92bd82ba126792bdb2ba32670009029982ae72ab727880e8229c82b102a8728a8290b28d529f829050e8f147a2a58299b281f27b8278b27282b182962284b296528422818299c28d82a520e8529082900147728a229f2296729972848296028122b12284027802990272027b0281528db281c28ab29fb2a8f287829cc1c38293729cb287b293529cf275027e005aa281b2a222a2b2ab5299f14702a5b2ae02a8c2abc2b1b0e88278229952ae529c52ae22a572abf147d299228172a272a282b702ab226c028d0293229302ab028d228a728d72a8229f729c028101c30287014781c3b0e8c147f0e8b05a80010004029fc2a2c2a5c2a2f2a5f1c3229ff05a029c7293c27e8293f29c2287205a2275828dc147229f0290c2a5028a029020e8729382ab82a8828ac2a202b402a8026f0290714752a5528df290f29f528a50e8026c826f82660269026fb266226100018293b2abb2b4226f22a252a8b2a8528af) (by decide +kernel))
    (slice_success (tape := 0x3c1c3cbb48b83bef3f8f46a82cb43ddb2d113e0b3dac3dab3d1c3d7c2fc53ecb3bcc1537404f3efb42d341cc416c44f544cf30552f6c10570ed7374c37af36ec19872d43386c389c3a7835b805e02ce10ee539bb0eb53a40395b39eb2e4f3a1b3aab38be3aa838bd1ce03a1806600ee23a4539b8395839e839882bc12e7f0eb22e4c2e7c26e20102355d359f35152b82359c351226420078377b38fb38cb38f838c81c62377805d03688371b2da13718368b3838067035c836eb1985389b374b2d46386b37a80ed535f83658362836bb392b37db38082e5037ab19822d4136e83748389838680ed23559359835172b80359b35102640007c35fb365b37d82e573928362b380b36b801f8271808aa34ab3b28097d335b0250277b3bbb2edf2c812edb30b0308b3b2c097a335f2c212bf8060932cf32cb3bbc2e013cab30b2308f08a802b90279097e052e052d0a301efc1ff224d21ff01de924d019bc09790529052a060b00d900991efb1c8b1dee19bb3c653c323e523fa20130473c3af80e754582455b467b452b45bb45eb2e2a464248222d73476214ad47c2488f4852470831123142329230eb3262320b1517323b47f83e322dd13f22479b48ec15473c2c) (by decide +kernel))
    (slice_success (tape := 0x440c3bfc0ee043dc3a4746103bbf1efe34671ded33b02e043ca81c8935023500341230b7308c19be47983f272dd63e3747fb48ef15403c2f317831a831c20eb02f382f952f002fc22f682e482ff8305230002e780b5206402ea81055105226e001002ed824d730b5308819b93297311730e832083267314715103238) (by decide +kernel))
    (slice_success (tape := 0x22827483c183c1b3a7c35bc443cbe233b5846db46d82c512cb13ddc3d4c2cb63ddf2ce33d4f3b5c3f883beb3f8b3be805e206002bf12c2832c332c62f922f0740dc01983b7a3f583b0c3f5b3b0f05b22f022f9706422eac368c368f383c06722da335cc371f371c3c1f3cb848bb3bec3f8c46ab2cb33dd83daf2d133e083da83d1f3d7f44f044cc2f6f3ec842d441cf3bcf15303ef8404c416f2fc03050105036ef2d440ed0374f37ac1980386f389f473b01353afc3fa73c673e573c300e7745ec45bc4585452c455c467c2e284645479c47ff48eb15422dd43c2b3f253e3547c54825488814af470f2d7647654855320c314515123265323c30ec31153295437c39bc434c43ac44cb44f739ec395c44904454431c431f398c2bc32ffb30572e7b30073437341048272d7447c7488c4857470b476714a8) (by decide +kernel))
    (slice_success (tape := 0x3d483d783d183ce846df46ac32c13ad32bd34617445144973e98428f419f410c413c15ac42bf401c31c0300536bf392f362c365c380c35fc37df2e553d4b3d1b3d7b3ceb46dc46af32c43ad12bd131c73e9b410f15af428c419c413f42bc401f4612445644923002380f36bc362f365f392c35ff37dc2e523b383feb40783fe8425841f84249407b41fb422840a83b683b0b3b083f5c3f5f019c40d83b7805b03bcb3ecc40483efc41cb42d61535416b413840183e9c419b428b42bb15ab41083bc8404b3eff3ecf42d141c8153241683a1f38b93a1c3aac38ba3aaf1ce2066215a8401b3e9f4288413b419842b8410b434f43af44c844f244534495395f39ef2f3b2f052f902f6b2fc72e4b43df46153a421ff7336f33eb1dea33b24528458745b84678455845e846472e2f) (by decide +kernel))
    (slice_success (tape := 0x437f39bf317b31ab0eb731c5440f3bff0ee7025527780a3534c51ff533ef33683bb81ef9346534352edc24d53c353c623fa53e550137473f3afb0e724438bdff0602440b3bfb437b317f31af43db434b43ab2f3f3b3c3fec41ff3fef425c407f424d41fc407c40ac422c3b6c44083bf843d8437843a843484318431b2fff317c31ac2f3c2ffc0b50377f38cf377c38fc38cc38ff1c6005d2) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first9 : Nat := 0x980001081000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_9 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x980001081000000) [0x980001081000000] = true := by
  exact root_from_slices accept first9 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x477b104b0e60245012704a705900567038803eb03b504d803e5012d015a0538047202ff02980240020805980425032b0427032202f8047503b80532012003e803e00157038204d2042204780328042002f205920320024d047f0200029002f503bb02fc038b04db056f035804a501db03f704a2035b03f204a0023002c801a002fb0502050bb0e404700150053bb106056cb0ed059b012a0248047cb10104acb1030537b0ee015d047b02f705070508b171b0e100e003b003f003f5b0e303b2038703b7056204d704af02f001d20350015801d80128015f012f01a50038b0a004dc050c053c050f053f01d004df01ac04a803fa02c003ff04ab035201a8023803bc015204d003ec0530038003e2012503fdb0ea0568038c0500b1400560011003e70155053503bf03ef04d50385012200e80118006500b0011b00600000003003f8b0e9b14201120505056b0565038f) (by decide +kernel))
    (slice_success (tape := 0x17f0182c1850179c14fcb50918bc14cc152c17cc161c176c170cb473b49415ec165816ac18feb4c5b45b0a5e155c19410dddb2f8b22eb27b0f2bb28a06eb07ab0f5bb298b2bb0e90014b164cb3adb41cb3f7b4300adc158c15b7b34e149c017c18ec186016dc173c0fec119c11cc113c10dc0f8c104c0eccb390146c128c134c140c135eb35ab33c122c13ac143c12bc0fbc116c107c0efcb2fcb29cb27c0f2cb2b907ac06ec0f5cb22cb2880e97014c125c131c13dc12ec101c11fc10ac110c078d075d07100740069d06ca07b806c8078f069f018d05c009c20c500c2009b70ce00c9db1d80c600baf0b900bd8092c092b0bad0b6b05f00ae8b19f08600abf0dac0980b1ff09500a520dd708ca0a2008c00e600b1c0e0a0b1e08fa0dd00a500c9f0c270c620ce7b1dc0c5709c009b00d7b080008300d1b0d1c0d7c0d4b062bb19d0987b1fd0abd0aea086709570dab0e300a8509f008900e370a870650068009fd089b0a8a0e3c0a880e3b065b068b0ae5b192086cb1f2095c098c0ab20da7080b0d700d170d40083b0d100d7706200c2b0c9209bc09cf0c5b0ceb0c6db1d70b120a5f08f00b100ddc0e6b0e000a2d0a5d08cb08c10ddb086b0da0095bb1f00ae70ab0098bb1900bd50b9b0ba2092709200ba005fb0b600c6f0c90b1d20cec09cd0c2c09bb0c5c07b506c70750071b078006900692074b06c5078205cb0180) (by decide +kernel))
    (slice_success (tape := 0x197019d01a001dcb1e2b1dfb1d9b1d601d3b1f401f101e671e5b09901700176017c0161015201b351f7b1eeb1ebb108511c0119010d011300f8010400fe00ec01cd01d0b1ca01c701c4001c21d9719db1a0b01c81c4b1c7b1cab1cdb1d001d6b1d371df7099d1e571f1b1f4b1e6a152b176b170b161b17cb11cb0f8b119b113b104b0ecb0feb10db1e271dc7197b10881b381eb71ee71f7724cc099f1e681e501f1c1f4c1fecb533213c216c2450b58c240c194c0a2c0e61194bb58e245718fc0a5cb4c7b45c135c146bb397b35eb33b134b140b128b1fd7b55f21b716b8251a248724b71afc1b201c10108a1ee01eb01f701b3a16ba21b0248024b0251b18eb16db173b186111fb12eb10ab101b110b125b13db131b25a71b5b21e0221025dc236023fa23ca23fc239a233b25db23671ac01a901b801bb022a72277257b1a6b1a3b22472067230b22db155b19460dda0fbb116b143b12bb122b13ab107b0efb2097254726001beb20371fab20fb212b20cb19ab) (by decide +kernel))
    (slice_success (tape := 0x1dc01e20197c1fd0b55d20301fac20cc212c20fc19ac158bb34c15b0149b017bb5391fe31fdc15e016571580b3a21640206c1fa7203c209c1b501c1c25ab1b2c1af724bc2510248c21bc16b7173016d0186d18e025d7236c233023f6239023f023c0236b25d0221b21eb131013d012e011f011001010125010a01f7c1b371ebc1eec1087) (by decide +kernel))
    (slice_success (tape := 0x17714970ad714c714f715bbb41716a7b503182717fcb49bb47db343b3fbb43f18b7185c179715871647b3a0165515e70a53b450b4ca18f3186c173716d718e7194d0dd61557b2b6b2700f200f5007a0b292b2f2b223b28706e001400e9c1767170717c716171527b55224c11fdb1fe1b53db583245b19400e6a0a2119472401b581245c21312161b4c8b4570a5118f1248b251124bb21bb16b5134014001351b330b39b1460b35412801f471f171e5c1e65099219a01be01a601a301b8c1bbc212020f0254b230022d022ab227b1acc224b20c0260c25701a9c203b1fa0209b206b194a0dd11550143012b011600fb013a0122010700ef013531287b351b39cb337134714671407b285b2770f270f5706e7b221b2f7b297b2b407a701470e9b101712e7110710a713d711f712571317143712b713a7122711670fb710770ef70fe7113710d711970f8711c710470ec71df01d6c1d301feeb536206022dc230c2240165a15eb16abb476b496b479b499b50617fb18201af01b2b224c227c22ac1acb1d3c1d671d9c19dc1a0c1d9024ce257c1a6c1a3c22a0227018bb14cbb50d16a015bcb41225ac22d7230720f72127254c1dfc1dcc1e2c) (by decide +kernel))
    (slice_success (tape := 0x1a971bb71b871ac7179b185714fb182b17f71c171b271afb0170149014c00ad014f01b571c1b19a71a671a371be71b8b1bbb19771a0719d72090260725401becb3af164bb3f0b432b4180adb25a01b5cb55024c3b34118b0b43db3fc1790185b20c72577260b1a9b) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first16 : Nat := 0x440060081000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_16 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x440060081000000) [0x440060081000000] = true := by
  exact root_from_slices accept first16 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x308282808e8aae13fd80cc99bf1057a2afa403858f22cd858f04f8da8dc3fdf0cce9bf335c12da805d935f335f1403f3a6148a84f8aa8dba7aa35503975a341a66d9d1336e182439ce15b923713a1138123ae639ce337115b90a11691eda7ad9d115b3475e3a34336e359b04d545b625b365ad6a66a59b281218241aa504d5059e259e0ab4191ea75e15b605ad4ae661daa92497fe9594d882939a77f298289809f374137a387f9846985b9528a55e0377336b3891989494b354c1338c35b025b32534a56104c20597581b17c893a977f8991e95a3582b928e9372e35192649351e2b892e343a3d357b26db357c2bbb29ea387e30ce2e5e3a3a2e3639ce30c92e592af9387929ed372928ee39c9282b3de92cdb91ee7f8d846a894a891d7fee1dad924e809b55e5528d4c115b305b005615534d4c2582bd87fe5a3085be4b30828e7f2e594a39a5882e37a1374336b1377138c159707c8e81b33a95355400703597351a2b8a351d264a359536e5198f0edf2d4a389537a73745386538c537751c6805da38f5377738c738f735f53927365536b737d72e5d380536253657362736b5380735f739252e5a37d537a53747386738972d4d36e70ed8198836873835368535c52daa37153717067b) (by decide +kernel))
    (slice_success (tape := 0x8293820b379dadb73586a42ba3983582b0753524b07d3520a37139d7a3a12e64a4312e60a36d3a22376d9d47a410be17a37739d33a21a368a355a35681ae5950a38537988297376881ab595482c3ab73814b5a9dbe18adb3820e9d41a41cb0793526b0703522a3893a0d9d2cadaeada4a5c99d263a018353a5c3a223a380549a5490835ea415a22b5ab354934b903a0883234b998357835bae33ab6dae30ab645abb832ba5ca9d2f5499adadada7a5c09d253a051e1badb5379a7feaa7a9403a5bc45b94ad70a1d0a350531a5460ae6087fa9eaa828a7f2aa4079baa469da3470ea8195819e84f896a80a8dea66863904f55aa7a4f503a6548aaa110a1151cfb03c91e1e007400fb0eab195b04ca19eb210b0edb198b1a1b06791cf913bc0eac0edc13ec1e19210c195c198c0e59057924fc04cd19ec03ce13eb1a1c0de8030b0e5b23a813bb24f8) (by decide +kernel))
    (slice_success (tape := 0xa78aa39a3580a02ca48a8247a75fa36fa66f81b767257c8a594e639559e45ad2561375f082672589a8951da953499fafa02f5a12a45fa48fa7ee7f473947800782179bc7a488ada2adaaa4587fd7ab139c21ad76558a56d05a109d20a5c5862c4ce059203a0782f799de9c515bc2a6ea) (by decide +kernel))
    (slice_success (tape := 0x3a039d233943ad7582f39c27a5c65bc69bc1a48dada9ada17f417fd182118001a6e9a45d9c5756d34ce35a14592499dba7eb5589ab1186293a91818581b57c8d672039cd80f581e51a188245812559b459735af003ca28ea13ef400f7f6b5a445a741b0d8035815380337fa3372d806580c5808e7f457fd582158005394183b3a2e539d1a3751d7aa30aa4332e66a3a32e62a31b400a808b8213800380c33a3fa3d52e32397100f8a29f35782bb8357f26d8a29839a16e19837d946b882d5949a345195f0eaf469a9bad828d7f2da4053584a429a77982631a1f3a2419ef3a938187595281e739a36e1e6a854f8e829158f4837aa8d9820c924a882a946c4c23a7e95922) (by decide +kernel))
    (slice_success (tape := 0x1e1c3593a788a418a29ba2e1a308a75d210f8351a3d380f3a86883b1a2e7a758a1d537d3a1d69bf7a22136236723a7189c885a70a403386338039c237f43924da7ae7fed3591a77da38da3d1a29ca3199bc39d17809d37d1a2291d7d5465531d85ba5495549d5b96a5ce80f180c1a6ee9ce76e1a38f1818382f19c259bf581a985bd21089d45376a80999d153fda9c559ce575e55a3355e34c154b3304cf29ef13bf0ccd30ca9c9d9c8e1ecd524593ab387d52899bc556d5558d4ce5a1d3a35380f739caa2e3a37380637fd3a3d73a389ead87fd39d52e30a75aa36a3a279faaa45a8127a86cbe09ae65546383b71b0e1d7953193945ad731b0a1eca5ab999dc814993a993ac524783295a99258e5a765a465a425a721b098031815180377fa1ab719c999c8ca71cbe089c8a9c9aa890ae35ab69ae36ab615241258d2388aba11ec999d9) (by decide +kernel))
    (slice_success (tape := 0x8295379f03cd28ed83796e1d469883b54008376f2d4804c829e882653a0f0cca4b9d81ac392138f330cd835c8355595613e881e181817f6982c113b8832136536a8382f556d63621546655e6561654964ce64b364c174c264b955a16592659e6597659b667265af55a3675e75ad075f55ab16a863651258a5243639636814f56a7ec8209adb11dae372a94699ba9a4011d7e808980c79d4338913861387aa0289d28a5cd9ea99fa88067558e3801531e528e534e549e36834f5363931ece3dea38311c6aaa79a6ed9c535bc0835958f6403d8261a02b9d2b3a0a8061808c400d9fad3fdd469f837e2d4f392381e39c9e93ae5a409eae9bae946e3893) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
private abbrev first32 : Nat := 0x90050201000000
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 160000000 in
theorem root_32 :
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ 0x90050201000000) [0x90050201000000] = true := by
  exact root_from_slices accept first32 (by decide) (by decide)
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x0) (by decide +kernel))
    (slice_success (tape := 0x6cd36d336d8264f364935e2110148be06c9f918011046205173461d3219851246e7f96c0afed8fa08c36784d91d68f9693e612db79085058232bac394e54aa1921c8afc9acb1666f7cb07ad09b1d77f3ae8f9a4a510151c152465ae55b7324be9b3a77d57e8a7f1c11d2ae11ab50ae137890aba07895970d764991fd75d09a0d99dd1ad55a435a7373031f641c0474766e5b1b088f90744793e06b1082d083308e708030815080367fa093b68ff0941693b094107cd08c0091a07af050408fc096e061fc130b4e7813cb7848706878787f01971099e09a109200522051db8c3018db6b064fe091d07e6d7efe11f473631711188b18c116b190ce9a2e9b1e76791c008c2d91cd6ce912c26af850066b28) (by decide +kernel))
    (slice_success (tape := 0x583373236d631ad623546f56be4390d1733d765c4e26666c4e867cb370767ad36ae09a0891f89708786099d8746775d46f2f764f6eff70d4abb899c052385a981ed01ed41b1423712593523d93938310939099c38130ae479c699ca4ab809ca0ab889c6aa721ae43ab70be0ba8b2802d5a897f985a59802881481b105a5f5aa05a8f2597ae6c5ad95b69ab4875ee91e024f113b123a1be10a865ae6f75fc5ab85adc75e85a3c82b05a3f91e37f80be0eab78a899ae34ab68ae37ab609c93a7159c829c909c8482c8832813b2124e258c1b4e109e16ce1b541e9b1ecb10a41f5b250b246b16d4219b249b13ce130e1b0b18de100e10fe172e11ee1ae9187212de1bfb25ce23ec23b9234c23e9238921fb21cb234b25c92329) (by decide +kernel))
    (slice_success (tape := 0xae7790ea77626d0774952357740264d96eb76d1964c76d796eac6f0c735c8bfd919d6cb910e21b321f781ee81eb810829b2178b6ae2a99f0512251e276631ea023d16f177489649778b5745f96c3788693f096f38013a6359c61ae4f7aed506693c01c181af51b28ae29762f96f011d112f125b623d24e6325b21b4bae8964bf1bf85a6f505d4ffd99f38010ae4a9c72a62664ef7ccd0ff2247076035ac56d376e4164f777f56e7c6edc72fc762c5a6ca8a2a73a9fc09c76a6257f1a8e6812f2584f1232) (by decide +kernel))
    (slice_success (tape := 0x70b26ee36f1375c8763390cd6d5f582f6f301aec7444787d9a1699e6971692062348be0273386afd7ae84e607cc870507340767f4e00668f6e8366736ca321a412c1231121d361f98fc696e650437cd67af68c0691a6aff161c978f0aa21acd1afb1ac215e424e48100b10fb511b172b91c893d88f888c2878306d4f6cef6da4650f64af6eb36d0364c310e1108123531b3177646f0f6eafae7390ec735f91981f7e74938bf86d1f6cbf1eee6d7f74041ebe64df9a2d2498a883775b64a966778f8d6f48124b4e1873fb6d9b1e9825a9246870cb9c7ea62d9fc8a733a8ab51c294088fb873198fe81ea4247424a41231a8799a316f33774173e1258f70b16d814e0351e472ff93f38fa38fd09c62a729a631a8919fc3648f8f706689) (by decide +kernel))
    (slice_success (tape := 0x5a77730765096e876d496ee76e6277e97637582c12547efd8e501314a8bba62ea71d9c8b9fe676195ae3248e21a0783321d070532200109b16cb9a4c6cfc6d2c1ec86d5c6c9c6ccc1f58918391b39c989c8d9fe0524093a861e518c277ec78b31af36f4d774273676ec976679b3c7893be335837732078636ef96f296e64748c6b2d93c38f731b2e745a510296ddb00a6e998fbd4e31221978e325d4236925d378d8236e78acbe3278a878c178a978adae0cab98ae0eab30be3078c078e2acf0ace8be31ad0878d9accaac42afd24e30aa3a233321e925d2236f2332221821e823f2239223f423c2236825d54e1d73e20ff125b12203775e73fe6cff70ce522351de6e5e4e7d7475511e4e4d78c525cb234f5e3b6d2f6d9e1b5225af) (by decide +kernel))
    (slice_success (tape := 0x7f056b1311eb4ff89a359b257e7190d5765f6ae31c1e737f8c106ccf91b012e418e21869173216d277d6584925b524a05ac65b55789678e06d677461235070d264bc64ec648c61b5171261e621be248821b816b2251224b878b06edf78804fe36b00706d25cc78db4e5021f86f5070704e204e80500050606b306e42791078501012110212e210a213d211f212521312734673795a471f606ca793dd23126da275cb6cd76b3678568be38c1313d418e462039fcb9c7b9c9b96d8940d93ad6ecf6e9f731f) (by decide +kernel))
end MatchingRows.Orbit.Separated

namespace MatchingRows.Orbit.Separated
theorem checked_roots : ∀ y ∈ roots,
    RF.walk (RootTables.byPoint 0) accept 5 (allowed 0 ^^^ y) [y] = true := by
  intro y hy
  simp only [roots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact root_0
  · exact root_1
  · exact root_2
  · exact root_3
  · exact root_8
  · exact root_9
  · exact root_16
  · exact root_32
end MatchingRows.Orbit.Separated

namespace CoverObstruction

lemma fold_bits (l : List Nat) (p : Nat) :
    (l.foldr Nat.lor 0).testBit p = true ↔ ∃ x ∈ l, x.testBit p = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma encode_set (s : Finset (Fin 60)) :
    ∃ w : Nat, ∀ k, w.testBit k = true ↔ ∃ p ∈ s, p.val = k := by
  refine ⟨((s.toList.map fun p => 2^p.val).foldr Nat.lor 0), ?_⟩
  intro k
  simp [fold_bits, Nat.testBit_two_pow]

lemma thin_of_unique (w : Nat)
    (h : ∀ i j, w.testBit i = true → w.testBit j = true → i = j) :
    w &&& (w-1) = 0 := by
  by_cases ex : ∃ i, w.testBit i = true
  · obtain ⟨i, hi⟩ := ex
    have hw : w = 2^i := by
      apply Nat.eq_of_testBit_eq
      intro j
      apply Bool.eq_iff_iff.mpr
      rw [Nat.testBit_two_pow, decide_eq_true_eq]
      exact ⟨fun hj => h i j hi hj, fun e => e ▸ hi⟩
    rw [hw, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
  · have hw : w = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      simpa using Bool.eq_false_iff.mpr (fun hi => ex ⟨i, hi⟩)
    simp [hw]

lemma cut_bit (t w g k : Nat) :
    (((t >>> (w*g)) % 2^w).testBit k = true) ↔ k < w ∧ t.testBit (w*g+k) = true := by
  rw [← Nat.and_two_pow_sub_one_eq_mod]
  simp [Nat.testBit_shiftRight, Nat.add_comm]



open MatchingRows MatchingRows.Orbit MatchingRows.Orbit.Separated

set_option maxRecDepth 20000 in
set_option maxHeartbeats 100000000 in
private theorem incompatible :
    ∀ x ∈ allAt 0, ∀ y ∈ allAt 9, Compatible x y →
    ∀ z ∈ allAt 14, Compatible x z → ¬ Compatible y z := by
  unfold Compatible thin
  decide +kernel


set_option maxHeartbeats 50000000 in
theorem exclude : StarIndex.H2 := by
  let allowed (g : Nat) := ((0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000 : Nat) >>> (60*g)) % 2^60
  let incident (m : Fin 15) := ((0x2a0220020808000842110800400080511000410004040c008802082020003080481000010200c440400410001003c000082080008003c020010008040003c104004040000003f000000202000000fc002000100000003f010100000000000ff000000000000000ff000000000000000ff : Nat) >>> (60*m.val)) % 2^60
  let thin (n : Nat) := n &&& (n-1) = 0
  let legal (g : Nat) (b : List Nat) := b.length = 6 ∧ b.Pairwise (· ≤ ·) ∧
    b.foldr Nat.lor 0 = allowed g ∧ ∀ x ∈ b, ∀ m, thin (x &&& incident m)
  let compat (b c : List Nat) := ∀ x ∈ b, ∀ y ∈ c, thin (x &&& y)
  let pairs (g : Nat) : List (Nat × Nat) := if g = 0 then [(9,14),(10,13),(11,12)] else
    if g = 9 then [(0,14),(3,8),(4,7)] else [(0,9),(1,6),(2,5)]
  let viable (g : Nat) (b : List Nat) := legal g b ∧ ∀ t ∈ pairs g,
    ∃ c d, legal t.1 c ∧ legal t.2 d ∧ compat b c ∧ compat b d ∧ compat c d
  rintro ⟨s, allowed_mem, matching, partition, intersections⟩
  choose w hw using fun g i => encode_set (s g i)
  let B (g : Fin 15) := (List.ofFn (w g)).mergeSort (fun a b => decide (a ≤ b))
  have memB (g : Fin 15) (x : Nat) : x ∈ B g ↔ ∃ i, w g i = x := by
    exact List.mem_mergeSort.trans List.mem_ofFn
  have end_ok : ∀ (p : Fin 60) (m : Fin 15), (incident m).testBit p.val =
      (0x5000600220014008400880208011000a000c01040108011000a0202020401080110201020200840088005000604020404040804100220014200410081010082008400888008801040202040208011000a000c80044008401040201040108011000a400240042008201020202040108011 : Nat).testBit (15*p.val + m.val) := by decide +kernel
  have needed : ∀ (g : Fin 15) (p : Fin 60) (m : Fin 15),
      (0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000 : Nat).testBit (60*g.val + p.val) = true →
      (incident m).testBit p.val = true →
      (0x1fedbef6efdbf6f77bf5bff76df7edf6fdf6df8fffe3fff8fffe3fff8 : Nat).testBit (15*g.val + m.val) = true := by decide +kernel
  have shaped (g : Fin 15) : legal g.val (B g) := by
    refine ⟨by simp [B], ?_, ?_, ?_⟩
    · simpa [B] using List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
        (by intros; simp_all; omega) (by intros; simp; omega) (List.ofFn (w g))
    · apply Nat.eq_of_testBit_eq
      intro k
      apply Bool.eq_iff_iff.mpr
      rw [fold_bits]
      change _ ↔ (((0xfffc3ef80fafa00f3bbfb03bed00eeaeefc0bef00bdbdcf43b5efe00e7db781eef77db7007715f55fdd75f5f003c3740d75d7ddf5d5c1dd01e7d77fa4b5ea76c0beee5fa2a83ababebbbaf00cccf3cf3f3f3f033333cf3cfcfcffc003cf3cf3f3f3ffffc0000fcfcfcfffffffff000000 : Nat) >>> (60*g.val)) % 2^60).testBit k = true
      rw [cut_bit]
      constructor
      · rintro ⟨x, hx, hbit⟩
        obtain ⟨i, rfl⟩ := (memB g x).mp hx
        obtain ⟨p, hp, rfl⟩ := (hw g i k).mp hbit
        exact ⟨p.isLt, allowed_mem g i p hp⟩
      · rintro ⟨hk, ha⟩
        let p : Fin 60 := ⟨k,hk⟩
        obtain ⟨i, hi, _⟩ := partition g p ha
        exact ⟨_, (memB g _).mpr ⟨i,rfl⟩, (hw g i k).mpr ⟨p,hi,rfl⟩⟩
    · intro x hx m
      obtain ⟨i, rfl⟩ := (memB g x).mp hx
      apply thin_of_unique
      intro k l hk hl
      rw [Nat.testBit_land, Bool.and_eq_true] at hk hl
      obtain ⟨p, hp, rfl⟩ := (hw g i k).mp hk.1
      obtain ⟨q, hq, rfl⟩ := (hw g i l).mp hl.1
      obtain ⟨r, _, hr⟩ := matching g i m (needed g p m (allowed_mem g i p hp) hk.2)
      have hp' := hr p ⟨hp, (end_ok p m).symm.trans hk.2⟩
      have hq' := hr q ⟨hq, (end_ok q m).symm.trans hl.2⟩
      exact congrArg Fin.val (hp'.trans hq'.symm)
  have agree (g h : Fin 15) (gh : g ≠ h) : compat (B g) (B h) := by
    intro x hx y hy
    obtain ⟨i,rfl⟩ := (memB g x).mp hx
    obtain ⟨j,rfl⟩ := (memB h y).mp hy
    apply thin_of_unique
    intro k l hk hl
    rw [Nat.testBit_land, Bool.and_eq_true] at hk hl
    obtain ⟨a, ha, rfl⟩ := (hw g i k).mp hk.1
    obtain ⟨b, hb, rfl⟩ := (hw g i l).mp hl.1
    have mem_other (p : Fin 60) (hp : (w h j).testBit p.val = true) : p ∈ s h j := by
      obtain ⟨q,hq,hv⟩ := (hw h j p.val).mp hp
      exact Fin.ext hv ▸ hq
    apply congrArg Fin.val
    exact Finset.card_le_one.mp (intersections g h i j gh) a
      (Finset.mem_inter.mpr ⟨ha,mem_other a hk.2⟩) b (Finset.mem_inter.mpr ⟨hb,mem_other b hl.2⟩)
  have has_extensions (g : Fin 15) (hs : g.val ∈ [0,9,14]) : viable g.val (B g) := by
    refine ⟨shaped g, ?_⟩
    intro t ht
    have ranges : ∀ (a : Fin 15), a.val ∈ [0,9,14] → ∀ u ∈ pairs a.val,
        u.1 < 15 ∧ u.2 < 15 ∧ a.val ≠ u.1 ∧ a.val ≠ u.2 ∧ u.1 ≠ u.2 := by decide +kernel
    obtain ⟨hh,hj,e₁,e₂,e₃⟩ := ranges g hs t ht
    let h : Fin 15 := ⟨t.1,hh⟩
    let j : Fin 15 := ⟨t.2,hj⟩
    exact ⟨B h,B j,shaped h,shaped j,agree g h (fun e => e₁ (congrArg Fin.val e)),
      agree g j (fun e => e₂ (congrArg Fin.val e)),agree h j (fun e => e₃ (congrArg Fin.val e))⟩
  have listed (g : Fin 15) (hg : g.val ∈ [0,9,14]) : B g ∈ allAt g.val :=
    at_mem g hg (B g) (classified checked_roots PlaneCases.rejected) (has_extensions g hg)
  exact incompatible _ (listed 0 (by decide)) _ (listed 9 (by decide)) (agree 0 9 (by decide))
    _ (listed 14 (by decide)) (agree 0 14 (by decide)) (agree 9 14 (by decide))
end CoverObstruction


theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1.H2 :=
  StarIndex.main CarrierIndex.toPacked CoverObstruction.exclude
