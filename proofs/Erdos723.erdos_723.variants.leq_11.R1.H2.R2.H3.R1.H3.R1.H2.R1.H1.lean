import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1
import Mathlib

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

private theorem pairOK (g : Fin 15) : pairAt g ∈ base.powersetCard 2 := by
  exact (by decide +kernel : ∀ g, pairAt g ∈ base.powersetCard 2) g

private theorem mediumOK (j : Fin 15) : matching (matchingAt j) := by
  have cert : ∀ i, (matchingAt i).card = 3 ∧
      (∀ e ∈ matchingAt i, e ⊆ base ∧ e.card = 2) ∧
      ∀ x ∈ base, ∃ e ∈ matchingAt i, x ∈ e ∧
        ∀ f ∈ matchingAt i, x ∈ f → f = e := by decide +kernel
  obtain ⟨a,b,c⟩ := cert j
  refine ⟨a,b, fun x hx => ?_⟩
  obtain ⟨e, he, hx', h⟩ := c x hx
  exact ⟨e, ⟨he,hx'⟩, fun f hf => h f hf.1 hf.2⟩

private theorem exteriorOK (p : Fin 60) : valid (labelAt p) := by
  have cert : ∀ i, (labelAt i).card = 2 ∧ (labelAt i ⊆ allM) ∧
      ∀ m ∈ labelAt i, ∀ n ∈ labelAt i, m ≠ n → Disjoint m n := by decide +kernel
  obtain ⟨a,b,c⟩ := cert p
  refine ⟨a,fun m hm => ?_,c⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (b hm)
  exact mediumOK j

private theorem matchComplete {M : Finset (Finset P)} (h : matching M) : M ∈ allM := by
  have hsub : M ⊆ base.powersetCard 2 := fun e he => mem_powersetCard.mpr (h.2.1 e he)
  have hc : M ∈ (base.powersetCard 2).powersetCard 3 := mem_powersetCard.mpr ⟨hsub,h.1⟩
  have cert : ∀ m ∈ (base.powersetCard 2).powersetCard 3,
      (∀ x ∈ base, ∃ e ∈ m, x ∈ e) → m ∈ allM := by decide +kernel
  apply cert M hc
  intro x hx
  obtain ⟨e,he,_⟩ := h.2.2 x hx
  exact ⟨e,he⟩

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

private theorem groupInj : ∀ i j, pairAt i = pairAt j → i = j := by decide +kernel
private theorem labelInj : ∀ i j, labelAt i = labelAt j → i = j := by decide +kernel
private theorem tableA : ∀ g p, allowed g p ↔ ∀ m ∈ labelAt p, pairAt g ∉ m := by 
  unfold allowed
  decide +kernel
private theorem tableR : ∀ g m, required g m ↔ pairAt g ∉ matchingAt m := by 
  unfold required
  decide +kernel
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

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1.H1 := by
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

