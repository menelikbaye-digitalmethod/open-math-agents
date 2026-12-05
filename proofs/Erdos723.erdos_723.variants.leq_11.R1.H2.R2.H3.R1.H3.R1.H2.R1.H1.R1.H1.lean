import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1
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

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  refine ⟨matchingAt, labelAt, fun i => ⟨pairAt i, pairOK i⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact groupInj i j (congrArg Subtype.val h)
  · intro i j h
    exact labelInj i j h
  · intro C h
    exact labelComplete h
  · exact mediumOK
  · exact exteriorOK
  · exact tableA
  · exact tableR
  · exact tableE
