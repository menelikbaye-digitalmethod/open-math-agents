import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R2.H1
-- Credit: @denstu473

/-! Pure-kernel proof of `R2.H1`: constructs the explicit bijection `(Fin 8 ⊕ Fin 72) ≃ ↥V`
from the `0x35a5807` exterior-meeting bitmask on the 8 heavy rows and 72 light 2-secants. -/

namespace Erdos723R2H1Proof

open Finset

private def starAt : Fin 8 → Finset (Fin 16)
  | 0 => {0, 1, 2, 3}
  | 1 => {4, 5, 6, 7}
  | 2 => {4, 8, 9, 10}
  | 3 => {5, 8, 11, 12}
  | 4 => {0, 6, 11, 13}
  | 5 => {1, 7, 9, 14}
  | 6 => {2, 10, 13, 15}
  | 7 => {3, 12, 14, 15}

private def pairOf (k : Fin 16) : Fin 8 × Fin 8 :=
  match k.val with
  | 0 => (0, 4) | 1 => (0, 5) | 2 => (0, 6) | 3 => (0, 7)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4) | 7 => (1, 5)
  | 8 => (2, 3) | 9 => (2, 5) | 10 => (2, 6) | 11 => (3, 4)
  | 12 => (3, 7) | 13 => (4, 6) | 14 => (5, 7) | _ => (6, 7)

private def starsSet : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

private def rowsSet : Finset (Finset (Fin 16)) :=
  (Finset.univ.powersetCard 2).filter fun r : Finset (Fin 16) =>
    ∀ s ∈ starsSet, (r ∩ s).card ≤ 1

private def VSet : Finset (Finset (Fin 16)) := starsSet ∪ rowsSet

private def pairsList : List (Fin 8 × Fin 8) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

private theorem starsSet_eq : starsSet = Finset.univ.image starAt := by decide

private theorem starAt_mem_starsSet (a : Fin 8) : starAt a ∈ starsSet := by
  rw [starsSet_eq]; exact mem_image_of_mem starAt (mem_univ a)

private theorem starsSet_card : starsSet.card = 8 := by decide

private theorem starAt_card (a : Fin 8) : (starAt a).card = 4 := by decide +revert

private theorem starAt_inter_card_le (a b : Fin 8) (h : a ≠ b) :
    (starAt a ∩ starAt b).card ≤ 1 := by decide +revert

private theorem pairOf_lt (k : Fin 16) : (pairOf k).1 < (pairOf k).2 := by decide +revert

private theorem pairOf_injective : Function.Injective pairOf := by decide

private theorem mem_starAt_iff (a : Fin 8) (k : Fin 16) :
    k ∈ starAt a ↔ a = (pairOf k).1 ∨ a = (pairOf k).2 := by decide +revert

private theorem stars_disjoint_rows : Disjoint starsSet rowsSet := by
  rw [Finset.disjoint_left]
  intro s hs hr
  rw [starsSet_eq, mem_image] at hs
  obtain ⟨a, _, rfl⟩ := hs
  have h4 : (starAt a).card = 4 := starAt_card a
  have h2 : (starAt a).card = 2 := (mem_powersetCard.mp (mem_filter.mp hr).1).2
  omega

private theorem mem_VSet_card_ge_two (v : Finset (Fin 16)) (hv : v ∈ VSet) : 2 ≤ v.card := by
  rcases mem_union.mp hv with hs | hr
  · rw [starsSet_eq, mem_image] at hs
    obtain ⟨a, _, rfl⟩ := hs
    have := starAt_card a; omega
  · have := (mem_powersetCard.mp (mem_filter.mp hr).1).2; omega

private theorem rowsSet_card : rowsSet.card = 72 := by
  let allPairs : Finset (Finset (Fin 16)) := Finset.univ.powersetCard 2
  let badPairs : Finset (Finset (Fin 16)) := Finset.univ.biUnion fun a : Fin 8 => (starAt a).powersetCard 2
  have hall : allPairs.card = 120 := by
    simp [allPairs, Finset.card_powersetCard, Fintype.card_fin]
    decide
  have hbad_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 8)) (fun a => (starAt a).powersetCard 2) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro r hra hrb
    have hsub : r ⊆ starAt a ∩ starAt b :=
      subset_inter (mem_powersetCard.mp hra).1 (mem_powersetCard.mp hrb).1
    have hle : r.card ≤ (starAt a ∩ starAt b).card := card_le_card hsub
    have h2 : r.card = 2 := (mem_powersetCard.mp hra).2
    have h1 : (starAt a ∩ starAt b).card ≤ 1 := starAt_inter_card_le a b hab
    omega
  have hbad_card : badPairs.card = 48 := by
    rw [Finset.card_biUnion hbad_disj]
    have hterm : ∀ a : Fin 8, ((starAt a).powersetCard 2).card = 6 := fun a => by
      rw [Finset.card_powersetCard, starAt_card a]; decide
    simp [hterm]
  have hbad_sub : badPairs ⊆ allPairs := by
    intro r hr
    rw [mem_biUnion] at hr
    obtain ⟨a, _, hra⟩ := hr
    exact mem_powersetCard.mpr ⟨subset_univ r, (mem_powersetCard.mp hra).2⟩
  have hrows_eq : rowsSet = allPairs \ badPairs := by
    ext r
    simp only [rowsSet, allPairs, badPairs, mem_filter, mem_sdiff, mem_biUnion, mem_univ,
      true_and, mem_powersetCard, subset_univ, not_exists]
    constructor
    · rintro ⟨hr2, hall_s⟩
      refine ⟨hr2, fun a hsub => ?_⟩
      have hle := hall_s (starAt a) (starAt_mem_starsSet a)
      have hinter : r ∩ starAt a = r := inter_eq_left.mpr hsub.1
      rw [hinter, hr2] at hle
      omega
    · rintro ⟨hr2, hno⟩
      refine ⟨hr2, fun s hs => ?_⟩
      rw [starsSet_eq, mem_image] at hs
      obtain ⟨a, _, rfl⟩ := hs
      by_contra hgt
      have hge2 : 2 ≤ (r ∩ starAt a).card := by omega
      have hle2 : (r ∩ starAt a).card ≤ r.card := card_le_card inter_subset_left
      have heq : r ∩ starAt a = r := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
      have hsub : r ⊆ starAt a := inter_eq_left.mp heq
      exact hno a ⟨hsub, hr2⟩
  rw [hrows_eq, Finset.card_sdiff_of_subset hbad_sub, hall, hbad_card]

private theorem VSet_card : VSet.card = 80 := by
  rw [VSet, Finset.card_union_of_disjoint stars_disjoint_rows, starsSet_card, rowsSet_card]

private theorem testBit_foldr_lor_aux (l : List (Nat × Bool)) (j : Nat)
    (hnodup : (l.map Prod.fst).Nodup) :
    ((l.map fun p => if p.2 then 2 ^ p.1 else 0).foldr Nat.lor 0).testBit j =
    (l.any fun p => p.1 == j && p.2) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map, Prod.exists, exists_and_right,
      exists_eq_right, not_exists] at hnodup
    have ih' := ih hnodup.2
    simp only [List.map_cons, List.foldr_cons, List.any_cons]
    change ((if b then 2 ^ i else 0) |||
      (tl.map fun p => if p.2 then 2 ^ p.1 else 0).foldr Nat.lor 0).testBit j =
      ((i == j && b) || tl.any fun p => p.1 == j && p.2)
    rw [Nat.testBit_or, ih']
    by_cases hji : i = j
    · subst hji
      have hnot : (tl.any fun p => p.1 == i && p.2) = false := by
        rw [List.any_eq_false]
        rintro ⟨i', b'⟩ hmem
        simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro heq _
        subst heq
        exact hnodup.1 b' hmem
      rw [hnot, Bool.or_false, Bool.or_false]
      cases b <;> simp [Nat.testBit_two_pow_self]
    · have hbeq : (i == j) = false := beq_false_of_ne hji
      have hzero : (if b then 2 ^ i else 0).testBit j = false := by
        cases b
        · simp
        · simp [hji]
      rw [hbeq, Bool.false_and, Bool.false_or, hzero, Bool.false_or]

private theorem testBit_mask_iff (P : Fin 8 → Fin 8 → Prop) [∀ a b, Decidable (P a b)]
    (hmask : ((pairsList.zipIdx.map fun ((a, b), i) =>
      if decide (b ≠ a ∧ P a b) = true then 2 ^ i else 0).foldr Nat.lor 0) = 0x35a5807)
    (a b : Fin 8) (i : Nat) (hi : ((a, b), i) ∈ pairsList.zipIdx) :
    (0x35a5807 : Nat).testBit i = true ↔ (b ≠ a ∧ P a b) := by
  rw [← hmask]
  let l : List (Nat × Bool) :=
    pairsList.zipIdx.map fun x => (x.2, decide (x.1.2 ≠ x.1.1 ∧ P x.1.1 x.1.2))
  have hmap : (pairsList.zipIdx.map fun ((x, y), idx) =>
      if decide (y ≠ x ∧ P x y) = true then 2 ^ idx else 0) =
      (l.map fun p => if p.2 then 2 ^ p.1 else 0) := by
    simp only [l, List.map_map]
    rfl
  have hnodup : (l.map Prod.fst).Nodup := by
    have h1 : l.map Prod.fst = pairsList.zipIdx.map Prod.snd := by
      simp only [l, List.map_map]; rfl
    rw [h1]
    decide
  rw [hmap, testBit_foldr_lor_aux l i hnodup, List.any_eq_true]
  constructor
  · rintro ⟨⟨idx, flg⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨rfl, rfl⟩
    simp only [l, List.mem_map] at hmem
    rcases hmem with ⟨⟨⟨x, y⟩, idx'⟩, hmem_zip, heq⟩
    have hidx : idx' = idx := congrArg Prod.fst heq
    subst hidx
    have hxy : (x, y) = (a, b) := by
      have huniq_idx : ∀ p1 p2, (p1, idx') ∈ pairsList.zipIdx → (p2, idx') ∈ pairsList.zipIdx → p1 = p2 := by
        intro p1 p2 h1 h2
        have h1' := List.mem_zipIdx h1
        have h2' := List.mem_zipIdx h2
        have hlen1 : idx' < pairsList.length := by omega
        have hp1 : p1 = pairsList[idx']'hlen1 := by simpa using h1'.2.2
        have hp2 : p2 = pairsList[idx']'hlen1 := by simpa using h2'.2.2
        exact hp1.trans hp2.symm
      exact huniq_idx (x, y) (a, b) hmem_zip hi
    cases hxy
    have hflg : decide (b ≠ a ∧ P a b) = true := congrArg Prod.snd heq
    exact of_decide_eq_true hflg
  · intro hP
    refine ⟨(i, true), ?_, by simp⟩
    simp only [l, List.mem_map]
    exact ⟨((a, b), i), hi, by simp [hP]⟩

private def pairIdx (a b : Fin 8) : Nat :=
  (pairsList.zipIdx.find? fun x => x.1 == (a, b)).map Prod.snd |>.getD 0

private theorem mem_pairsList_of_lt (a b : Fin 8) (h : a < b) :
    ((a, b), pairIdx a b) ∈ pairsList.zipIdx := by decide +revert

private theorem pairOf_mask_false (k : Fin 16) :
    ((pairOf k), pairIdx (pairOf k).1 (pairOf k).2) ∈ pairsList.zipIdx ∧
    (0x35a5807 : Nat).testBit (pairIdx (pairOf k).1 (pairOf k).2) = false := by decide +revert

private theorem mask_false_eq_pairOf (a b : Fin 8) (h : a < b)
    (hf : (0x35a5807 : Nat).testBit (pairIdx a b) = false) :
    ∃ k : Fin 16, pairOf k = (a, b) := by decide +revert

end Erdos723R2H1Proof

open Finset Erdos723R2H1Proof

theorem OMA.solution :
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro M S h72 hS huniq ⟨e, hmask⟩
  have hmask' : ∀ (a b : Fin 8) (i : Nat), ((a, b), i) ∈ pairsList.zipIdx →
      ((0x35a5807 : Nat).testBit i = true ↔
        b ≠ a ∧ ∃ x ∉ S, M (.inl (e a)) x = true ∧ M (.inl (e b)) x = true) :=
    testBit_mask_iff (fun a b => ∃ x ∉ S, M (.inl (e a)) x = true ∧ M (.inl (e b)) x = true) hmask
  have hpair_uniq (k : Fin 16) :
      ∃! p, M (.inl (e (pairOf k).1)) p = true ∧ M (.inl (e (pairOf k).2)) p = true := by
    apply huniq
    intro heq
    have hlt := pairOf_lt k
    have : (pairOf k).1 = (pairOf k).2 := e.injective (Sum.inl.inj heq)
    omega
  let ptOf : Fin 16 → Fin 111 := fun k => Classical.choose (hpair_uniq k)
  have hpt_spec (k : Fin 16) :
      (M (.inl (e (pairOf k).1)) (ptOf k) = true ∧ M (.inl (e (pairOf k).2)) (ptOf k) = true) ∧
      ∀ y, M (.inl (e (pairOf k).1)) y = true ∧ M (.inl (e (pairOf k).2)) y = true → y = ptOf k :=
    Classical.choose_spec (hpair_uniq k)
  have hpt_mem_S (k : Fin 16) : ptOf k ∈ S := by
    by_contra hnot
    obtain ⟨hi_mem, hi_false⟩ := pairOf_mask_false k
    have hlt := pairOf_lt k
    have hne : (pairOf k).2 ≠ (pairOf k).1 := ne_of_gt hlt
    have htrue : (0x35a5807 : Nat).testBit (pairIdx (pairOf k).1 (pairOf k).2) = true :=
      (hmask' (pairOf k).1 (pairOf k).2 _ hi_mem).mpr
        ⟨hne, ptOf k, hnot, (hpt_spec k).1.1, (hpt_spec k).1.2⟩
    rw [hi_false] at htrue
    cases htrue
  have hpt_heavy (a : Fin 8) (k : Fin 16) :
      M (.inl (e a)) (ptOf k) = true ↔ k ∈ starAt a := by
    rw [mem_starAt_iff]
    constructor
    · intro hMa
      let A := Finset.univ.filter fun x : Fin 8 => M (.inl x) (ptOf k) = true
      have hcard : A.card = 2 := hS (ptOf k) (hpt_mem_S k)
      let B : Finset (Fin 8) := {e (pairOf k).1, e (pairOf k).2}
      have hB_sub : B ⊆ A := by
        intro x hx
        simp only [B, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, (hpt_spec k).1.1⟩
        · exact mem_filter.mpr ⟨mem_univ _, (hpt_spec k).1.2⟩
      have hB_card : B.card = 2 := by
        rw [card_pair]
        intro heq
        have hlt := pairOf_lt k
        have : (pairOf k).1 = (pairOf k).2 := e.injective heq
        omega
      have hBA : B = A := Finset.eq_of_subset_of_card_le hB_sub (by omega)
      have hmem : e a ∈ B := hBA ▸ mem_filter.mpr ⟨mem_univ _, hMa⟩
      simp only [B, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact Or.inl (e.injective h1)
      · exact Or.inr (e.injective h2)
    · rintro (rfl | rfl)
      · exact (hpt_spec k).1.1
      · exact (hpt_spec k).1.2
  have hpt_inj : Function.Injective ptOf := by
    intro k1 k2 heq
    have h1 := (hpt_heavy (pairOf k1).1 k2).mp (heq ▸ (hpt_spec k1).1.1)
    have h2 := (hpt_heavy (pairOf k1).2 k2).mp (heq ▸ (hpt_spec k1).1.2)
    rw [mem_starAt_iff] at h1 h2
    have hlt1 := pairOf_lt k1
    have hlt2 := pairOf_lt k2
    have hpair_eq : pairOf k1 = pairOf k2 := by
      ext
      · rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> omega
      · rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b <;> omega
    exact pairOf_injective hpair_eq
  have hpt_surj : ∀ p ∈ S, ∃ k : Fin 16, ptOf k = p := by
    intro p hp
    let A := Finset.univ.filter fun a : Fin 8 => M (.inl (e a)) p = true
    have hA_card : A.card = 2 := by
      have hcard := hS p hp
      have hbij : A.card = (Finset.univ.filter fun x : Fin 8 => M (.inl x) p = true).card := by
        apply Finset.card_bij (fun a _ => e a)
        · intro a ha; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
        · intro a1 _ a2 _ h; exact e.injective h
        · intro x hx
          refine ⟨e.symm x, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply x⟩
          simpa using (mem_filter.mp hx).2
      omega
    obtain ⟨a, b, hab, hA_eq⟩ := Finset.card_eq_two.mp hA_card
    have haA : a ∈ A := hA_eq ▸ mem_insert_self a {b}
    have hbA : b ∈ A := hA_eq ▸ mem_insert_of_mem (mem_singleton_self b)
    have ha_M : M (.inl (e a)) p = true := (mem_filter.mp haA).2
    have hb_M : M (.inl (e b)) p = true := (mem_filter.mp hbA).2
    obtain ⟨u, v, huv, hu_M, hv_M⟩ :
        ∃ u v : Fin 8, u < v ∧ M (.inl (e u)) p = true ∧ M (.inl (e v)) p = true := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, hlt, ha_M, hb_M⟩
      · exact ⟨b, a, hgt, hb_M, ha_M⟩
    have hi_mem := mem_pairsList_of_lt u v huv
    have hi_false : (0x35a5807 : Nat).testBit (pairIdx u v) = false := by
      cases hbit : (0x35a5807 : Nat).testBit (pairIdx u v) with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨_, x, hx_not, hux, hvx⟩ := (hmask' u v _ hi_mem).mp hbit
        obtain ⟨q, _, hq_uniq⟩ := huniq (.inl (e u)) (.inl (e v)) (fun h => by
          have := e.injective (Sum.inl.inj h); omega)
        have hpx : p = x := (hq_uniq p ⟨hu_M, hv_M⟩).trans (hq_uniq x ⟨hux, hvx⟩).symm
        exact hx_not (hpx ▸ hp)
    obtain ⟨k, hk⟩ := mask_false_eq_pairOf u v huv hi_false
    refine ⟨k, ?_⟩
    have h1 : M (.inl (e (pairOf k).1)) p = true := by rw [hk]; exact hu_M
    have h2 : M (.inl (e (pairOf k).2)) p = true := by rw [hk]; exact hv_M
    exact ((hpt_spec k).2 p ⟨h1, h2⟩).symm
  let supp : Fin 8 ⊕ Fin 72 → Finset (Fin 16) := fun l =>
    Finset.univ.filter fun k => M l (ptOf k) = true
  have hsupp_inl (a : Fin 8) : supp (.inl a) = starAt (e.symm a) := by
    ext k
    simp only [supp, mem_filter, mem_univ, true_and]
    have h := hpt_heavy (e.symm a) k
    simpa using h
  have hsupp_inr (r : Fin 72) : supp (.inr r) ∈ rowsSet := by
    simp only [rowsSet, mem_filter, mem_powersetCard, subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · have hcard := h72 r
      have hbij : (supp (.inr r)).card = (S.filter fun p => M (.inr r) p = true).card := by
        apply Finset.card_bij (fun k _ => ptOf k)
        · intro k hk
          exact mem_filter.mpr ⟨hpt_mem_S k, (mem_filter.mp hk).2⟩
        · intro k1 _ k2 _ h; exact hpt_inj h
        · intro p hp
          obtain ⟨hpS, hpM⟩ := mem_filter.mp hp
          obtain ⟨k, rfl⟩ := hpt_surj p hpS
          exact ⟨k, mem_filter.mpr ⟨mem_univ _, hpM⟩, rfl⟩
      omega
    · intro s hs
      rw [starsSet_eq, mem_image] at hs
      obtain ⟨a, _, rfl⟩ := hs
      by_contra hgt
      have hgt' : 1 < (supp (.inr r) ∩ starAt a).card := by omega
      obtain ⟨k1, hk1, k2, hk2, hne⟩ := Finset.one_lt_card.mp hgt'
      obtain ⟨hk1r, hk1a⟩ := mem_inter.mp hk1
      obtain ⟨hk2r, hk2a⟩ := mem_inter.mp hk2
      have h1r : M (.inr r) (ptOf k1) = true := (mem_filter.mp hk1r).2
      have h2r : M (.inr r) (ptOf k2) = true := (mem_filter.mp hk2r).2
      have h1a : M (.inl (e a)) (ptOf k1) = true := (hpt_heavy a k1).mpr hk1a
      have h2a : M (.inl (e a)) (ptOf k2) = true := (hpt_heavy a k2).mpr hk2a
      obtain ⟨q, _, hq_uniq⟩ := huniq (.inr r) (.inl (e a)) (by simp)
      have hpeq : ptOf k1 = ptOf k2 :=
        (hq_uniq (ptOf k1) ⟨h1r, h1a⟩).trans (hq_uniq (ptOf k2) ⟨h2r, h2a⟩).symm
      exact hne (hpt_inj hpeq)
  have hsupp_mem_V (l : Fin 8 ⊕ Fin 72) : supp l ∈ VSet := by
    cases l with
    | inl a =>
      rw [hsupp_inl]
      exact mem_union_left rowsSet (starAt_mem_starsSet (e.symm a))
    | inr r =>
      exact mem_union_right starsSet (hsupp_inr r)
  let g : (Fin 8 ⊕ Fin 72) → ↥VSet := fun l => ⟨supp l, hsupp_mem_V l⟩
  have hg_inj : Function.Injective g := by
    intro l m hgm
    by_contra hne
    have hsuppeq : supp l = supp m := congrArg Subtype.val hgm
    have hge2 : 2 ≤ (supp l).card := mem_VSet_card_ge_two (supp l) (hsupp_mem_V l)
    obtain ⟨k1, hk1, k2, hk2, hk_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (supp l).card)
    have h1l : M l (ptOf k1) = true := (mem_filter.mp hk1).2
    have h2l : M l (ptOf k2) = true := (mem_filter.mp hk2).2
    have hk1m : k1 ∈ supp m := hsuppeq ▸ hk1
    have hk2m : k2 ∈ supp m := hsuppeq ▸ hk2
    have h1m : M m (ptOf k1) = true := (mem_filter.mp hk1m).2
    have h2m : M m (ptOf k2) = true := (mem_filter.mp hk2m).2
    obtain ⟨q, _, hq_uniq⟩ := huniq l m hne
    have hpeq : ptOf k1 = ptOf k2 :=
      (hq_uniq (ptOf k1) ⟨h1l, h1m⟩).trans (hq_uniq (ptOf k2) ⟨h2l, h2m⟩).symm
    exact hk_ne (hpt_inj hpeq)
  have hg_bij : Function.Bijective g := by
    have hcard : Fintype.card (Fin 8 ⊕ Fin 72) = Fintype.card ↥VSet := by
      simp [Fintype.card_coe, VSet_card]
    exact (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hcard⟩
  refine ⟨Equiv.ofBijective g hg_bij, ?_, ?_⟩
  · intro l
    change supp l ∈ starsSet ↔ ∃ a, l = .inl a
    cases l with
    | inl a =>
      simp only [hsupp_inl, Sum.inl.injEq, exists_eq', iff_true]
      exact starAt_mem_starsSet (e.symm a)
    | inr r =>
      simp only [reduceCtorEq, exists_false, iff_false]
      exact Finset.disjoint_right.mp stars_disjoint_rows (hsupp_inr r)
  · intro l m
    change Disjoint (supp l) (supp m) ↔ ¬ ∃ p ∈ S, M l p = true ∧ M m p = true
    rw [Finset.disjoint_left]
    constructor
    · rintro hdisj ⟨p, hpS, hlp, hmp⟩
      obtain ⟨k, rfl⟩ := hpt_surj p hpS
      exact hdisj (mem_filter.mpr ⟨mem_univ _, hlp⟩) (mem_filter.mpr ⟨mem_univ _, hmp⟩)
    · intro hno k hkl hkm
      exact hno ⟨ptOf k, hpt_mem_S k, (mem_filter.mp hkl).2, (mem_filter.mp hkm).2⟩
