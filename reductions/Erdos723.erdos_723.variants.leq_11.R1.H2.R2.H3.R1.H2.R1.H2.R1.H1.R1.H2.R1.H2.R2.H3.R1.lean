import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib.Combinatorics.Colex

/-! The two three-star seed blocks are forced by the disjointness graph.
Split by the first missing seed among the six two-star blocks. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

open Finset
open scoped BigOperators

private def stars : Finset (Finset (Fin 16)) :=
  {{0,1,2,3}, {4,5,6,7}, {4,8,9,10}, {5,8,11,12}, {0,6,11,13}, {1,7,9,14}, {2,10,13,15}, {3,12,14,15}}

private def vertices : Finset (Finset (Fin 16)) :=
  stars ∪ (univ.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

private abbrev Vertex := ↥vertices
private abbrev Cliques := Fin 111 → Finset Vertex

private def code (v : Finset (Fin 16)) : Nat := ∑ i ∈ v, (2 : Nat)^i.val
private def mask (v : Vertex) : Nat := code v.val

private def Cover (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  P.card = 95 ∧
  (univ.filter fun p => p ∈ P ∧ ((K p).filter fun v => v.val ∈ stars).card = 3).card = 2 ∧
  (∀ p ∈ P, (K p).card + ((K p).filter fun v => v.val ∈ stars).card = 8) ∧
  ∀ x y : Vertex, x ≠ y → (Disjoint x.val y.val ↔ ∃! p, p ∈ P ∧ x ∈ K p ∧ y ∈ K p) ∧
    (∀ p ∈ P, x ∈ K p → y ∈ K p → Disjoint x.val y.val)

private def HasBlock (P : Finset (Fin 111)) (K : Cliques) (b : Finset Nat) : Prop :=
  ∃ p ∈ P, (K p).image mask = b

private def tripleA : Finset Nat := {34,132,1808,10305,53256}
private def tripleB : Finset Nat := {17,72,6432,17026,41988}
private def firstStarSeeds : Finset (Finset Nat) :=
  {{15,240,5120,8704,18432,33024}, {15,1808,4224,8224,16448,34816}, {15,1088,6432,8320,16400,33280}}
private def secondStarSeeds : Finset (Finset Nat) :=
  {{240,513,2056,4098,16640,41988}, {240,257,516,3072,8194,53256}}
private def lastSeed : Finset Nat := {20,264,5120,10305,17026,32800}

private def ThreeStarSeeds (P : Finset (Fin 111)) (K : Cliques) : Prop :=
  HasBlock P K tripleA ∧ HasBlock P K tripleB

private abbrev PairwiseSupports (S : Finset (Finset (Fin 16))) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint a b

private def rowsIn (C : Finset (Fin 16)) : Finset (Finset (Fin 16)) :=
  (C.powersetCard 2).filter fun r => ∀ s ∈ stars, (r ∩ s).card ≤ 1

private def rowsOutside (T : Finset (Finset (Fin 16))) : Finset (Finset (Fin 16)) :=
  rowsIn (univ \ T.biUnion id)

private def disjointSubsets (U : Finset (Finset (Fin 16))) (k : Nat) :
    Finset (Finset (Finset (Fin 16))) :=
  (U.powersetCard k).filter fun S =>
    ((S.product S).filter fun ab => ab.1 ≠ ab.2 ∧ ¬ Disjoint ab.1 ab.2) = ∅

private theorem mem_disjointSubsets {U S : Finset (Finset (Fin 16))} {k : Nat}
    (h : S ∈ U.powersetCard k) (apart : PairwiseSupports S) : S ∈ disjointSubsets U k := by
  refine mem_filter.mpr ⟨h, eq_empty_iff_forall_notMem.mpr ?_⟩
  intro ab hm
  obtain ⟨mem, ne, overlap⟩ := mem_filter.mp hm
  obtain ⟨ha, hb⟩ := mem_product.mp mem
  exact overlap (apart ab.1 ha ab.2 hb ne)

private def starsA : Finset (Finset (Fin 16)) :=
  {{4,8,9,10}, {0,6,11,13}, {3,12,14,15}}
private def starsB : Finset (Finset (Fin 16)) :=
  {{5,8,11,12}, {1,7,9,14}, {2,10,13,15}}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem classify_stars : disjointSubsets stars 3 = {starsA, starsB} := by
  decide

-- The disjoint stars leave four coordinates. The two rows must be disjoint subsets of them.
private def rowsA : Finset (Finset (Fin 16)) := {{1,5}, {2,7}}
private def rowsB : Finset (Finset (Fin 16)) := {{0,4}, {3,6}}

private theorem complementA : (univ \ starsA.biUnion id) = {1,2,5,7} := by decide +kernel

private theorem complementB : (univ \ starsB.biUnion id) = {0,3,4,6} := by decide +kernel

private theorem rows_in_A : rowsIn {1,2,5,7} ⊆ {{1,5},{2,5},{2,7}} := by
  intro r hr
  obtain ⟨pair, admissible⟩ := mem_filter.mp hr
  have candidates : ({1,2,5,7} : Finset (Fin 16)).powersetCard 2 =
      {{1,2},{1,5},{1,7},{2,5},{5,7},{2,7}} := by decide
  rw [candidates] at pair
  simp only [mem_insert, mem_singleton] at pair
  rcases pair with rfl | rfl | rfl | rfl | rfl | rfl
  · have conflict := admissible {0,1,2,3} (by simp [stars])
    exact ((by decide : ¬ (({1,2} : Finset (Fin 16)) ∩ {0,1,2,3}).card ≤ 1) conflict).elim
  · simp
  · have conflict := admissible {1,7,9,14} (by simp [stars])
    exact ((by decide : ¬ (({1,7} : Finset (Fin 16)) ∩ {1,7,9,14}).card ≤ 1) conflict).elim
  · simp
  · have conflict := admissible {4,5,6,7} (by simp [stars])
    exact ((by decide : ¬ (({5,7} : Finset (Fin 16)) ∩ {4,5,6,7}).card ≤ 1) conflict).elim
  · simp

private theorem classify_rowsA {R : Finset (Finset (Fin 16))}
    (h : R ∈ disjointSubsets (rowsOutside starsA) 2) : R = rowsA := by
  obtain ⟨size, apart⟩ := mem_filter.mp h
  obtain ⟨sub, card⟩ := mem_powersetCard.mp size
  rw [rowsOutside, complementA] at sub
  have smaller : R ∈ disjointSubsets {{1,5},{2,5},{2,7}} 2 :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans rows_in_A, card⟩, apart⟩
  rw [show disjointSubsets {{1,5},{2,5},{2,7}} 2 = {rowsA} by decide] at smaller
  exact mem_singleton.mp smaller

private theorem rows_in_B : rowsIn {0,3,4,6} ⊆ {{0,4},{3,4},{3,6}} := by
  intro r hr
  obtain ⟨pair, admissible⟩ := mem_filter.mp hr
  have candidates : ({0,3,4,6} : Finset (Fin 16)).powersetCard 2 =
      {{0,3},{0,4},{0,6},{3,4},{4,6},{3,6}} := by decide
  rw [candidates] at pair
  simp only [mem_insert, mem_singleton] at pair
  rcases pair with rfl | rfl | rfl | rfl | rfl | rfl
  · have conflict := admissible {0,1,2,3} (by simp [stars])
    exact ((by decide : ¬ (({0,3} : Finset (Fin 16)) ∩ {0,1,2,3}).card ≤ 1) conflict).elim
  · simp
  · have conflict := admissible {0,6,11,13} (by simp [stars])
    exact ((by decide : ¬ (({0,6} : Finset (Fin 16)) ∩ {0,6,11,13}).card ≤ 1) conflict).elim
  · simp
  · have conflict := admissible {4,5,6,7} (by simp [stars])
    exact ((by decide : ¬ (({4,6} : Finset (Fin 16)) ∩ {4,5,6,7}).card ≤ 1) conflict).elim
  · simp

private theorem classify_rowsB {R : Finset (Finset (Fin 16))}
    (h : R ∈ disjointSubsets (rowsOutside starsB) 2) : R = rowsB := by
  obtain ⟨size, apart⟩ := mem_filter.mp h
  obtain ⟨sub, card⟩ := mem_powersetCard.mp size
  rw [rowsOutside, complementB] at sub
  have smaller : R ∈ disjointSubsets {{0,4},{3,4},{3,6}} 2 :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans rows_in_B, card⟩, apart⟩
  rw [show disjointSubsets {{0,4},{3,4},{3,6}} 2 = {rowsB} by decide] at smaller
  exact mem_singleton.mp smaller

set_option maxRecDepth 8192 in
private theorem encodeA : (starsA ∪ rowsA).image code = tripleA := by decide +kernel

set_option maxRecDepth 8192 in
private theorem encodeB : (starsB ∪ rowsB).image code = tripleB := by decide +kernel

private theorem three_star_block {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K)
    {p : Fin 111} (hp : p ∈ P) (hthree : ((K p).filter fun v => v.val ∈ stars).card = 3) :
    (K p).image mask = tripleA ∨ (K p).image mask = tripleB := by
  let e : Vertex ↪ Finset (Fin 16) := ⟨Subtype.val, Subtype.val_injective⟩
  let T := ((K p).filter fun v => v.val ∈ stars).map e
  let R := ((K p).filter fun v => v.val ∉ stars).map e
  have tmem : ∀ a ∈ T, ∃ v ∈ K p, v.val ∈ stars ∧ v.val = a := by
    intro a ha
    obtain ⟨v, hv, eq⟩ := mem_map.mp ha
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2, eq⟩
  have rmem : ∀ a ∈ R, ∃ v ∈ K p, v.val ∉ stars ∧ v.val = a := by
    intro a ha
    obtain ⟨v, hv, eq⟩ := mem_map.mp ha
    exact ⟨v, (mem_filter.mp hv).1, (mem_filter.mp hv).2, eq⟩
  have apart (a b : Vertex) (ha : a ∈ K p) (hb : b ∈ K p) (hne : a.val ≠ b.val) :
      Disjoint a.val b.val :=
    (h.2.2.2 a b (fun eq => hne (congrArg Subtype.val eq))).2 p hp ha hb
  have ht : T ∈ stars.powersetCard 3 := by
    apply mem_powersetCard.mpr
    exact ⟨fun a ha => (tmem a ha).elim fun _v ⟨_hv, hs, eq⟩ => eq ▸ hs, by
      simpa only [T, card_map] using hthree⟩
  have hr : R ∈ (rowsOutside T).powersetCard 2 := by
    apply mem_powersetCard.mpr
    constructor
    · intro a ha
      obtain ⟨v, hv, notStar, rfl⟩ := rmem a ha
      have row := mem_filter.mp ((mem_union.mp v.property).resolve_left notStar)
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_, (mem_powersetCard.mp row.1).2⟩, row.2⟩
      intro i hi
      apply mem_sdiff.mpr
      refine ⟨mem_univ _, ?_⟩
      intro hit
      obtain ⟨b, hb, hib⟩ := mem_biUnion.mp hit
      obtain ⟨w, hw, star, rfl⟩ := tmem b hb
      exact (disjoint_left.mp (apart v w hv hw (fun eq => notStar (eq.symm ▸ star)))) hi hib
    · have weight := h.2.2.1 p hp
      have partition := card_filter_add_card_filter_not (s := K p) (fun v => v.val ∈ stars)
      rw [hthree] at weight partition
      have size : ((K p).filter fun v => v.val ∉ stars).card = 2 := by omega
      simpa only [R, card_map] using size
  have pairwise (S : Finset (Finset (Fin 16))) (mem : ∀ a ∈ S, ∃ v ∈ K p, v.val = a) :
      PairwiseSupports S := by
    intro a ha b hb ne
    obtain ⟨v, hv, rfl⟩ := mem a ha
    obtain ⟨w, hw, rfl⟩ := mem b hb
    exact apart v w hv hw ne
  have image : (T ∪ R).image code = (K p).image mask := by
    have eq : T ∪ R = (K p).map e := by
      dsimp only [T, R]
      rw [← map_union, filter_union_filter_not_eq]
    rw [eq, map_eq_image, image_image]
    rfl
  have tApart := pairwise T fun a ha =>
    (tmem a ha).elim fun v ⟨hv, _, eq⟩ => ⟨v, hv, eq⟩
  have rApart := pairwise R fun a ha =>
    (rmem a ha).elim fun v ⟨hv, _, eq⟩ => ⟨v, hv, eq⟩
  have starChoices := mem_disjointSubsets ht tApart
  rw [classify_stars] at starChoices
  have rowChoices := mem_disjointSubsets hr rApart
  rw [← image]
  rcases mem_insert.mp starChoices with a | b
  · rw [a] at rowChoices
    rw [a, classify_rowsA rowChoices]
    exact Or.inl encodeA
  · have eq := mem_singleton.mp b
    rw [eq] at rowChoices
    rw [eq, classify_rowsB rowChoices]
    exact Or.inr encodeB

private theorem mask_injective : Function.Injective mask := by
  intro v w same
  have recover (x : Vertex) : (mask x).bitIndices.toFinset = x.val.image Fin.val := by
    rw [mask, code, ← Finset.sum_image (s := x.val) (g := Fin.val) (f := fun i => 2 ^ i)
      (fun _ _ _ _ h => Fin.ext h)]
    exact Finset.toFinset_bitIndices_sum_two_pow _
  apply Subtype.ext
  have h := (recover v).symm.trans ((congrArg (fun n : Nat => n.bitIndices.toFinset) same).trans (recover w))
  exact Finset.image_injective (fun _ _ h => Fin.ext h) h

private theorem force_three_star_seeds {P : Finset (Fin 111)} {K : Cliques} (h : Cover P K) :
    ThreeStarSeeds P K := by
  obtain ⟨p, q, ne, exactly⟩ := card_eq_two.mp h.2.1
  have three (x : Fin 111) (hx : x = p ∨ x = q) :
      x ∈ P ∧ ((K x).filter fun v => v.val ∈ stars).card = 3 := by
    have mem : x ∈ ({p, q} : Finset (Fin 111)) := by
      simpa only [mem_insert, mem_singleton] using hx
    rw [← exactly] at mem
    exact (mem_filter.mp mem).2
  obtain ⟨hp, ht⟩ := three p (Or.inl rfl)
  obtain ⟨hq, hu⟩ := three q (Or.inr rfl)
  have different : (K p).image mask ≠ (K q).image mask := by
    intro eq
    have same := image_injective mask_injective eq
    have bound := card_filter_le (K p) (fun v => v.val ∈ stars)
    rw [ht] at bound
    have two : 1 < (K p).card := by omega
    obtain ⟨v, hv, w, hw, distinct⟩ := one_lt_card.mp two
    have disjoint := (h.2.2.2 v w distinct).2 p hp hv hw
    obtain ⟨_, _, unique⟩ := (h.2.2.2 v w distinct).1.mp disjoint
    exact ne ((unique p ⟨hp, hv, hw⟩).trans (unique q ⟨hq, same ▸ hv, same ▸ hw⟩).symm)
  rcases three_star_block h hp ht with a | b <;> rcases three_star_block h hq hu with c | d
  · exact (different (a.trans c.symm)).elim
  · exact ⟨⟨p, hp, a⟩, ⟨q, hq, d⟩⟩
  · exact ⟨⟨q, hq, c⟩, ⟨p, hp, b⟩⟩
  · exact (different (b.trans d.symm)).elim

/-- Some seed through star 15 is absent. -/
def H1 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ ThreeStarSeeds P K ∧
    ¬ (∀ b ∈ firstStarSeeds, HasBlock P K b)

/-- All seeds through star 15 are present and a remaining seed through star 240 is absent. -/
def H2 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ ThreeStarSeeds P K ∧
    (∀ b ∈ firstStarSeeds, HasBlock P K b) ∧ ¬ (∀ b ∈ secondStarSeeds, HasBlock P K b)

/-- The only missing seed is the one through stars 10305 and 17026. -/
def H3 : Prop :=
  ¬ ∃ (P : Finset (Fin 111)) (K : Cliques), Cover P K ∧ ThreeStarSeeds P K ∧
    (∀ b ∈ firstStarSeeds, HasBlock P K b) ∧ (∀ b ∈ secondStarSeeds, HasBlock P K b) ∧
    ¬ HasBlock P K lastSeed

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2.H3 := by
  intro h1 h2 h3
  rintro ⟨P, K, cover, missing⟩
  have triples := force_three_star_seeds cover
  have first : ∀ b ∈ firstStarSeeds, HasBlock P K b := by
    by_contra absent
    exact h1 ⟨P, K, cover, triples, absent⟩
  have second : ∀ b ∈ secondStarSeeds, HasBlock P K b := by
    by_contra absent
    exact h2 ⟨P, K, cover, triples, first, absent⟩
  have last : HasBlock P K lastSeed := by
    by_contra absent
    exact h3 ⟨P, K, cover, triples, first, second, absent⟩
  apply missing
  intro b hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact triples.1
  · exact triples.2
  · exact first _ (by decide)
  · exact first _ (by decide)
  · exact first _ (by decide)
  · exact second _ (by decide)
  · exact second _ (by decide)
  · exact last

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
