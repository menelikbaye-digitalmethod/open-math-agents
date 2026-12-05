import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2

/-!
Bad sixth-edge pairs in the clean-clique reduction of Erdős 101.
The two incidence charges follow the sibling reduction by @scott-cmd11.
We use the merged collision_pairs and line_cap lemmas from its parent.
Counting only distinct endpoints on a colliding line gives 12 ordered pairs.
-/

open Finset EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1
open scoped Classical

private lemma cover_card {α β : Type*} [DecidableEq β]
    (I : Finset α) (F : α → Finset β) {n : ℕ} (h : ∀ i ∈ I, (F i).card ≤ n) :
    (I.biUnion F).card ≤ I.card * n := by
  calc _ ≤ ∑ i ∈ I, (F i).card := card_biUnion_le
       _ ≤ ∑ _ ∈ I, n := sum_le_sum h
       _ = _ := by simp

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R2.H1 := by
  intro T B W cap hBT hW
  classical
  let V := T \ B
  let linePts (u v : ℝ²) := T.filter (fun x => x ∈ line[ℝ, u, v])
  let hits (ya : ℝ² × ℝ²) := (linePts ya.1 ya.2).image (fun z => (ya.1, z))
  let C := (V ×ˢ V).filter (fun pq => ¬ Disjoint (W pq.1) (W pq.2))
  let pairs (pq : ℝ² × ℝ²) := (linePts pq.1 pq.2).offDiag
  have cover : ∀ q ∈ V, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ, a, b] := by
    intro q hq a ha
    obtain ⟨_, u, hu, v, hv, x, hx, y, hy, eq, _, _, _, h₁, h₂⟩ := hW q hq
    rw [eq] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨v, hv, h₁⟩
    · exact ⟨u, hu, by rwa [Set.pair_comm]⟩
    · exact ⟨y, hy, h₂⟩
    · exact ⟨x, hx, by rwa [Set.pair_comm]⟩
  have hC : C.card ≤ V.card * (16 * B.card) :=
    collision_pairs T B W cap (fun p hp => (hW p hp).1) cover
  have hHits : ((V ×ˢ B).biUnion hits).card ≤ (V.card * B.card) * 4 := by
    rw [← card_product]
    exact cover_card _ _ fun ya _ => card_image_le.trans (line_cap T cap ya.1 ya.2)
  have hPairs : (C.biUnion pairs).card ≤ C.card * 12 := by
    apply cover_card
    intro pq _
    have h : (linePts pq.1 pq.2).card ≤ 4 := line_cap T cap _ _
    dsimp only [pairs]
    rw [offDiag_card]
    interval_cases k : (linePts pq.1 pq.2).card <;> decide
  apply le_trans (card_le_card (t := ((V ×ˢ B).biUnion hits) ∪ (C.biUnion pairs)) ?_)
  · calc _ ≤ ((V ×ˢ B).biUnion hits).card + (C.biUnion pairs).card := card_union_le _ _
         _ ≤ V.card * B.card * 4 + (V.card * (16 * B.card)) * 12 :=
           Nat.add_le_add hHits (hPairs.trans (Nat.mul_le_mul_right 12 hC))
         _ ≤ 260 * V.card * B.card := by nlinarith [Nat.zero_le (V.card * B.card)]
  · rintro ⟨y,z⟩ h
    obtain ⟨hyz, hne, bad⟩ := mem_filter.mp h
    obtain ⟨hy, hz⟩ := mem_product.mp hyz
    have hyT := (mem_sdiff.mp hy).1
    have hzT := (mem_sdiff.mp hz).1
    rcases bad with ⟨a, ha, hal⟩ | ⟨p, hp, q, hq, hpq, hpl, hql, hWpq⟩
    · have hya : y ≠ a := fun e => (mem_sdiff.mp hy).2 (e ▸ ha)
      have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ y z) hal hya
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨(y,a), mem_product.mpr ⟨hy, ha⟩, mem_image.mpr ⟨z, mem_filter.mpr ⟨hzT, ?_⟩, rfl⟩⟩
      rw [eq]
      exact right_mem_affineSpan_pair ℝ y z
    · have eq := affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq
      apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨(p,q), mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩, hWpq⟩, mem_offDiag.mpr ?_⟩
      refine ⟨mem_filter.mpr ⟨hyT, ?_⟩, mem_filter.mpr ⟨hzT, ?_⟩, hne⟩
      · rw [eq]; exact left_mem_affineSpan_pair ℝ y z
      · rw [eq]; exact right_mem_affineSpan_pair ℝ y z
