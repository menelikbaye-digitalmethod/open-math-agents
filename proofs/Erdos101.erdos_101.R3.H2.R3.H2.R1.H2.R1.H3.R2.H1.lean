import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2

/-! Count triangles on the nonanchor vertices. The ordered anchor-pair count
is adapted from our #71235 H1 and its four-point cap from David Corley. -/

open EuclideanGeometry Finset
open scoped Classical

private theorem line_card_le_four (S : Finset ℝ²) (hNC : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hgt
  obtain ⟨U, hUs, hUn⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (S.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  apply hNC (U : Set ℝ²) (Finset.coe_subset.mpr (hUs.trans (Finset.filter_subset _ _)))
    U.finite_toSet (by rw [Set.ncard_coe_finset]; exact hUn)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hl : p ∈ line[ℝ, a, b] := (Finset.mem_filter.mp (hUs hp)).2
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hl
  exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩

private lemma four_pairs {B : Finset ℝ²} {p a b c d : ℝ²}
    (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) (hd : d ∈ B) (hp : p ∉ B)
    (hne : line[ℝ,a,b] ≠ line[ℝ,c,d]) (hab : p ∈ line[ℝ,a,b]) (hcd : p ∈ line[ℝ,c,d]) :
    4 ≤ ((B ×ˢ B).filter (fun e => e.1 ≠ e.2 ∧ p ∈ line[ℝ,e.1,e.2])).card := by
  have diff {i j : ℝ²} (hi : i ∈ B) (h : p ∈ line[ℝ,i,j]) : i ≠ j := by
    rintro rfl
    have he : p = i := by simpa using h
    exact hp (he ▸ hi)
  have hab' := diff ha hab
  have hcd' := diff hc hcd
  have hba : p ∈ line[ℝ,b,a] := by rwa [Set.pair_comm]
  have hdc : p ∈ line[ℝ,d,c] := by rwa [Set.pair_comm]
  have cross : ¬(a = c ∧ b = d) := by rintro ⟨rfl,rfl⟩; exact hne rfl
  have swap : ¬(a = d ∧ b = c) := by rintro ⟨rfl,rfl⟩; exact hne (by rw [Set.pair_comm])
  let P : Finset (ℝ² × ℝ²) := {(a,b),(b,a),(c,d),(d,c)}
  have hcard : P.card = 4 := by
    have h₁ : (a,b) ∉ ({(b,a),(c,d),(d,c)} : Finset (ℝ² × ℝ²)) := by
      simp [Prod.ext_iff, hab', cross, swap]
    have h₂ : (b,a) ∉ ({(c,d),(d,c)} : Finset (ℝ² × ℝ²)) := by
      simp only [mem_insert, mem_singleton, Prod.ext_iff]
      tauto
    simp [P, card_insert_of_notMem, h₁, h₂, hcd']
  rw [← hcard]
  apply card_le_card
  intro q hq
  simp only [P, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp [ha,hb,hc,hd,hab',hcd',Ne.symm hab',Ne.symm hcd',hab,hba,hcd,hdc]


theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  classical
  intro W B anchors hnc hBW hw
  let R (p : ℝ²) (e : ℝ² × ℝ²) := e.1 ≠ e.2 ∧ p ∈ line[ℝ,e.1,e.2]
  let U := W \ B
  have hU : 2 * U.card ≤ B.card ^ 2 := by
    have cap (e : ℝ² × ℝ²) (he : e ∈ B ×ˢ B) : (U.filter (fun p => R p e)).card ≤ 2 := by
      obtain ⟨a,b⟩ := e
      obtain ⟨ha,hb⟩ := mem_product.mp he
      by_cases hne : a = b
      · simp [R,hne]
      let V := U.filter fun p => R p (a,b)
      have outside (p) (hp : p ∈ V) : p ∉ B := (mem_sdiff.mp (mem_filter.mp hp).1).2
      have inc : insert a (insert b V) ⊆ W.filter (fun p => p ∈ line[ℝ,a,b]) := by
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hBW ha,left_mem_affineSpan_pair ..⟩
        rcases mem_insert.mp hq with rfl | hq
        · exact mem_filter.mpr ⟨hBW hb,right_mem_affineSpan_pair ..⟩
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hq).1).1,
          (mem_filter.mp hq).2.2⟩
      have size := (card_le_card inc).trans (line_card_le_four W hnc a b)
      have haV : a ∉ V := fun h => outside a h ha
      have hbV : b ∉ V := fun h => outside b h hb
      simp [hne,haV,hbV] at size
      exact (by omega : V.card ≤ 2)
    have h := card_mul_le_card_mul R (s := U) (t := B ×ˢ B) (m := 4) (n := 2)
      (fun p hp => by
        obtain ⟨a,ha,b,hb,c,hc,d,hd,_,_,_,hne,hab,hcd⟩ := hw p hp
        exact four_pairs ha hb hc hd (mem_sdiff.mp hp).2 hne hab hcd) cap
    rw [card_product] at h
    rw [pow_two]
    omega
  apply le_trans (b := 12 * (U.powersetCard 3).card)
  · apply Nat.mul_le_mul_left
    apply card_le_card
    intro t ht
    obtain ⟨ht,_,_,hs⟩ := mem_filter.mp ht
    obtain ⟨htW,ht3⟩ := mem_powersetCard.mp ht
    apply mem_powersetCard.mpr
    refine ⟨?_,ht3⟩
    intro p hp
    obtain ⟨q,hq,hne⟩ := exists_mem_ne (s := t) (by omega) p
    exact mem_sdiff.mpr ⟨htW hp,fun h => (hs p hp q hq hne.symm).2.1 p h (left_mem_affineSpan_pair ..)⟩
  · rw [card_powersetCard]
    have hfac := Nat.descFactorial_le_pow U.card 3
    rw [Nat.descFactorial_eq_factorial_mul_choose] at hfac
    have htri : 6 * U.card.choose 3 ≤ U.card^3 := hfac
    have hsub := Nat.pow_le_pow_left (card_le_card (show U ⊆ W from sdiff_subset)) 2
    calc
      12 * U.card.choose 3 = 2 * (6 * U.card.choose 3) := by ring
      _ ≤ 2 * U.card^3 := Nat.mul_le_mul_left _ htri
      _ = (2*U.card)*U.card^2 := by ring
      _ ≤ _ := Nat.mul_le_mul hU hsub
