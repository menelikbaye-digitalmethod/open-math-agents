import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R2
-- Credit: @davidtorcivia
-- Lines of B through p each carry two further points of S and meet only in p; summing over p gives the pair bound.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R2.H1 := by
  classical
  intro S X Y Z hX hY hZ B hB
  have hline : ∀ L ∈ B, ∀ q p : EuclideanSpace ℝ (Fin 2), q ∈ L → p ∈ L → q ≠ p → line[ℝ, q, p] = L := by
    intro L hL q p hq hp hne
    obtain ⟨x, _, y, _, z, _, _, _, _, hxy, _⟩ := hB L hL
    subst hxy
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hq hp hne
  have h2 : ∀ L ∈ B, ∀ p : EuclideanSpace ℝ (Fin 2),
      2 ≤ (S.filter (fun q => q ≠ p ∧ q ∈ L)).card := by
    intro L hL p
    obtain ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hl, hzL⟩ := hB L hL
    have hxL : x ∈ L := by rw [← hl]; exact left_mem_affineSpan_pair ℝ x y
    have hyL : y ∈ L := by rw [← hl]; exact right_mem_affineSpan_pair ℝ x y
    have key : ∀ a b : EuclideanSpace ℝ (Fin 2), a ∈ S → b ∈ S → a ∈ L → b ∈ L → a ≠ p → b ≠ p → a ≠ b →
        2 ≤ (S.filter (fun q => q ≠ p ∧ q ∈ L)).card := by
      intro a b ha hb haL hbL hap hbp hab
      refine le_trans (Finset.card_pair hab).ge (Finset.card_le_card ?_)
      intro q hq
      rw [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha, hap, haL⟩
      · exact Finset.mem_filter.mpr ⟨hb, hbp, hbL⟩
    by_cases hpx : x = p
    · subst hpx
      exact key y z (hY hy) (hZ hz) hyL hzL (Ne.symm hxy) hzx (Ne.symm hzy)
    · by_cases hpy : y = p
      · subst hpy
        exact key x z (hX hx) (hZ hz) hxL hzL hxy hzy (Ne.symm hzx)
      · exact key x y (hX hx) (hY hy) hxL hyL hpx hpy hxy
  have h1 : ∀ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
    intro p hp
    have hdisj : ∀ L ∈ B.filter (fun L => p ∈ L), ∀ L' ∈ B.filter (fun L => p ∈ L), L ≠ L' →
        Disjoint (S.filter (fun q => q ≠ p ∧ q ∈ L)) (S.filter (fun q => q ≠ p ∧ q ∈ L')) := by
      intro L hL L' hL' hne
      rw [Finset.disjoint_left]
      intro q hq hq'
      rw [Finset.mem_filter] at hL hL' hq hq'
      exact hne ((hline L hL.1 q p hq.2.2 hL.2 hq.2.1).symm.trans
        (hline L' hL'.1 q p hq'.2.2 hL'.2 hq'.2.1))
    have hsub : (B.filter (fun L => p ∈ L)).biUnion (fun L => S.filter (fun q => q ≠ p ∧ q ∈ L)) ⊆
        S.erase p := by
      intro q hq
      obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
      rw [Finset.mem_filter] at hqL
      exact Finset.mem_erase.mpr ⟨hqL.2.1, hqL.1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hp] at hc
    have hlow := Finset.card_nsmul_le_sum (B.filter (fun L => p ∈ L))
      (fun L => (S.filter (fun q => q ≠ p ∧ q ∈ L)).card) 2
      (fun L hL => h2 L (Finset.mem_filter.mp hL).1 p)
    rw [smul_eq_mul] at hlow
    omega
  have h3 : ∀ L ∈ B, 3 ≤ (S.filter (fun q => q ∈ L)).card := by
    intro L hL
    obtain ⟨x, hx, y, _, z, _, _, _, _, hl, _⟩ := hB L hL
    have hxL : x ∈ L := by rw [← hl]; exact left_mem_affineSpan_pair ℝ x y
    have hsub : insert x (S.filter (fun q => q ≠ x ∧ q ∈ L)) ⊆ S.filter (fun q => q ∈ L) := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Finset.mem_filter.mpr ⟨hX hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩
    have hnot : x ∉ S.filter (fun q => q ≠ x ∧ q ∈ L) := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot] at hc
    have := h2 L hL x
    omega
  have hdc : ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card = ∑ L ∈ B, (S.filter (fun q => q ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hA : 3 * B.card ≤ ∑ p ∈ S, (B.filter (fun L => p ∈ L)).card := by
    rw [hdc]
    have := Finset.card_nsmul_le_sum B (fun L => (S.filter (fun q => q ∈ L)).card) 3 h3
    rw [smul_eq_mul] at this
    omega
  have hBd : ∑ p ∈ S, 2 * (B.filter (fun L => p ∈ L)).card ≤ S.card * (S.card - 1) := by
    have := Finset.sum_le_card_nsmul S (fun p => 2 * (B.filter (fun L => p ∈ L)).card) (S.card - 1) h1
    rwa [smul_eq_mul] at this
  rw [← Finset.mul_sum] at hBd
  refine ⟨fun p hp => ?_, ?_⟩
  · convert h1 p hp
  · omega
