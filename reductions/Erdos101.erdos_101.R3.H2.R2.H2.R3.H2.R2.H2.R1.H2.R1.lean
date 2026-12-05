import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1
-- Proves universal structural bounds for any nonempty A when T.card ≥ max 1 (4 * C):
-- (1) C = 0 is closed unconditionally (B = ∅ contradicts T-generation for T.card ≥ 1);
-- (2) A = ∅ is closed unconditionally; for A.Nonempty, any p ∈ T \ B on L ∈ A gives 3 ≤ B.card;
-- (3) 4 * C ≤ T.card and B.card^2 ≤ C * T.card force 2 * B.card ≤ T.card;
-- (4) every L ∈ A has all 4 points in T \ B, giving 12 * A.card ≤ (T \ B).card * ((T \ B).card - 1).
-- Splits C ≥ 1 into the tight near-Melchior range (8 ≤ s ≤ 12, H1) vs asymptotic range (13 ≤ s, H2).

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

private lemma card_B_ge_three_of_mem_sdiff {T B : Finset ℝ²} {p : ℝ²}
    (hpT : p ∈ T) (hpB : p ∉ B)
    (hgen : ∀ q ∈ T, q ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      q ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, c, d]) :
    3 ≤ B.card := by
  rcases hgen p hpT with hpB' | ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hcd, hline, _, _⟩
  · exact absurd hpB' hpB
  · by_cases hc : c ≠ a ∧ c ≠ b
    · have hsub : ({a, b, c} : Finset ℝ²) ⊆ B := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard : ({a, b, c} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hc.2.symm]
        · simp [hab, hc.1.symm]
      calc 3 = ({a, b, c} : Finset ℝ²).card := hcard.symm
        _ ≤ B.card := Finset.card_le_card hsub
    · by_cases hd : d ≠ a ∧ d ≠ b
      · have hsub : ({a, b, d} : Finset ℝ²) ⊆ B := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hcard : ({a, b, d} : Finset ℝ²).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd.2.symm]
          · simp [hab, hd.1.symm]
        calc 3 = ({a, b, d} : Finset ℝ²).card := hcard.symm
          _ ≤ B.card := Finset.card_le_card hsub
      · exfalso
        have hc' : c = a ∨ c = b := by tauto
        have hd' : d = a ∨ d = b := by tauto
        rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
        · exact hcd rfl
        · exact hline rfl
        · exact hline (by rw [Set.pair_comm])
        · exact hcd rfl

private lemma twelve_card_le_sdiff_offDiag {T B : Finset ℝ²}
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) :
    12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => ((T \ B).filter (fun p => p ∈ L)).offDiag
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L1 hL1 L2 hL2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := (hA L1 hL1).1
    obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := (hA L2 hL2).1
    have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpqne
    have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpqne
    exact hne (h1.symm.trans h2)
  have h12 : ∀ L ∈ A, (pairs L).card = 12 := by
    intro L hL
    have heq_filter : (T \ B).filter (fun p => p ∈ L) = T.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hpT, _⟩, hpL⟩; exact ⟨hpT, hpL⟩
      · rintro ⟨hpT, hpL⟩; exact ⟨⟨hpT, fun hpB => (hA L hL).2 p hpB hpL⟩, hpL⟩
    have hcard4 : (T.filter (fun p => p ∈ L)).card = 4 := by
      have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hA L hL).1.2
    dsimp only [pairs]
    rw [heq_filter, Finset.offDiag_card, hcard4]
  have hsub : A.biUnion pairs ⊆ (T \ B).offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : (T \ B).offDiag.card = (T \ B).card * ((T \ B).card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * A.card = ∑ _L ∈ A, 12 := by simp [mul_comm]
    _ = ∑ L ∈ A, (pairs L).card := Finset.sum_congr rfl (fun L hL => (h12 L hL).symm)
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (T \ B).offDiag.card := Finset.card_le_card hsub
    _ = (T \ B).card * ((T \ B).card - 1) := hoff

def H1 : Prop :=
  ∀ s C : ℕ, 8 ≤ s → s ≤ 12 → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      2 * s * A.card < T.card ^ 2

def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → 2 * B.card ≤ T.card →
    B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), A.Nonempty →
      12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      2 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hC1 : 1 ≤ C
  · by_cases hs12 : s ≤ 12
    · obtain ⟨N1, hH1⟩ := h1 s C hs hs12 hC1
      refine ⟨max 1 (max (4 * C) N1), ?_⟩
      intro T B hT hNC hBT hBC hgen hG A hA
      have hT1 : 1 ≤ T.card := le_trans (le_max_left 1 _) hT
      have hT4C : 4 * C ≤ T.card := le_trans (le_trans (le_max_left (4 * C) N1) (le_max_right 1 _)) hT
      have hTN1 : N1 ≤ T.card := le_trans (le_trans (le_max_right (4 * C) N1) (le_max_right 1 _)) hT
      by_cases hAne : A.Nonempty
      · have h2B : 2 * B.card ≤ T.card := by nlinarith
        obtain ⟨L, hL⟩ := hAne
        have hLcard4 : (T.filter (fun p => p ∈ L)).card = 4 := by
          have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
            ext p; simp [and_comm]
          rw [← Set.ncard_coe_finset, he]
          exact (hA L hL).1.2
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (T.filter (fun p => p ∈ L)).card by omega)
        obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
        have hB3 : 3 ≤ B.card :=
          card_B_ge_three_of_mem_sdiff hpT (fun hpB => (hA L hL).2 p hpB hpL) hgen
        have h12 : 12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) :=
          twelve_card_le_sdiff_offDiag hA
        exact hH1 T B hTN1 hNC hBT hB3 h2B hBC hgen hG A ⟨L, hL⟩ h12 hA
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        rw [hAne, Finset.card_empty, mul_zero]
        exact pow_pos (by omega) 2
    · have hs13 : 13 ≤ s := by omega
      obtain ⟨N2, hH2⟩ := h2 s C hs13 hC1
      refine ⟨max 1 (max (4 * C) N2), ?_⟩
      intro T B hT hNC hBT hBC hgen hG A hA
      have hT1 : 1 ≤ T.card := le_trans (le_max_left 1 _) hT
      have hT4C : 4 * C ≤ T.card := le_trans (le_trans (le_max_left (4 * C) N2) (le_max_right 1 _)) hT
      have hTN2 : N2 ≤ T.card := le_trans (le_trans (le_max_right (4 * C) N2) (le_max_right 1 _)) hT
      by_cases hAne : A.Nonempty
      · have h2B : 2 * B.card ≤ T.card := by nlinarith
        obtain ⟨L, hL⟩ := hAne
        have hLcard4 : (T.filter (fun p => p ∈ L)).card = 4 := by
          have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
            ext p; simp [and_comm]
          rw [← Set.ncard_coe_finset, he]
          exact (hA L hL).1.2
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (T.filter (fun p => p ∈ L)).card by omega)
        obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
        have hB3 : 3 ≤ B.card :=
          card_B_ge_three_of_mem_sdiff hpT (fun hpB => (hA L hL).2 p hpB hpL) hgen
        have h12 : 12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) :=
          twelve_card_le_sdiff_offDiag hA
        exact hH2 T B hTN2 hNC hBT hB3 h2B hBC hgen hG A ⟨L, hL⟩ h12 hA
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        rw [hAne, Finset.card_empty, mul_zero]
        exact pow_pos (by omega) 2
  · refine ⟨1, ?_⟩
    intro T B hT _hNC _hBT hBC hgen _hG _A _hA
    exfalso
    have hCz : C = 0 := by omega
    rw [hCz, zero_mul] at hBC
    have hB0 : B.card = 0 := by nlinarith
    have hBempty : B = ∅ := Finset.card_eq_zero.mp hB0
    obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    rcases hgen p hpT with hpB | ⟨a, haB, _⟩
    · rw [hBempty] at hpB; exact Finset.notMem_empty p hpB
    · rw [hBempty] at haB; exact Finset.notMem_empty a haB

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1
