import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R1
-- Proves universal structural bounds for any witness (U, L) when T.card ≥ 1:
-- (1) Disjoint U B (every p ∈ U lies on some l ∈ L, which is disjoint from B);
-- (2) 3 ≤ B.card (any p ∈ U ⊆ T \ B is the intersection of two distinct B-spanned lines),
--     closing C = 0 unconditionally;
-- (3) 12 * L.card ≤ U.card * (U.card - 1) via disjoint ordered pairs in U.offDiag, which
--     forces 13 ≤ s whenever 2 * U.card ≤ T.card.
-- Splits C ≥ 1 into sparse U (13 ≤ s ∧ 2 * U.card ≤ T.card, H1) vs dense U (T.card < 2 * U.card, H2).

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma disjoint_U_B {s : ℕ} {T B U : Finset ℝ²} (hT1 : 1 ≤ T.card)
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hLdisj : ∀ l ∈ L, ∀ b ∈ B, b ∉ l)
    (hdeg : ∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card) :
    Disjoint U B := by
  apply Finset.disjoint_left.mpr
  intro p hpU hpB
  have hpos : 0 < (L.filter (p ∈ ·)).card := by
    by_contra h0
    have hcard0 : (L.filter (p ∈ ·)).card = 0 := by omega
    have hle := hdeg p hpU
    rw [hcard0, mul_zero] at hle
    omega
  obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
  obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
  exact hLdisj l hlL p hpB hpl

private lemma card_B_ge_three {s : ℕ} {T B U : Finset ℝ²} (hT1 : 1 ≤ T.card)
    (hUT : U ⊆ T) (hUcard : T.card ≤ 4 * s * U.card) (hdisj : Disjoint U B)
    (hgen : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    3 ≤ B.card := by
  have hUne : U.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hcard0 : U.card = 0 := by omega
    rw [hcard0, mul_zero] at hUcard
    omega
  obtain ⟨p, hpU⟩ := hUne
  have hpB : p ∉ B := Finset.disjoint_left.mp hdisj hpU
  rcases hgen p (hUT hpU) with hpB' | ⟨a, haB, b, hbB, c, hcB, d, hdB, hab, hcd, hline, _, _⟩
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

private lemma twelve_card_le_offDiag {U : Finset ℝ²}
    {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    12 * L.card ≤ U.card * (U.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (U.filter (fun p => p ∈ l)).offDiag
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro l1 hl1 l2 hl2 hne
    apply Finset.disjoint_left.mpr
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpqne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    obtain ⟨⟨a1, _, b1, _, _, rfl⟩, _⟩ := hL4 l1 hl1
    obtain ⟨⟨a2, _, b2, _, _, rfl⟩, _⟩ := hL4 l2 hl2
    have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpqne
    have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpqne
    exact hne (h1.symm.trans h2)
  have h12 : ∀ l ∈ L, (pairs l).card = 12 := by
    intro l hl
    have hcard4 : (U.filter (fun p => p ∈ l)).card = 4 := by
      have he : ((U.filter (fun p => p ∈ l) : Finset ℝ²) : Set ℝ²) = (l : Set ℝ²) ∩ U := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, he]
      exact (hL4 l hl).2
    dsimp only [pairs]
    rw [Finset.offDiag_card, hcard4]
  have hsub : L.biUnion pairs ⊆ U.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hpql⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpql
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : U.offDiag.card = U.card * (U.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (pairs l).card := Finset.sum_congr rfl (fun l hl => (h12 l hl).symm)
    _ = (L.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ U.offDiag.card := Finset.card_le_card hsub
    _ = U.card * (U.card - 1) := hoff

def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → B.card ^ 2 ≤ C * T.card →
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
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ 2 * U.card ≤ T.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 3 ≤ B.card → B.card ^ 2 ≤ C * T.card →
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
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      12 * L.card ≤ U.card * (U.card - 1) ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hC1 : 1 ≤ C
  · obtain ⟨N2, hH2⟩ := h2 s C hs hC1
    by_cases hs13 : 13 ≤ s
    · obtain ⟨N1, hH1⟩ := h1 s C hs13 hC1
      refine ⟨max 1 (max N1 N2), ?_⟩
      intro T B hT hNC hBT hBC hgen hG ⟨U, L, hUT, hUcard, hLcard, hL, hdeg⟩
      have hT1 : 1 ≤ T.card := le_trans (le_max_left 1 _) hT
      have hTN1 : N1 ≤ T.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hT
      have hTN2 : N2 ≤ T.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hT
      have hdisj : Disjoint U B := disjoint_U_B hT1 (fun l hl => (hL l hl).2) hdeg
      have hB3 : 3 ≤ B.card := card_B_ge_three hT1 hUT hUcard hdisj hgen
      have h12 : 12 * L.card ≤ U.card * (U.card - 1) :=
        twelve_card_le_offDiag (fun l hl => (hL l hl).1)
      by_cases hsparse : 2 * U.card ≤ T.card
      · exact hH1 T B hTN1 hNC hBT hB3 hBC hgen hG
          ⟨U, L, hUT, hdisj, hsparse, hUcard, hLcard, h12, hL, hdeg⟩
      · push Not at hsparse
        exact hH2 T B hTN2 hNC hBT hB3 hBC hgen hG
          ⟨U, L, hUT, hdisj, hsparse, hUcard, hLcard, h12, hL, hdeg⟩
    · refine ⟨max 1 N2, ?_⟩
      intro T B hT hNC hBT hBC hgen hG ⟨U, L, hUT, hUcard, hLcard, hL, hdeg⟩
      have hT1 : 1 ≤ T.card := le_trans (le_max_left 1 N2) hT
      have hTN2 : N2 ≤ T.card := le_trans (le_max_right 1 N2) hT
      have hdisj : Disjoint U B := disjoint_U_B hT1 (fun l hl => (hL l hl).2) hdeg
      have hB3 : 3 ≤ B.card := card_B_ge_three hT1 hUT hUcard hdisj hgen
      have h12 : 12 * L.card ≤ U.card * (U.card - 1) :=
        twelve_card_le_offDiag (fun l hl => (hL l hl).1)
      have hdense : T.card < 2 * U.card := by
        by_contra hle
        push Not at hle
        have hUpos : 1 ≤ U.card := by
          by_contra h0
          have hc0 : U.card = 0 := by omega
          rw [hc0, mul_zero] at hUcard
          omega
        have h3T : 3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) := by
          have h12T : 4 * (3 * T.card ^ 2) ≤ 4 * (s * (U.card * (U.card - 1))) := by
            calc 4 * (3 * T.card ^ 2) = 12 * T.card ^ 2 := by ring
              _ ≤ 12 * (4 * s * L.card) := Nat.mul_le_mul_left 12 hLcard
              _ = 4 * s * (12 * L.card) := by ring
              _ ≤ 4 * s * (U.card * (U.card - 1)) := Nat.mul_le_mul_left (4 * s) h12
              _ = 4 * (s * (U.card * (U.card - 1))) := by ring
          exact Nat.le_of_mul_le_mul_left h12T (by decide)
        have h4U : 4 * U.card ^ 2 ≤ T.card ^ 2 := by nlinarith
        have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
          rw [sq]
          exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hUpos Nat.one_pos) hUpos
        have hs12 : s ≤ 12 := by omega
        have hmul : s * (U.card * (U.card - 1)) ≤ 12 * (U.card * (U.card - 1)) :=
          Nat.mul_le_mul_right _ hs12
        have hlt12 : 12 * (U.card * (U.card - 1)) < 12 * U.card ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hlt (by decide)
        omega
      exact hH2 T B hTN2 hNC hBT hB3 hBC hgen hG
        ⟨U, L, hUT, hdisj, hdense, hUcard, hLcard, h12, hL, hdeg⟩
  · refine ⟨1, ?_⟩
    intro T B hT _hNC _hBT hBC hgen _hG ⟨U, L, hUT, hUcard, _hLcard, hL, hdeg⟩
    have hdisj : Disjoint U B := disjoint_U_B hT (fun l hl => (hL l hl).2) hdeg
    have hB3 : 3 ≤ B.card := card_B_ge_three hT hUT hUcard hdisj hgen
    have hCz : C = 0 := by omega
    rw [hCz, zero_mul] at hBC
    have : 9 ≤ B.card ^ 2 := by nlinarith
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1
