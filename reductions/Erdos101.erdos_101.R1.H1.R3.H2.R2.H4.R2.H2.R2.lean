import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2

-- Reduction Erdos101.erdos_101.R1.H1.R3.H2.R2.H4.R2.H2.R2
-- Proves W.card ≤ 3 * P1.card (every ray L ∈ P1 passes through q1 ∉ W and has 4 points in S,
-- so at most 3 points in W) and splits cleanly on the second pencil P2:
-- (1) H1: W.card ≤ 2 * P2.card (P2 has average W-occupancy ≤ 2);
-- (2) H2: 2 * P2.card < W.card, forcing by pigeonhole an exact 3-point W-saturated ray L ∈ P2
--     with (W.filter (fun p => p ∈ L)).card = 3.

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma card_W_le_three_P1 {S W : Finset ℝ²} {q1 q2 : ℝ²}
    (hWS : W ⊆ S) (hq1S : q1 ∈ S)
    (hW : ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    W.card ≤ 3 * (W.image (fun p => line[ℝ, q1, p])).card := by
  let P1 := W.image (fun p => line[ℝ, q1, p])
  have hsum : ∑ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card = W.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, P1, Finset.mem_image]
      constructor
      · rintro ⟨_, _, hpW, _⟩; exact hpW
      · intro hpW; exact ⟨line[ℝ, q1, p], ⟨p, hpW, rfl⟩, hpW, rfl⟩
    · intro L1 _ L2 _ hne
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hle3 : ∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3 := by
    intro L hL
    obtain ⟨p0, hp0W, rfl⟩ := Finset.mem_image.mp hL
    have h4 : (S.filter (fun p => p ∈ line[ℝ, q1, p0])).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hW p0 hp0W).2
    have hsub : W.filter (fun p => line[ℝ, q1, p] = line[ℝ, q1, p0]) ⊆
        (S.filter (fun p => p ∈ line[ℝ, q1, p0])).erase q1 := by
      intro p hp
      obtain ⟨hpW, hpeq⟩ := Finset.mem_filter.mp hp
      have hpne : p ≠ q1 := fun h =>
        (hW p hpW).1 (h ▸ left_mem_affineSpan_pair ℝ q1 q2)
      have hpL : p ∈ line[ℝ, q1, p0] := by
        rw [← hpeq]; exact right_mem_affineSpan_pair ℝ q1 p
      exact Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
    have hq1mem : q1 ∈ S.filter (fun p => p ∈ line[ℝ, q1, p0]) :=
      Finset.mem_filter.mpr ⟨hq1S, left_mem_affineSpan_pair ℝ q1 p0⟩
    have herase : ((S.filter (fun p => p ∈ line[ℝ, q1, p0])).erase q1).card = 3 := by
      rw [Finset.card_erase_of_mem hq1mem, h4]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq herase)
  have hle : ∑ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ ∑ _L ∈ P1, 3 :=
    Finset.sum_le_sum hle3
  simp only [Finset.sum_const, smul_eq_mul, hsum, P1] at hle
  omega

private lemma exists_saturated_ray_P2 {S W : Finset ℝ²} {q1 q2 : ℝ²}
    (hWS : W ⊆ S) (hq2S : q2 ∈ S)
    (hW : ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hgt : 2 * (W.image (fun p => line[ℝ, q2, p])).card < W.card) :
    ∃ L ∈ W.image (fun p => line[ℝ, q2, p]), (W.filter (fun p => p ∈ L)).card = 3 := by
  let P2 := W.image (fun p => line[ℝ, q2, p])
  have hsum : ∑ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card = W.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, P2, Finset.mem_image]
      constructor
      · rintro ⟨_, _, hpW, _⟩; exact hpW
      · intro hpW; exact ⟨line[ℝ, q2, p], ⟨p, hpW, rfl⟩, hpW, rfl⟩
    · intro L1 _ L2 _ hne
      apply Finset.disjoint_left.mpr
      intro p hp1 hp2
      exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
  have hex : ∃ L ∈ P2, 2 < (W.filter (fun p => line[ℝ, q2, p] = L)).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ ∑ _L ∈ P2, 2 :=
      Finset.sum_le_sum hall
    simp only [Finset.sum_const, smul_eq_mul, hsum, P2] at hle
    omega
  obtain ⟨L, hLP2, hLgt⟩ := hex
  have hfeq : W.filter (fun p => line[ℝ, q2, p] = L) = W.filter (fun p => p ∈ L) := by
    obtain ⟨p0, hp0W, rfl⟩ := Finset.mem_image.mp hLP2
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpW, hpeq⟩
      exact ⟨hpW, by rw [← hpeq]; exact right_mem_affineSpan_pair ℝ q2 p⟩
    · rintro ⟨hpW, hpL⟩
      have hpne : p ≠ q2 := fun h =>
        (hW p hpW).1 (h ▸ right_mem_affineSpan_pair ℝ q1 q2)
      refine ⟨hpW, ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ q2 p0) hpL hpne.symm
  have hle3 : (W.filter (fun p => p ∈ L)).card ≤ 3 := by
    obtain ⟨p0, hp0W, rfl⟩ := Finset.mem_image.mp hLP2
    have h4 : (S.filter (fun p => p ∈ line[ℝ, q2, p0])).card = 4 :=
      OMA.R_Erdos101_erdos_101_R1.four_points (hW p0 hp0W).2
    have hsub : W.filter (fun p => p ∈ line[ℝ, q2, p0]) ⊆
        (S.filter (fun p => p ∈ line[ℝ, q2, p0])).erase q2 := by
      intro p hp
      obtain ⟨hpW, hpL⟩ := Finset.mem_filter.mp hp
      have hpne : p ≠ q2 := fun h =>
        (hW p hpW).1 (h ▸ right_mem_affineSpan_pair ℝ q1 q2)
      exact Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
    have hq2mem : q2 ∈ S.filter (fun p => p ∈ line[ℝ, q2, p0]) :=
      Finset.mem_filter.mpr ⟨hq2S, left_mem_affineSpan_pair ℝ q2 p0⟩
    have herase : ((S.filter (fun p => p ∈ line[ℝ, q2, p0])).erase q2).card = 3 := by
      rw [Finset.card_erase_of_mem hq2mem, h4]
    exact le_trans (Finset.card_le_card hsub) (le_of_eq herase)
  rw [hfeq] at hLgt
  exact ⟨L, hLP2, by omega⟩

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  let P1 := W.image (fun p => line[ℝ, q1, p])
  let P2 := W.image (fun p => line[ℝ, q2, p])
  let P3 := W.image (fun p => line[ℝ, q3, p])
  Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
  η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
  3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
  W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
  2 * P1.card < W.card → W.card ≤ 3 * P1.card →
  (∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card) → W.card ≤ 2 * P2.card →
  ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
  η * S.card ≤ W.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S → ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
    line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
    ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  let P1 := W.image (fun p => line[ℝ, q1, p])
  let P2 := W.image (fun p => line[ℝ, q2, p])
  let P3 := W.image (fun p => line[ℝ, q3, p])
  Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
  η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
  3 * P1.card ≤ S.card - 1 → 3 * P2.card ≤ S.card - 1 → 3 * P3.card ≤ S.card - 1 →
  W.card ≤ P1.card * P2.card → W.card ≤ P2.card * P3.card → W.card ≤ P3.card * P1.card →
  2 * P1.card < W.card → W.card ≤ 3 * P1.card →
  (∃ L ∈ P1, 3 ≤ (W.filter (fun p => p ∈ L)).card) →
  (∃ L ∈ P2, (W.filter (fun p => p ∈ L)).card = 3) →
  ∀ A0 : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A0, q1 ∉ L ∧ q2 ∉ L ∧ q3 ∉ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (η * (S.card : ℝ) - 3) * (W.card : ℝ) ≤ 4 * (A0.card : ℝ) →
  ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2.H2 := by
  intro h1 h2 η hη hηlt
  obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 η hη hηlt
  obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 η hη hηlt
  refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max N1 N2, ?_⟩
  intro S W hS hWS hNC hWcard q1 q2 q3 hq1 hq2 hq3 hncol hW hdeg
  dsimp only
  intro hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 hsat1 A0 hA0 hA0card t ht
  have hW3P1 := card_W_le_three_P1 hWS hq1 (fun p hp => ⟨(hW p hp).1, (hW p hp).2.2.2.1⟩)
  by_cases hW2P2 : W.card ≤ 2 * (W.image (fun p => line[ℝ, q2, p])).card
  · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
      hH1 S W (le_trans (le_max_left N1 N2) hS) hWS hNC hWcard q1 q2 q3 hq1 hq2 hq3 hncol
        hW hdeg hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 hW3P1 hsat1 hW2P2
        A0 hA0 hA0card t ht
    refine ⟨F, hFne, le_trans hFdeg (le_max_left d1 d2), ?_⟩
    have hmin : min c1 c2 * (S.card : ℝ) ≤ c1 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg S.card)
    exact le_trans hmin hFcard
  · push Not at hW2P2
    have hsat2 := exists_saturated_ray_P2 hWS hq2 (fun p hp => ⟨(hW p hp).1, (hW p hp).2.2.2.2.1⟩) hW2P2
    obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
      hH2 S W (le_trans (le_max_right N1 N2) hS) hWS hNC hWcard q1 q2 q3 hq1 hq2 hq3 hncol
        hW hdeg hd12 hd23 hd31 hP1 hP2 hP3 h3P1 h3P2 h3P3 hW12 hW23 hW31 h2P1 hW3P1 hsat1 hsat2
        A0 hA0 hA0card t ht
    refine ⟨F, hFne, le_trans hFdeg (le_max_right d1 d2), ?_⟩
    have hmin : min c1 c2 * (S.card : ℝ) ≤ c2 * (S.card : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg S.card)
    exact le_trans hmin hFcard

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R2_H4_R2_H2_R2
