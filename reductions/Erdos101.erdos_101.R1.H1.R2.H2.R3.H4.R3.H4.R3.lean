import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3

/-!
# Slope Elimination, Steiner Ceiling Closure, and Minimum-Degree Core for `Erdos101.erdos_101.R1.H1.R2.H2.R3.H4.R3.H4`

We decompose `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H4` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `3` and `-3` on `S`.
2. `H2`: Steiner pair-packing bound (`12 * |B| ≤ |S| * (|S| - 1)`), closing `η ≥ 1 / 12`.
3. `H3`: Iterative low-degree peeling extracting a linear-minimum-degree core `(S', B')`.
4. `H4`: Algebraic curve capture on `W0` from a non-slope-`(3, -3)` linear-minimum-degree 4-partite core.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R3

open EuclideanGeometry MvPolynomial Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `3` and `-3`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0)).card ≤ S.card

/-- Steiner pair-packing bound for four-point lines. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * (S.card - 1)

/-- Iterative low-degree peeling extracting a linear-minimum-degree four-point-line core. -/
def H3 : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
    ∃ (V' : Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
      V' ⊆ V ∧ G' ⊆ G ∧
      (G.card : ℝ) - (G'.card : ℝ) ≤ c * (V.card : ℝ) ^ 2 ∧
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
      (∀ p ∈ V', c * (V.card : ℝ) ≤ ((G'.filter (fun L => p ∈ L)).card : ℝ))

/-- Algebraic curve capture on `W0` from a non-slope-`(3, -3)` linear-minimum-degree 4-partite core. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S S' W0 W1 W2 W3 : Finset ℝ², N ≤ S.card → S' ⊆ S →
      W0 ⊆ S' → W1 ⊆ S' → W2 ⊆ S' → W3 ⊆ S' →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S' : Set ℝ²) →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), (η / 4) * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S' : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1 ∧
          ∀ p ∈ S', ∀ q ∈ S', p ∈ L → q ∈ L → p ≠ q →
            p 1 - (3 : ℝ) * p 0 ≠ q 1 - (3 : ℝ) * q 0 ∧ p 1 - (-3 : ℝ) * p 0 ≠ q 1 - (-3 : ℝ) * q 0) →
        (∀ p ∈ S', (η / 4) * (S.card : ℝ) ≤ ((B'.filter (fun L => p ∈ L)).card : ℝ)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

lemma four_point_subset_eq {V' V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hV'V : V' ⊆ V)
    (hL' : L ∈ linesWithPointsFor 4 (V' : Set ℝ²))
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (↑L : Set ℝ²) ∩ (V' : Set ℝ²) = (↑L : Set ℝ²) ∩ (V : Set ℝ²) := by
  have hsub : (↑L : Set ℝ²) ∩ (V' : Set ℝ²) ⊆ (↑L : Set ℝ²) ∩ (V : Set ℝ²) :=
    Set.inter_subset_inter_right _ (Finset.coe_subset.mpr hV'V)
  have hfin : ((↑L : Set ℝ²) ∩ (V : Set ℝ²)).Finite :=
    Set.Finite.inter_of_right (Finset.finite_toSet V) _
  exact Set.eq_of_subset_of_ncard_le hsub (by rw [hL'.2, hL.2]) hfin

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3.H4 := by
  intro h1 h2 h3 h4 η hη
  by_cases hη12 : η < 1 / 12
  · obtain ⟨d, c, hc, N₄, hN₄⟩ := h4 η hη hη12
    let N₁ := Nat.ceil (1 / η) + 1
    refine ⟨d, c, hc, max N₄ N₁, ?_⟩
    intro S W0 W1 W2 W3 hSN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc _ _ _ _ B hBcard hB _ _ _ _ _
    have hN4 : N₄ ≤ S.card := le_trans (le_max_left _ _) hSN
    have hN1 : N₁ ≤ S.card := le_trans (le_max_right _ _) hSN
    have hSpos : (0 : ℝ) < (S.card : ℝ) := by
      have : 1 ≤ S.card := le_trans (Nat.le_add_left 1 _) hN1
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hSge : (1 : ℝ) / η ≤ (S.card : ℝ) := by
      have hceil : (1 : ℝ) / η ≤ (Nat.ceil ((1 : ℝ) / η) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((1 : ℝ) / η) : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hN1
      exact le_trans hceil hle
    have hB4 : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hB L hL).1
    let Bs1 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0)
    let Bs2 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0)
    let B₀ := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (3 : ℝ) * p 0 ≠ q 1 - (3 : ℝ) * q 0 ∧ p 1 - (-3 : ℝ) * p 0 ≠ q 1 - (-3 : ℝ) * q 0)
    have hcov : B ⊆ B₀ ∪ (Bs1 ∪ Bs2) := by
      intro L hL
      by_cases hq1 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (3 : ℝ) * p 0 = q 1 - (3 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
      · by_cases hq2 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-3 : ℝ) * p 0 = q 1 - (-3 : ℝ) * q 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
          intro p hp q hq hpL hqL hpq
          exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
                 fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
    have hcard_le : B.card ≤ B₀.card + Bs1.card + Bs2.card := by
      have h1u := Finset.card_le_card hcov
      have h2u := Finset.card_union_le B₀ (Bs1 ∪ Bs2)
      have h3u := Finset.card_union_le Bs1 Bs2
      omega
    obtain ⟨hBs1, hBs2⟩ := h1 S B hB4
    have hBs1_r : (Bs1.card : ℝ) ≤ (S.card : ℝ) / 4 := by
      have hcast : ((4 * Bs1.card : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hBs1
      push_cast at hcast
      linarith
    have hBs2_r : (Bs2.card : ℝ) ≤ (S.card : ℝ) / 4 := by
      have hcast : ((4 * Bs2.card : ℕ) : ℝ) ≤ (S.card : ℝ) := Nat.cast_le.mpr hBs2
      push_cast at hcast
      linarith
    have h1le : (1 : ℝ) ≤ η * (S.card : ℝ) := by
      have := (div_le_iff₀ hη).mp hSge; linarith
    have hShalf : (S.card : ℝ) / 2 ≤ (η / 2) * (S.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1le (le_of_lt hSpos); linarith
    have hB0_lb : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B₀.card : ℝ) := by
      have hcr : (B.card : ℝ) ≤ (B₀.card : ℝ) + (Bs1.card : ℝ) + (Bs2.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hB04 : ∀ L ∈ B₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hB4 L (Finset.mem_filter.mp hL).1
    obtain ⟨S', B', hS'S, hB'B0, hloss, hB'4, hdegS⟩ := h3 (η / 4) (by linarith) S B₀ hB04
    have hB'_lb : (η / 4) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by linarith
    let W0' := W0 ∩ S'; let W1' := W1 ∩ S'; let W2' := W2 ∩ S'; let W3' := W3 ∩ S'
    have hflt_eq : ∀ (W : Finset ℝ²), W ⊆ S → ∀ L ∈ B',
        (W ∩ S').filter (fun p => p ∈ L) = W.filter (fun p => p ∈ L) := by
      intro W hWS L hL
      have hLB : L ∈ B := (Finset.mem_filter.mp (hB'B0 hL)).1
      have heq := four_point_subset_eq hS'S (hB'4 L hL) (hB4 L hLB)
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      constructor
      · rintro ⟨⟨hpW, _⟩, hpL⟩; exact ⟨hpW, hpL⟩
      · rintro ⟨hpW, hpL⟩
        have hmem : p ∈ (↑L : Set ℝ²) ∩ (S : Set ℝ²) := ⟨hpL, Finset.mem_coe.mpr (hWS hpW)⟩
        rw [← heq] at hmem
        exact ⟨⟨hpW, Finset.mem_coe.mp hmem.2⟩, hpL⟩
    obtain ⟨F, hF0, hFdeg, hFcard⟩ := hN₄ S S' W0' W1' W2' W3' hN4 hS'S
      Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right
      (hd01.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hd02.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hd03.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hd12.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hd13.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hd23.mono Finset.inter_subset_left Finset.inter_subset_left)
      (hnc.subset (Finset.coe_subset.mpr hS'S)) B' hB'_lb (fun L hL => by
        obtain ⟨hLB, hnd⟩ := Finset.mem_filter.mp (hB'B0 hL)
        obtain ⟨_, hc0, hc1, hc2, hc3⟩ := hB L hLB
        refine ⟨hB'4 L hL, ?_, ?_, ?_, ?_, fun p hp q hq hpL hqL hpq => hnd p (hS'S hp) q (hS'S hq) hpL hqL hpq⟩
        · rw [hflt_eq W0 hW0 L hL]; exact hc0
        · rw [hflt_eq W1 hW1 L hL]; exact hc1
        · rw [hflt_eq W2 hW2 L hL]; exact hc2
        · rw [hflt_eq W3 hW3 L hL]; exact hc3) hdegS
    refine ⟨F, hF0, hFdeg, le_trans hFcard ?_⟩
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro S W0 W1 W2 W3 hS1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B hBcard hB _ _ _ _ _
    exfalso
    have hSt := h2 S B (fun L hL => (hB L hL).1)
    have hlt_nat : S.card * (S.card - 1) < S.card * S.card :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
    have hlt_r : (12 : ℝ) * (B.card : ℝ) < (S.card : ℝ) ^ 2 := by
      have h : ((12 * B.card : ℕ) : ℝ) < ((S.card * S.card : ℕ) : ℝ) := by
        exact_mod_cast lt_of_le_of_lt hSt hlt_nat
      push_cast at h; nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ η := not_lt.mp hη12
    have hSsq : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R3_H4_R3_H4_R3
