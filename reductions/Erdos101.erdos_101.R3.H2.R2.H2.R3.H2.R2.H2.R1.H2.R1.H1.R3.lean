import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1

/-!
# Slope Elimination, Steiner Packing, and Minimum-Degree Peeling Core for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1.H1` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `2` and `-2` on `T`.
2. `H2`: Steiner pair-packing bound (`12 * |A'| ≤ |U| * (|U| - 1)`).
3. `H3`: Iterative low-degree peeling extracting a linear-minimum-degree core `(U, A')`.
4. `H4`: Residual sparsity on a linear-minimum-degree, non-slope-`(2, -2)`, `B`-avoiding core `(U, A')`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `2` and `-2`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)).card ≤ S.card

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

/-- Residual sparsity on a linear-minimum-degree non-slope-`(2, -2)` `B`-avoiding core `(U, A')`. -/
def H4 : Prop :=
  ∀ s C : ℕ, 8 ≤ s → s ≤ 12 → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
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
    ∀ (U : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T → 12 * A'.card ≤ U.card * (U.card - 1) →
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q →
          p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧
          p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0) →
      (∀ p ∈ U, (1 / (8 * (s : ℝ))) * (T.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (A'.card : ℝ) < (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 s C hs _hs12 hC
  obtain ⟨N₄, hN₄⟩ := h4 s C hs _hs12 hC
  refine ⟨max N₄ (2 * s + 1), ?_⟩
  intro T B hTN hnc hBT _hB3 _h2B hBC hcovT hshr A _hAne _hStA hA
  by_contra hnot
  push Not at hnot
  have hTN4 : N₄ ≤ T.card := le_trans (le_max_left _ _) hTN
  have hTge : 2 * s + 1 ≤ T.card := le_trans (le_max_right _ _) hTN
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL => (hA L hL).1
  let As1 := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)
  let As2 := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)
  let A₀ := A.filter (fun L => ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q →
    p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧ p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0)
  have hcov : A ⊆ A₀ ∪ (As1 ∪ As2) := by
    intro L hL
    by_cases hq1 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
    · by_cases hq2 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro p hp q hq hpL hqL hpq
        exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
               fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : A.card ≤ A₀.card + As1.card + As2.card := by
    have h1u := Finset.card_le_card hcov
    have h2u := Finset.card_union_le A₀ (As1 ∪ As2)
    have h3u := Finset.card_union_le As1 As2
    omega
  obtain ⟨hAs1, hAs2⟩ := h1 T A hA4
  have hAs1_r : (As1.card : ℝ) ≤ (T.card : ℝ) / 4 := by
    have hcast : ((4 * As1.card : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hAs1
    push_cast at hcast
    linarith
  have hAs2_r : (As2.card : ℝ) ≤ (T.card : ℝ) / 4 := by
    have hcast : ((4 * As2.card : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hAs2
    push_cast at hcast
    linarith
  have hTA_r : (T.card : ℝ) ^ 2 ≤ (2 : ℝ) * (s : ℝ) * (A.card : ℝ) := by
    have h : ((T.card ^ 2 : ℕ) : ℝ) ≤ ((2 * s * A.card : ℕ) : ℝ) := by exact_mod_cast hnot
    push_cast at h; linarith
  have hA_lb : (1 / (2 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (A.card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have hTge_r : (2 : ℝ) * (s : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (show 2 * s ≤ T.card by omega)
  have hThalf : (T.card : ℝ) / 2 ≤ (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 := by
    rw [one_div, div_le_iff₀ (by positivity)]
    have hmul : (T.card : ℝ) * ((2 : ℝ) * (s : ℝ)) ≤ (T.card : ℝ) * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_left hTge_r (le_of_lt hT_pos)
    have hinv : (4 * (s : ℝ))⁻¹ * (T.card : ℝ) ^ 2 * 2 = (T.card : ℝ) ^ 2 / (2 * (s : ℝ)) := by
      field_simp [ne_of_gt hs_pos]; ring
    rw [hinv, le_div_iff₀ (by positivity)]
    nlinarith
  have hA0_lb : (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (A₀.card : ℝ) := by
    have hcr : (A.card : ℝ) ≤ (A₀.card : ℝ) + (As1.card : ℝ) + (As2.card : ℝ) := by exact_mod_cast hcard_le
    have hhalf : (1 / (2 * (s : ℝ))) * (T.card : ℝ) ^ 2 =
        (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 + (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 := by
      field_simp [ne_of_gt hs_pos]; ring
    linarith
  have hA04 : ∀ L ∈ A₀, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun L hL => hA4 L (Finset.mem_filter.mp hL).1
  obtain ⟨U, A', hUT, hA'A0, hloss, hA'4, hdeg⟩ := h3 (1 / (8 * (s : ℝ))) (by positivity) T A₀ hA04
  have hA'_lb : (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by
    have hhalf : (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 =
        (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 + (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 := by
      field_simp [ne_of_gt hs_pos]; ring
    linarith
  have hSt := h2 U A' hA'4
  have hA'_lt := hN₄ T B hTN4 hnc hBT hBC hcovT hshr U A' hUT hSt (fun L hL => by
    obtain ⟨hLA, hnd⟩ := Finset.mem_filter.mp (hA'A0 hL)
    exact ⟨hA'4 L hL, (hA L hLA).2, fun p hp q hq hpL hqL hpq => hnd p (hUT hp) q (hUT hq) hpL hqL hpq⟩) hdeg
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3
