import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2

/-!
# Slope Elimination, Incidence Counting, and Heavy-Vertex Core for `Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2.H2` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `1` and `-1` on `U`.
2. `H2`: Incidence double counting (`∑ deg = 4 * |L₀|`) and degree cap (`3 * deg ≤ |U| - 1`).
3. `H3`: Heavy-vertex extraction yielding linearly many high-degree vertices in `U`.
4. `H4`: Contradiction on the enriched heavy-vertex non-slope-`(1, -1)` subconfiguration.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R2

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `1` and `-1`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)).card ≤ S.card

/-- Vertex-line incidence identity and per-vertex degree cap for four-point lines. -/
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)

/-- Heavy-vertex extraction from incidence counting. -/
def H3 : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    S.card ≤ n →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) →
    (∀ p ∈ S, (A.filter (fun L => p ∈ L)).card ≤ S.card) →
    δ * (n : ℝ) ^ 2 ≤ (A.card : ℝ) →
    let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ))
    2 * δ * (n : ℝ) ≤ (H.card : ℝ) ∧
    2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ)

/-- Enriched heavy-vertex core contradiction on non-slope-`(1, -1)` four-point lines in `U`. -/
def H4 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    ∀ (U : Finset ℝ²) (L₀ : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T → T.card ≤ 4 * s * U.card →
      (∀ l ∈ L₀, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
        ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q →
          p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧
          p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0) →
      let H := U.filter (fun p => (1 / (4 * (s : ℝ))) * (T.card : ℝ) ≤ ((L₀.filter (fun l => p ∈ l)).card : ℝ))
      (1 / (4 * (s : ℝ))) * (T.card : ℝ) ≤ (H.card : ℝ) →
      (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ ∑ p ∈ H, ((L₀.filter (fun l => p ∈ l)).card : ℝ) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 h4 s C hs
  obtain ⟨N₄, hN₄⟩ := h4 s C hs
  refine ⟨max N₄ (4 * s + 1), ?_⟩
  intro T B hTN hnc hBT hBC hcovT hshr
  rintro ⟨U, L, hUT, hTU, hTL, hL, _, _, _⟩
  have hTN4 : N₄ ≤ T.card := le_trans (le_max_left _ _) hTN
  have hTge : 4 * s + 1 ≤ T.card := le_trans (le_max_right _ _) hTN
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast (show 0 < T.card by omega)
  have hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun l hl => (hL l hl).1
  let Ls1 := L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0)
  let Ls2 := L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0)
  let L₀ := L.filter (fun l => ∀ p ∈ U, ∀ q ∈ U, p ∈ l → q ∈ l → p ≠ q →
    p 1 - (1 : ℝ) * p 0 ≠ q 1 - (1 : ℝ) * q 0 ∧ p 1 - (-1 : ℝ) * p 0 ≠ q 1 - (-1 : ℝ) * q 0)
  have hcov : L ⊆ L₀ ∪ (Ls1 ∪ Ls2) := by
    intro l hl
    by_cases hq1 : ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 1 - (1 : ℝ) * p 0 = q 1 - (1 : ℝ) * q 0
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hq1⟩))
    · by_cases hq2 : ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 1 - (-1 : ℝ) * p 0 = q 1 - (-1 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hq2⟩))
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, ?_⟩)
        intro p hp q hq hpl hql hpq
        exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpl, hql, hpq, h⟩,
               fun h => hq2 ⟨p, hp, q, hq, hpl, hql, hpq, h⟩⟩
  have hcard_le : L.card ≤ L₀.card + Ls1.card + Ls2.card := by
    have h1u := Finset.card_le_card hcov
    have h2u := Finset.card_union_le L₀ (Ls1 ∪ Ls2)
    have h3u := Finset.card_union_le Ls1 Ls2
    omega
  obtain ⟨hLs1, hLs2⟩ := h1 U L hL4
  have hUT_c : U.card ≤ T.card := Finset.card_le_card hUT
  have hLs1_r : (Ls1.card : ℝ) ≤ (T.card : ℝ) / 4 := by
    have hnat : 4 * Ls1.card ≤ T.card := le_trans hLs1 hUT_c
    have hcast : ((4 * Ls1.card : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have hLs2_r : (Ls2.card : ℝ) ≤ (T.card : ℝ) / 4 := by
    have hnat : 4 * Ls2.card ≤ T.card := le_trans hLs2 hUT_c
    have hcast : ((4 * Ls2.card : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hnat
    push_cast at hcast
    linarith
  have hTL_r : (T.card : ℝ) ^ 2 ≤ 4 * (s : ℝ) * (L.card : ℝ) := by
    have h : ((T.card ^ 2 : ℕ) : ℝ) ≤ ((4 * s * L.card : ℕ) : ℝ) := by exact_mod_cast hTL
    push_cast at h; linarith
  have hL_lb : (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith
  have hTge_r : 4 * (s : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast (show 4 * s ≤ T.card by omega)
  have hThalf : (T.card : ℝ) / 2 ≤ (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 := by
    rw [one_div, div_le_iff₀ (by positivity)]
    have hmul : (T.card : ℝ) * (4 * (s : ℝ)) ≤ (T.card : ℝ) * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_left hTge_r (le_of_lt hT_pos)
    have hinv : (8 * (s : ℝ))⁻¹ * (T.card : ℝ) ^ 2 * 2 = (T.card : ℝ) ^ 2 / (4 * (s : ℝ)) := by
      field_simp [ne_of_gt hs_pos]; ring
    rw [hinv, le_div_iff₀ (by positivity)]
    nlinarith
  have hL0_lb : (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 ≤ (L₀.card : ℝ) := by
    have hcr : (L.card : ℝ) ≤ (L₀.card : ℝ) + (Ls1.card : ℝ) + (Ls2.card : ℝ) := by exact_mod_cast hcard_le
    have hhalf : (1 / (4 * (s : ℝ))) * (T.card : ℝ) ^ 2 =
        (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 + (1 / (8 * (s : ℝ))) * (T.card : ℝ) ^ 2 := by
      field_simp [ne_of_gt hs_pos]; ring
    linarith
  have hL04 : ∀ l ∈ L₀, l ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    fun l hl => hL4 l (Finset.mem_filter.mp hl).1
  obtain ⟨hsum, hdegcap⟩ := h2 U L₀ hL04
  have hcap_le : ∀ p ∈ U, (L₀.filter (fun l => p ∈ l)).card ≤ U.card := fun p hp => by
    have := hdegcap p hp; omega
  obtain ⟨hHcard, hHsum⟩ := h3 (1 / (8 * (s : ℝ))) (by positivity) T.card U L₀ hUT_c hsum hcap_le hL0_lb
  have h2d : 2 * (1 / (8 * (s : ℝ))) = 1 / (4 * (s : ℝ)) := by
    field_simp [ne_of_gt hs_pos]; ring
  simp only [h2d] at hHcard hHsum
  exact hN₄ T B hTN4 hnc hBT hBC hcovT hshr U L₀ hUT hTU (fun l hl => by
    obtain ⟨hlL, hnd⟩ := Finset.mem_filter.mp hl
    exact ⟨(hL l hlL).1, (hL l hlL).2, hnd⟩) hHcard hHsum

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R2
