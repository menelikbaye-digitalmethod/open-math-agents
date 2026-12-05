import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1

/-!
# Slope Elimination, Incidence Counting, and Heavy-Vertex Extraction for `Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R1.H3.R1.H3`

We decompose `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `2` and `-2`.
2. `H2`: Vertex-line incidence double counting (`∑ deg = 4 * |G|`) and degree cap (`3 * deg ≤ |V| - 1`).
3. `H3`: Heavy-vertex extraction yielding linearly many high-degree vertices carrying `≥ ε * |V|^2` incidences.
4. `H4`: Heavy-vertex incidence sparsity for non-slope-`(2, -2)` rainbow four-point lines (`0 < ε < 1 / 12`).
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Parallel-pencil four-point line bounds for slopes `2` and `-2`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)).card ≤ S.card ∧
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)).card ≤ S.card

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

/-- Heavy-vertex incidence sparsity on non-slope-`(2, -2)` rainbow four-point lines (`0 < ε < 1 / 12`). -/
def H4 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G₀ : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G₀, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
        p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧
        p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧
        p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0) →
    let H := V.filter (fun p => ε * (V.card : ℝ) ≤ ((G₀.filter (fun L => p ∈ L)).card : ℝ))
    ε * (V.card : ℝ) ≤ (H.card : ℝ) →
    (∑ p ∈ H, ((G₀.filter (fun L => p ∈ L)).card : ℝ)) < ε * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 _hvert _hhoriz K ε hε
  by_cases hε12 : ε < 1 / 12
  · obtain ⟨N₄, hN₄⟩ := h4 K ε hε hε12
    let N₁ := Nat.ceil (1 / ε) + 1
    refine ⟨max N₄ N₁, ?_⟩
    intro V B hVN hdisj hnc hBK χ U hUV hUdisj hgen G hG
    by_contra hnot
    push Not at hnot
    have hVN4 : N₄ ≤ V.card := le_trans (le_max_left _ _) hVN
    have hVN1 : N₁ ≤ V.card := le_trans (le_max_right _ _) hVN
    have hVpos : (0 : ℝ) < (V.card : ℝ) := by
      have : 1 ≤ V.card := le_trans (Nat.le_add_left 1 _) hVN1
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hV_ge : 1 / ε ≤ (V.card : ℝ) := by
      have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (1 / ε) : ℝ) ≤ (V.card : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hVN1
      exact le_trans hceil hle
    have hG4 : ∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := fun L hL => (hG L hL).1
    let Gs1 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)
    let Gs2 := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)
    let G₀ := G.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧ p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0)
    have hcov : G ⊆ G₀ ∪ (Gs1 ∪ Gs2) := by
      intro L hL
      by_cases hq1 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
      · by_cases hq2 : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hq2⟩))
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
          intro p hp q hq hpL hqL hpq
          exact ⟨fun h => hq1 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
                 fun h => hq2 ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
    have hcard_le : G.card ≤ G₀.card + Gs1.card + Gs2.card := by
      have h1u := Finset.card_le_card hcov
      have h2u := Finset.card_union_le G₀ (Gs1 ∪ Gs2)
      have h3u := Finset.card_union_le Gs1 Gs2
      omega
    obtain ⟨hGs1, hGs2⟩ := h1 V G hG4
    have hGs1_r : (Gs1.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have hcast : ((4 * Gs1.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hGs1
      push_cast at hcast
      linarith
    have hGs2_r : (Gs2.card : ℝ) ≤ (V.card : ℝ) / 4 := by
      have hcast : ((4 * Gs2.card : ℕ) : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hGs2
      push_cast at hcast
      linarith
    have h1le : (1 : ℝ) ≤ ε * (V.card : ℝ) := by
      have := (div_le_iff₀ hε).mp hV_ge; linarith
    have hVhalf : (V.card : ℝ) / 2 ≤ (ε / 2) * (V.card : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1le (le_of_lt hVpos); linarith
    have hG0_lb : (ε / 2) * (V.card : ℝ) ^ 2 ≤ (G₀.card : ℝ) := by
      have hcr : (G.card : ℝ) ≤ (G₀.card : ℝ) + (Gs1.card : ℝ) + (Gs2.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hG04 : ∀ L ∈ G₀, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
      fun L hL => hG4 L (Finset.mem_filter.mp hL).1
    obtain ⟨hsum, hdegcap⟩ := h2 V G₀ hG04
    have hcap_le : ∀ p ∈ V, (G₀.filter (fun L => p ∈ L)).card ≤ V.card := fun p hp => by
      have := hdegcap p hp; omega
    obtain ⟨hHcard, hHsum⟩ := h3 (ε / 2) (by linarith) V.card V G₀ le_rfl hsum hcap_le hG0_lb
    have h2e : 2 * (ε / 2) = ε := by ring
    simp only [h2e] at hHcard hHsum
    have hHlt := hN₄ V B hVN4 hdisj hnc hBK χ U hUV hUdisj hgen G₀ (fun L hL => by
      obtain ⟨hLG, hnd⟩ := Finset.mem_filter.mp hL
      obtain ⟨h4, hU, hax⟩ := hG L hLG
      exact ⟨h4, hU, fun p hp q hq hpL hqL hpq =>
        ⟨(hax p hp q hq hpL hqL hpq).1, (hax p hp q hq hpL hqL hpq).2,
         (hnd p hp q hq hpL hqL hpq).1, (hnd p hp q hq hpL hqL hpq).2⟩⟩) hHcard
    linarith
  · refine ⟨1, ?_⟩
    intro V B hV1 _ _ _ _ _ _ _ _ G hG
    obtain ⟨hsum, hdegcap⟩ := h2 V G (fun L hL => (hG L hL).1)
    have h12 : 12 * G.card ≤ V.card * (V.card - 1) := by
      have h1 : 12 * G.card = ∑ p ∈ V, 3 * (G.filter (fun L => p ∈ L)).card := by
        rw [← Finset.mul_sum, hsum]; ring
      have h2 : ∑ p ∈ V, 3 * (G.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ V, (V.card - 1) :=
        Finset.sum_le_sum fun p hp => hdegcap p hp
      simpa [h1, Finset.sum_const, smul_eq_mul] using h2
    have hlt_nat : V.card * (V.card - 1) < V.card * V.card :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
    have hlt_r : (12 : ℝ) * (G.card : ℝ) < (V.card : ℝ) ^ 2 := by
      have h : ((12 * G.card : ℕ) : ℝ) < ((V.card * V.card : ℕ) : ℝ) := by
        exact_mod_cast lt_of_le_of_lt h12 hlt_nat
      push_cast at h; nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ ε := not_lt.mp hε12
    have hVsq : (0 : ℝ) < (V.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast (show 0 < V.card by omega)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R1_H3_R2
