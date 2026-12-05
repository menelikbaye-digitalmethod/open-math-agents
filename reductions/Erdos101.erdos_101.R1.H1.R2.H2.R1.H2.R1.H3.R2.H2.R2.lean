import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2

/-!
# Slope Elimination, Incidence Counting, and Heavy-Vertex Core for `Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R1.H3.R2.H2`

We decompose `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2.H2` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `2` and `-2` on `S`.
2. `H2`: Vertex-line incidence double counting (`∑ deg = 4 * |B₀|`) and degree cap (`3 * deg ≤ |S| - 1`).
3. `H3`: Heavy-vertex extraction yielding linearly many vertices in `S` with degree `≥ η * |S|`.
4. `H4`: Algebraic curve capture on `W0` from a non-slope-`(2, -2)` heavy-vertex 4-partite core.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2

open EuclideanGeometry MvPolynomial Finset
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

/-- Algebraic curve capture on `W0` from a non-slope-`(2, -2)` heavy-vertex 4-partite core. -/
def H4 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∀ B₀ : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ B₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1 ∧
          ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
            p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧ p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0) →
        let H := S.filter (fun p => η * (S.card : ℝ) ≤ ((B₀.filter (fun L => p ∈ L)).card : ℝ))
        η * (S.card : ℝ) ≤ (H.card : ℝ) →
        η * (S.card : ℝ) ^ 2 ≤ ∑ p ∈ H, ((B₀.filter (fun L => p ∈ L)).card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 η hη
  by_cases hη12 : η < 1 / 12
  · obtain ⟨d, c, hc, N₄, hN₄⟩ := h4 η hη hη12
    let N₁ := Nat.ceil (1 / η) + 1
    refine ⟨d, c, hc, max N₄ N₁, ?_⟩
    intro S W0 W1 W2 W3 hSN hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc _hmel _ _ _ _ B hBcard hB _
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
    let Bs1 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)
    let Bs2 := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)
    let B₀ := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧ p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0)
    have hcov : B ⊆ B₀ ∪ (Bs1 ∪ Bs2) := by
      intro L hL
      by_cases hq1 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
      · by_cases hq2 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0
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
    obtain ⟨hsum, hdegcap⟩ := h2 S B₀ hB04
    have hcap_le : ∀ p ∈ S, (B₀.filter (fun L => p ∈ L)).card ≤ S.card := fun p hp => by
      have := hdegcap p hp; omega
    obtain ⟨hHcard, hHsum⟩ := h3 (η / 2) (by linarith) S.card S B₀ le_rfl hsum hcap_le hB0_lb
    have h2e : 2 * (η / 2) = η := by ring
    simp only [h2e] at hHcard hHsum
    exact hN₄ S W0 W1 W2 W3 hN4 hW0 hW1 hW2 hW3 hd01 hd02 hd03 hd12 hd13 hd23 hnc B₀ (fun L hL => by
      obtain ⟨hLB, hnd⟩ := Finset.mem_filter.mp hL
      obtain ⟨h4, hc0, hc1, hc2, hc3⟩ := hB L hLB
      exact ⟨h4, hc0, hc1, hc2, hc3, hnd⟩) hHcard hHsum
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro S W0 W1 W2 W3 hS1 _ _ _ _ _ _ _ _ _ _ _ _hmel _ _ _ _ B hBcard hB _
    exfalso
    obtain ⟨hsum, hdegcap⟩ := h2 S B (fun L hL => (hB L hL).1)
    have h12 : 12 * B.card ≤ S.card * (S.card - 1) := by
      have h1 : 12 * B.card = ∑ p ∈ S, 3 * (B.filter (fun L => p ∈ L)).card := by
        rw [← Finset.mul_sum, hsum]; ring
      have h2 : ∑ p ∈ S, 3 * (B.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ S, (S.card - 1) :=
        Finset.sum_le_sum fun p hp => hdegcap p hp
      simpa [h1, Finset.sum_const, smul_eq_mul] using h2
    have hlt_nat : S.card * (S.card - 1) < S.card * S.card :=
      Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (by omega) Nat.zero_lt_one) (by omega)
    have hlt_r : (12 : ℝ) * (B.card : ℝ) < (S.card : ℝ) ^ 2 := by
      have h : ((12 * B.card : ℕ) : ℝ) < ((S.card * S.card : ℕ) : ℝ) := by
        exact_mod_cast lt_of_le_of_lt h12 hlt_nat
      push_cast at h; nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ η := not_lt.mp hη12
    have hSsq : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
      have : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast (show 0 < S.card by omega)
      positivity
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1_H3_R2_H2_R2
