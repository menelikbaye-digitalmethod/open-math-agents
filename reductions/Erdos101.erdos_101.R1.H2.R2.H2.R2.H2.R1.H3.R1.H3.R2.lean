import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1

/-!
# Slope Elimination, Incidence Counting, and Heavy-Vertex Extraction for `Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R1.H3`

We decompose `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1.H3` into four distinct steps:
1. `H1`: Parallel-pencil four-point line bounds for slopes `2` and `-2`.
2. `H2`: Incidence double counting (`∑ deg = 4 * |A₀|`) and degree cap (`3 * deg ≤ |S| - 1`), closing `ε ≥ 1 / 12`.
3. `H3`: Heavy-vertex extraction yielding linearly many vertices `H ⊆ S` with degree `≥ ε * n`.
4. `H4`: Heavy-vertex incidence sparsity for non-slope-`(2, -2)` off-component lines (`0 < ε < 1 / 12`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2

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

/-- Heavy-vertex incidence sparsity for non-slope-`(2, -2)` off-component lines (`0 < ε < 1 / 12`). -/
def H4 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ C : Finset (MvPolynomial (Fin 2) ℝ), C.card ≤ d →
        (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ d) →
        (∀ p ∈ S, ∃ G ∈ C, eval (fun i => p i) G = 0) →
        ∀ A₀ : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∀ G ∈ C, ∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) G ≠ 0) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧
              p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧
              p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0) →
          let H := S.filter (fun p => ε * (n : ℝ) ≤ ((A₀.filter (fun L => p ∈ L)).card : ℝ))
          ε * (n : ℝ) ≤ (H.card : ℝ) →
          (∑ p ∈ H, ((A₀.filter (fun L => p ∈ L)).card : ℝ)) < ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4 _hvert _hhoriz d ε hε
  by_cases hε12 : ε < 1 / 12
  · obtain ⟨N₄, hN₄⟩ := h4 d ε hε hε12
    let N₁ := Nat.ceil (1 / ε) + 1
    refine ⟨max N₄ N₁, ?_⟩
    intro n hn S hSn hnc C hCd hCir hcovC A hA
    by_contra hnot
    push Not at hnot
    have hn4 : N₄ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn1
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one this
    have hn_ge : (1 : ℝ) / ε ≤ (n : ℝ) := by
      have hceil : (1 : ℝ) / ε ≤ (Nat.ceil ((1 : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((1 : ℝ) / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (Nat.le_succ _) hn1
      exact le_trans hceil hle
    have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hA L hL).1
    let As1 := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0)
    let As2 := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0)
    let A₀ := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
      p 1 - (2 : ℝ) * p 0 ≠ q 1 - (2 : ℝ) * q 0 ∧ p 1 - (-2 : ℝ) * p 0 ≠ q 1 - (-2 : ℝ) * q 0)
    have hcov : A ⊆ A₀ ∪ (As1 ∪ As2) := by
      intro L hL
      by_cases hq1 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (2 : ℝ) * p 0 = q 1 - (2 : ℝ) * q 0
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hq1⟩))
      · by_cases hq2 : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - (-2 : ℝ) * p 0 = q 1 - (-2 : ℝ) * q 0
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
    obtain ⟨hAs1, hAs2⟩ := h1 S A hA4
    have hAs1_r : (As1.card : ℝ) ≤ (n : ℝ) / 4 := by
      have hnat : 4 * As1.card ≤ n := le_trans hAs1 hSn
      have hcast : ((4 * As1.card : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have hAs2_r : (As2.card : ℝ) ≤ (n : ℝ) / 4 := by
      have hnat : 4 * As2.card ≤ n := le_trans hAs2 hSn
      have hcast : ((4 * As2.card : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      linarith
    have h1le : (1 : ℝ) ≤ ε * (n : ℝ) := by
      have := (div_le_iff₀ hε).mp hn_ge; linarith
    have hnhalf : (n : ℝ) / 2 ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1le (le_of_lt hn_pos); linarith
    have hA0_lb : (ε / 2) * (n : ℝ) ^ 2 ≤ (A₀.card : ℝ) := by
      have hcr : (A.card : ℝ) ≤ (A₀.card : ℝ) + (As1.card : ℝ) + (As2.card : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hA04 : ∀ L ∈ A₀, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      fun L hL => hA4 L (Finset.mem_filter.mp hL).1
    obtain ⟨hsum, hdegcap⟩ := h2 S A₀ hA04
    have hcap_le : ∀ p ∈ S, (A₀.filter (fun L => p ∈ L)).card ≤ S.card := fun p hp => by
      have := hdegcap p hp; omega
    obtain ⟨hHcard, hHsum⟩ := h3 (ε / 2) (by linarith) n S A₀ hSn hsum hcap_le hA0_lb
    have h2e : 2 * (ε / 2) = ε := by ring
    simp only [h2e] at hHcard hHsum
    have hHlt := hN₄ n hn4 S hSn hnc C hCd hCir hcovC A₀ (fun L hL => by
      obtain ⟨hLA, hnd⟩ := Finset.mem_filter.mp hL
      obtain ⟨h4, hoff, hax⟩ := hA L hLA
      exact ⟨h4, hoff, fun p hp q hq hpL hqL hpq =>
        ⟨(hax p hp q hq hpL hqL hpq).1, (hax p hp q hq hpL hqL hpq).2,
         (hnd p hp q hq hpL hqL hpq).1, (hnd p hp q hq hpL hqL hpq).2⟩⟩) hHcard
    linarith
  · refine ⟨1, ?_⟩
    intro n _ S hSn _ C _ _ _ A hA
    obtain ⟨hsum, hdegcap⟩ := h2 S A (fun L hL => (hA L hL).1)
    have h12 : 12 * A.card ≤ S.card * S.card := by
      have h1 : 12 * A.card = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := by
        rw [← Finset.mul_sum, hsum]; ring
      have h2 : ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ ∑ _p ∈ S, S.card :=
        Finset.sum_le_sum fun p hp => le_trans (hdegcap p hp) (Nat.sub_le S.card 1)
      simpa [h1, Finset.sum_const, smul_eq_mul] using h2
    have hle_n : 12 * A.card ≤ n * n := le_trans h12 (Nat.mul_le_mul hSn hSn)
    have hle_r : (12 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h : ((12 * A.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle_n
      push_cast at h; nlinarith
    have hge12 : (1 : ℝ) / 12 ≤ ε := not_lt.mp hε12
    nlinarith [sq_nonneg (n : ℝ)]

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R1_H3_R2
