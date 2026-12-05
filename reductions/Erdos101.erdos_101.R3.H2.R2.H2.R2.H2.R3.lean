import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2

/-!
# Asymptotic anchor-quarter bound and non-degeneracy witnesses for R3.H2.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R3.H2.R2.H2.R2.H2` into three steps:
- `H1`: for `16 * C + 1 ≤ T.card`, `B.card ^ 2 ≤ C * T.card` forces `4 * B.card < T.card` and
  `3 * T.card ≤ 4 * (T \ B).card`.
- `H2`: for `1 ≤ T.card`, `U = T \ B` is nonempty, forcing `4 ≤ B.card` and
  `1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard`.
- `H3`: refutation carrying `4 * B.card < T.card`, `3 * T.card ≤ 4 * U.card`, `4 ≤ B.card`, and
  `1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3

open EuclideanGeometry
open scoped Classical

/-- For `16 * C + 1 ≤ T.card`, `B.card ^ 2 ≤ C * T.card` yields `4 * B.card < T.card` and
`3 * T.card ≤ 4 * (T \ B).card`. -/
def H1 : Prop :=
  ∀ C : ℕ, ∀ T B : Finset ℝ², 16 * C + 1 ≤ T.card → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    4 * B.card < T.card ∧ 3 * T.card ≤ 4 * (T \ B).card

/-- Nonemptiness of `U = T \ B` yields `4 ≤ B.card` and `1 ≤ (linesWithPointsFor 4 U).ncard`. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T B : Finset ℝ², 1 ≤ T.card →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    4 ≤ B.card ∧ 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard

/-- Refutation carrying the quarter-anchor cap and non-degeneracy witnesses. -/
def H3 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    4 * B.card < T.card → 3 * T.card ≤ 4 * U.card →
    4 ≤ B.card → 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 s C hs
  obtain ⟨N, hN⟩ := h3 s C hs
  refine ⟨max N (16 * C + 1), ?_⟩
  intro T B hNT hcap hBT hBcard hgen hclean hdense
  dsimp only
  intro hUsize hUdense hcap2 h4dist
  have h16 : 16 * C + 1 ≤ T.card := (le_max_right ..).trans hNT
  obtain ⟨h4B, h34⟩ := h1 C T B h16 hBT hBcard
  obtain ⟨hB4, hL1⟩ := h2 s hs T B (by omega) hUsize hUdense h4dist
  exact hN T B ((le_max_left ..).trans hNT) hcap hBT hBcard hgen hclean hdense hUsize hUdense hcap2 h4dist
    h4B h34 hB4 hL1

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
