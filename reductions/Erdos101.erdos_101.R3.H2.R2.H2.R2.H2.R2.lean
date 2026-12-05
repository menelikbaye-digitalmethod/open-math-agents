import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2

/-!
# Anchor-free density transfer and quadratic anchor covering cap for R3.H2.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R3.H2.R2.H2.R2.H2` into three steps:
- `H1`: `B.card ≤ U.card`, `B.card ^ 2 ≤ 2 * C * U.card`, and `3 * U.card ^ 2 ≤ 4 * s * |L_4(U)|`.
- `H2`: covering `U` by anchor joins with the 2-point cap yields `U.card ≤ 2 * B.card ^ 2`,
  and `NonCollinearFor 5 (U : Set ℝ²)`.
- `H3`: refutation carrying these anchor-free size and covering invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Cardinality and density transfer to `U = T \ B`. -/
def H1 : Prop :=
  ∀ s C : ℕ, ∀ T B : Finset ℝ², B ⊆ T → B.card ^ 2 ≤ C * T.card →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    B.card ≤ U.card ∧ B.card ^ 2 ≤ 2 * C * U.card ∧
      3 * U.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard

/-- Quadratic anchor-join covering cap `U.card ≤ 2 * B.card ^ 2` and `NonCollinearFor 5 U`. -/
def H2 : Prop :=
  ∀ T B : Finset ℝ², NonCollinearFor 5 (T : Set ℝ²) →
    let U := T \ B
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    U.card ≤ 2 * B.card ^ 2 ∧ NonCollinearFor 5 (U : Set ℝ²)

/-- Refutation carrying the anchor-free size, density, and quadratic covering bounds. -/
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
    B.card ≤ U.card → B.card ^ 2 ≤ 2 * C * U.card →
    3 * U.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    U.card ≤ 2 * B.card ^ 2 → NonCollinearFor 5 (U : Set ℝ²) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 h3 s C hs
  obtain ⟨N, hN⟩ := h3 s C hs
  refine ⟨N, ?_⟩
  intro T B hNT hcap hBT hBcard hgen hclean hdense
  dsimp only
  intro hUsize hUdense hcap2 h4dist
  obtain ⟨hBU, hB2U, hU3⟩ := h1 s C T B hBT hBcard hUsize hUdense
  obtain ⟨hUcov, hUnc⟩ := h2 T B hcap hcap2 h4dist
  exact hN T B hNT hcap hBT hBcard hgen hclean hdense hUsize hUdense hcap2 h4dist hBU hB2U hU3 hUcov hUnc

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R2
