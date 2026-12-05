import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9_H2_R1

-- Reduction Erdos101.erdos_101.R3.H2.R9.H2.R1.H2.R2 of step Erdos101.erdos_101.R3.H2.R9.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

-- Each four-point line accounts for twelve ordered pairs, disjoint across lines.
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    12 * A.card ≤ U.card * U.card

-- A core of linear minimum degree occupies a vanishing fraction of the points.
def H2 : Prop :=
  ∀ s C D k : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    let K := (B.powersetCard 2).image (fun A : Finset ℝ² => affineSpan ℝ (A : Set ℝ²))
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
      p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ p ∈ T \ B, (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∀ U' : Finset ℝ², U' ⊆ T \ B →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (U' : Set ℝ²) ∧
          (∀ p ∈ U', ∀ q ∈ U', p ≠ q → p ∈ L → q ∈ L →
            (∀ M ∈ K, p ∈ M → q ∉ M) ∧
            (∀ r ∈ T \ B, ∀ M1 ∈ K, ∀ M2 ∈ K, p ∈ M1 → r ∈ M1 → r ∈ M2 → q ∉ M2))) →
        (∀ p ∈ U', T.card ≤ (4 * s) * (A'.filter (fun L => p ∈ L)).card) →
        k * U'.card < T.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1.H2 := by
  intro pairs sparse s C D hs
  obtain ⟨N, bound⟩ := sparse s C D (4 * s) hs
  refine ⟨max N 1, ?_⟩
  intro T B
  dsimp only
  intro hN hnc hBT hB hgen hdeg U hU A hA hmin
  have small := bound T B ((le_max_left N 1).trans hN) hnc hBT hB hgen hdeg U hU A hA hmin
  have hp := pairs U A (fun L hL => (hA L hL).1)
  have hUT : U.card ≤ T.card := Finset.card_le_card (hU.trans Finset.sdiff_subset)
  have ht : 0 < T.card := (le_max_right N 1).trans hN
  calc
    4 * s * A.card ≤ (4 * s) * (U.card * U.card) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = (4 * s * U.card) * U.card := by ring
    _ ≤ (4 * s * U.card) * T.card := Nat.mul_le_mul_left _ hUT
    _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right small ht
    _ = T.card ^ 2 := by ring

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R1_H2_R2
