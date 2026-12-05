import OMAReductions.R_Erdos101_erdos_101_R19_H2_R3_H2_R1

-- Reduction Erdos101.erdos_101.R19.H2.R3.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 6 → ∃ N : ℕ,
    ∀ (S A' B' C' : Finset ℝ²) (T' : Finset (ℝ² × ℝ² × ℝ²)),
      N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
      A' ⊆ S → B' ⊆ S → C' ⊆ S →
      Disjoint A' B' → Disjoint A' C' → Disjoint B' C' →
      T' ⊆ A' ×ˢ B' ×ˢ C' →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ A'.card →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ B'.card →
      (2 / 9 : ℝ) * c * (S.card : ℝ) ≤ C'.card →
      (∀ t ∈ T',
        0 < (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1]) →
      (∀ a ∈ A', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.1 = a)).card) →
      (∀ b ∈ B', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.1 = b)).card) →
      (∀ x ∈ C', (c / 18 : ℝ) * (S.card : ℝ) ^ 2 ≤ (T'.filter (fun t => t.2.2 = x)).card) →
      (∀ p ∈ A' ∪ B' ∪ C', ∃ L : Finset (AffineSubspace ℝ ℝ²),
        (c / 162 : ℝ) * (S.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 ∧
        3 * L.card ≤ S.card - 1 ∧
        ∀ l ∈ L, p ∈ l ∧ l ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (T'.card : ℝ) < (c / 18 : ℝ) * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R19_H2_R3_H2_R1_H2_R1
