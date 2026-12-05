import OMAReductions.R_Erdos101_erdos_101_R17_H2_R1

-- Reduction Erdos101.erdos_101.R17.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R17_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset
open OMA.R_Erdos101_erdos_101_R17_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ N : ℕ,
    ∀ S T : Finset ℝ², ∀ u v : ℝ²,
      N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
      12 * (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card * (S.card - 1) →
      η * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      u ∈ S → v ∈ S → u ≠ v →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | u ∈ L}).ncard : ℝ) →
      η * (S.card : ℝ) ≤ (({L ∈ linesWithPointsFor 4 (S : Set ℝ²) | v ∈ L}).ncard : ℝ) →
      T ⊆ S →
      (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
        line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, u, x] ≠ line[ℝ, v, x]) →
      (T.card : ℝ) < ρ * (S.card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R17_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R17_H2_R1_H2_R1
