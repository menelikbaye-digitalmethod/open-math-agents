import OMAReductions.R_Erdos101_erdos_101_R16_H2_R1

-- Reduction Erdos101.erdos_101.R16.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R16_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R16_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
    (((S ×ˢ S).filter (fun p : ℝ² × ℝ² =>
      p.1 ≠ p.2 ∧
      ρ * (S.card : ℝ) ≤
        ((S.filter (fun x : ℝ² =>
          ¬ Collinear ℝ ({p.1, p.2, x} : Set ℝ²) ∧
          line[ℝ, p.1, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, p.2, x] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) <
      ρ * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R16_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R16_H2_R1_H2_R1
