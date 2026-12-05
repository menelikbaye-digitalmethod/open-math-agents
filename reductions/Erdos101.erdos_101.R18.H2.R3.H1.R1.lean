import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3

-- Reduction Erdos101.erdos_101.R18.H2.R3.H1.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R18_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ t e : ℝ, 0 < t → 0 < e → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
    ((S.filter (fun b =>
      t * (S.card : ℝ) ≤ ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) < e * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18_H2_R3.H1 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R18_H2_R3.H1
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R1
