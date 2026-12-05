import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2

-- Reduction Erdos101.erdos_101.R22.H2.R2.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R22_H2_R2 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 28 → ∃ M : ℕ,
    ∀ (W : Finset ℝ²) (Q : Finset (Finset ℝ²)), M ≤ W.card →
      (∀ G₅ : Finset ℝ², G₅ ⊆ W → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
      Q ⊆ W.powersetCard 4 →
      (∀ e ∈ Q, Collinear ℝ (e : Set ℝ²)) →
      (∀ e1 ∈ Q, ∀ e2 ∈ Q, e1 ≠ e2 → (e1 ∩ e2).card ≤ 1) →
      (∀ p ∈ W, η * (W.card : ℝ) ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ)) →
      (∀ p ∈ W, 3 * (Q.filter (fun e => p ∈ e)).card ≤ W.card - 1) →
      (∑ p ∈ W, (Q.filter (fun e => p ∈ e)).card = 4 * Q.card) →
      12 * Q.card ≤ W.card * (W.card - 1) →
      (Q.card : ℝ) < η * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R22_H2_R2.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R22_H2_R2.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R22_H2_R2_H2_R1
