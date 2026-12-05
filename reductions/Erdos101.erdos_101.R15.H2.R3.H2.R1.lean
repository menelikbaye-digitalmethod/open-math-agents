import OMAReductions.R_Erdos101_erdos_101_R15_H2_R3

-- Reduction Erdos101.erdos_101.R15.H2.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R15_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R15_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → 0 < ρ → ∃ N : ℕ,
    ∀ (S W : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)) (D : ℕ),
      N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
      (∀ q ∈ Q,
        q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
        q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
        q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
        ∃ t1 t2 : ℝ, 0 < t1 ∧ t1 < t2 ∧ t2 < 1 ∧
          q.2.1 = (1 - t1) • q.1 + t1 • q.2.2.2 ∧ q.2.2.1 = (1 - t2) • q.1 + t2 • q.2.2.2) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        2 ≤ (({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset ℝ²) ∩
             ({r.1, r.2.1, r.2.2.1, r.2.2.2} : Finset ℝ²)).card → q = r) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.2.2)).card = 2 * Q.card) →
      (∑ p ∈ S, (Q.filter (fun q => p = q.2.1 ∨ p = q.2.2.1)).card = 2 * Q.card) →
      16 * Q.card ^ 2 ≤ S.card *
        ∑ p ∈ S, (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ^ 2 →
      W ⊆ S → ρ * (S.card : ℝ) ≤ (W.card : ℝ) → ρ * (S.card : ℝ) ≤ (D : ℝ) → 3 * D ≤ S.card →
      (∀ p ∈ W,
        D ≤ (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card ∧
        (Q.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card < 2 * D) →
      (Q.card : ℝ) < η * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R15_H2_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R15_H2_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R15_H2_R3_H2_R1
