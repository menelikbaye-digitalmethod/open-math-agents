import OMAReductions.R_Erdos101_erdos_101_R17_H2_R3

-- Reduction Erdos101.erdos_101.R17.H2.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R17_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R17_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S V0 V1 V2 V3 : Finset ℝ²,
    N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
    V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
    Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
    Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
    ρ * (S.card : ℝ) ≤ (V0.card : ℝ) → ρ * (S.card : ℝ) ≤ (V1.card : ℝ) →
    ρ * (S.card : ℝ) ≤ (V2.card : ℝ) → ρ * (S.card : ℝ) ≤ (V3.card : ℝ) →
    ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²), Q ⊆ V0 ×ˢ V1 ×ˢ V2 ×ˢ V3 →
      (∀ q ∈ Q, Collinear ℝ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Set ℝ²)) →
      (∀ q ∈ Q, ∀ r ∈ Q,
        (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
        (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
        q = r) →
      (Q.card : ℝ) < ρ * (S.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R17_H2_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R17_H2_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R17_H2_R3_H2_R1
