import OMAReductions.R_Erdos101_erdos_101_R14_H2_R3

-- Reduction Erdos101.erdos_101.R14.H2.R3.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R14_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical Finset BigOperators
open OMA.R_Erdos101_erdos_101_R14_H2_R3 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
  ∀ (S A B C D : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
  let n : ℝ := S.card
  let L4 := linesWithPointsFor 4 (S : Set ℝ²)
  let E_AB := Q'.image (fun q => (q.1, q.2.1))
  let E_BC := Q'.image (fun q => (q.2.1, q.2.2.1))
  let E_CD := Q'.image (fun q => (q.2.2.1, q.2.2.2))
  let E_DA := Q'.image (fun q => (q.2.2.2, q.1))
  let L (E : Finset (ℝ² × ℝ²)) := E.image (fun p => line[ℝ, p.1, p.2])
  N ≤ S.card → (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
  A ⊆ S → B ⊆ S → C ⊆ S → D ⊆ S →
  Disjoint A B → Disjoint A C → Disjoint A D →
  Disjoint B C → Disjoint B D → Disjoint C D →
  ρ * n ≤ A.card → ρ * n ≤ B.card → ρ * n ≤ C.card → ρ * n ≤ D.card →
  (∀ q ∈ Q', q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D ∧
    line[ℝ, q.1, q.2.1] ∈ L4 ∧ line[ℝ, q.2.1, q.2.2.1] ∈ L4 ∧
    line[ℝ, q.2.2.1, q.2.2.2] ∈ L4 ∧ line[ℝ, q.2.2.2, q.1] ∈ L4 ∧
    line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.1, q.2.2.1] ∧
    line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
    line[ℝ, q.2.2.1, q.2.2.2] ≠ line[ℝ, q.2.2.2, q.1] ∧
    line[ℝ, q.2.2.2, q.1] ≠ line[ℝ, q.1, q.2.1] ∧
    line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
    line[ℝ, q.2.1, q.2.2.1] ≠ line[ℝ, q.2.2.2, q.1]) →
  (∀ a ∈ A, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.1 = a)).card) →
  (∀ b ∈ B, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.1 = b)).card) →
  (∀ x ∈ C, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.2.1 = x)).card) →
  (∀ d ∈ D, ρ * n ^ 3 ≤ (Q'.filter (fun q => q.2.2.2 = d)).card) →
  E_AB.card ≤ 4 * (L E_AB).card → E_BC.card ≤ 4 * (L E_BC).card →
  E_CD.card ≤ 4 * (L E_CD).card → E_DA.card ≤ 4 * (L E_DA).card →
  (ρ / 4) * n ^ 2 ≤ (L E_AB).card → (ρ / 4) * n ^ 2 ≤ (L E_BC).card →
  (ρ / 4) * n ^ 2 ≤ (L E_CD).card → (ρ / 4) * n ^ 2 ≤ (L E_DA).card →
  Q'.card ^ 2 ≤ A.card * ∑ a ∈ A, (Q'.filter (fun q => q.1 = a)).card ^ 2 →
  (Q'.card : ℝ) < ρ * n ^ 4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R14_H2_R3.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R14_H2_R3.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R14_H2_R3_H2_R1
