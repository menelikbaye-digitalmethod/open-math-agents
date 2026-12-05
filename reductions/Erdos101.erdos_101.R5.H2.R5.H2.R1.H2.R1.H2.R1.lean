import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R5.H2.R5.H2.R1.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (V T : Finset ℝ²) (D : ℕ),
    N ≤ V.card → T ⊆ V → (∀ G₅ : Finset ℝ², G₅ ⊆ V → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
    ∀ q₁ q₂ q₃ q₄ : ℝ², q₁ ∈ V → q₂ ∈ V → q₃ ∈ V → q₄ ∈ V →
      ¬ Collinear ℝ ({q₁, q₂, q₃} : Set ℝ²) →
      ¬ Collinear ℝ ({q₁, q₂, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₂, q₃, q₄} : Set ℝ²) →
      ¬ Collinear ℝ ({q₃, q₁, q₄} : Set ℝ²) →
      (∀ p ∈ T,
        p ∉ line[ℝ, q₁, q₂] ∧ p ∉ line[ℝ, q₂, q₃] ∧ p ∉ line[ℝ, q₃, q₁] ∧
        p ∉ line[ℝ, q₁, q₄] ∧ p ∉ line[ℝ, q₂, q₄] ∧ p ∉ line[ℝ, q₃, q₄] ∧
        ∀ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℝ²),
          line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      (T : Set ℝ²).PairwiseDisjoint (fun p =>
        ({q₁, q₂, q₃, q₄} : Finset ℝ²).biUnion (fun q =>
          (V.filter (fun x => x ∈ line[ℝ, q, p])).erase q)) →
      ε * (V.card : ℝ) ≤ D → 3 * D ≤ V.card →
      (∀ p ∈ T,
        D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
          (fun L => p ∈ L)).card ∧
        ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter
          (fun L => p ∈ L)).card < 2 * D) →
      (T.card : ℝ) < ε * V.card
  
  open OMA.R_Erdos101_erdos_101_R5

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1_H2_R1_H2_R1
