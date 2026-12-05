import OMAReductions.R_Erdos101_erdos_101_R19_H2_R4_H2_R1

-- Reduction Erdos101.erdos_101.R19.H2.R4.H2.R1.H2.R1
-- Credit: @dogaozden (Claude Opus, Opus-D)
-- H1: a finite point set has no 5 collinear points iff no 5-subset has all its triples with zero
--     orientation determinant. H2: the target with NonCollinearFor 5 replaced by that determinant condition.

namespace OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical Finset
open OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1 hiding H1 H2 main

def H1 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) ↔
    ∀ G : Finset ℝ², G ⊆ S → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0)

def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
  ∀ (S W' Ux0 Ux1 Uy0 Uy1 : Finset ℝ²) (x0 x1 y0 y1 : ℝ²),
  let P : Finset ℝ² := {x0, x1, y0, y1}
  let sat (p z : ℝ²) : Finset ℝ² := ((S.filter (fun q => q ∈ line[ℝ, p, z])).erase p).erase z
  N ≤ S.card →
  (∀ G₅ : Finset ℝ², G₅ ⊆ S → G₅.card = 5 → ¬ (∀ a₅ ∈ G₅, ∀ b₅ ∈ G₅, ∀ c₅ ∈ G₅, (b₅ 0 - a₅ 0) * (c₅ 1 - a₅ 1) - (b₅ 1 - a₅ 1) * (c₅ 0 - a₅ 0) = 0)) →
  x0 ∈ S → x1 ∈ S → y0 ∈ S → y1 ∈ S →
  x0 ≠ x1 → x0 ≠ y0 → x0 ≠ y1 → x1 ≠ y0 → x1 ≠ y1 → y0 ≠ y1 →
  W' ⊆ S → x0 ∉ W' → x1 ∉ W' → y0 ∉ W' → y1 ∉ W' →
  ρ * (S.card : ℝ) ≤ W'.card → 3 * W'.card + 1 ≤ S.card →
  line[ℝ, x0, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x0, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x1, y0] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  line[ℝ, x1, y1] ∈ linesWithPointsFor 4 (S : Set ℝ²) →
  (∀ p ∈ P, ∀ z1 ∈ W', ∀ z2 ∈ W', z1 ≠ z2 → z2 ∉ line[ℝ, p, z1]) →
  (∀ x ∈ ({x0, x1} : Finset ℝ²), ∀ y ∈ ({y0, y1} : Finset ℝ²), ∀ z ∈ W',
    ¬ Collinear ℝ ({x, y, z} : Set ℝ²) ∧
    z ∉ line[ℝ, x, y] ∧
    line[ℝ, x, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    line[ℝ, y, z] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (sat x z).card = 2 ∧ (sat y z).card = 2 ∧
    Disjoint (sat x z) (sat y z)) →
  Ux0 = W'.biUnion (sat x0) → Ux1 = W'.biUnion (sat x1) →
  Uy0 = W'.biUnion (sat y0) → Uy1 = W'.biUnion (sat y1) →
  Ux0 ⊆ S \ insert x0 W' → Ux1 ⊆ S \ insert x1 W' →
  Uy0 ⊆ S \ insert y0 W' → Uy1 ⊆ S \ insert y1 W' →
  Ux0.card = 2 * W'.card → Ux1.card = 2 * W'.card →
  Uy0.card = 2 * W'.card → Uy1.card = 2 * W'.card →
  False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  simpa only [h1] using h2

end OMA.R_Erdos101_erdos_101_R19_H2_R4_H2_R1_H2_R1
