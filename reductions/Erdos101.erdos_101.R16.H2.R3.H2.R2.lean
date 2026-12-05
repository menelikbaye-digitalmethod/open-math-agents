import OMAReductions.R_Erdos101_erdos_101_R16_H2_R3

namespace OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical

-- The rich-edge graph is a union of edge-disjoint copies of K4.
-- Positive edge density therefore requires quadratically many edge deletions
-- to destroy its triangles. Triangle removal gives cubically many triangles,
-- whereas triangles lying on a single rich line contribute only quadratically.
def H1 : Prop :=
  ∀ t : ℝ, 0 < t → ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    t * S.card < ((S.filter (fun b =>
      t * (S.card : ℝ) < ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) →
    d * (S.card : ℝ) ^ 3 ≤
    (((S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ)

-- Geometric core: triangles supported by three different rich lines are sparse.
def H2 : Prop :=
  ∀ d : ℝ, 0 < d → ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² =>
      let (a, b, c) := q
      a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c, a] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) < d * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16_H2_R3.H2 := by
  intro many few t ht
  obtain ⟨d, hd, N, lower⟩ := many t ht
  obtain ⟨M, upper⟩ := few d hd
  refine ⟨max N M, ?_⟩
  intro S hS cap
  apply le_of_not_gt
  intro dense
  exact (upper S ((le_max_right N M).trans hS) cap).not_ge
    (lower S ((le_max_left N M).trans hS) cap dense)

end OMA.R_Erdos101_erdos_101_R16_H2_R3_H2_R2
