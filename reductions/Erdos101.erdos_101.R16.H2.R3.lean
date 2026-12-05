import OMAReductions.R_Erdos101_erdos_101_R16

namespace OMA.R_Erdos101_erdos_101_R16_H2_R3

open EuclideanGeometry
open scoped Classical

-- Separate centers by how many first leaves they admit.
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (t : ℝ), 0 ≤ t →
    ((S.filter (fun b =>
      t * (S.card : ℝ) < ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) ≤ t * S.card →
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b])).card : ℝ) ≤ (2 * t) * (S.card : ℝ) ^ 4

-- Geometric core: centers with a positive density of rich neighbors are sparse.
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ((S.filter (fun b =>
      t * (S.card : ℝ) < ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) ≤ t * S.card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R16.H2 := by
  intro count sparse c hc
  obtain ⟨N, hN⟩ := sparse (c / 3) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro S hS cap
  have hpos : 0 < S.card := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hS)
  apply (count S (c / 3) (by positivity) (hN S ((le_max_left N 1).trans hS) cap)).trans_lt
  apply mul_lt_mul_of_pos_right (by linarith) (by positivity)

end OMA.R_Erdos101_erdos_101_R16_H2_R3
