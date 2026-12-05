import OMAReductions.R_Erdos101_erdos_101_R18

namespace OMA.R_Erdos101_erdos_101_R18_H2_R3

open EuclideanGeometry
open scoped Classical

-- At any fixed positive degree threshold, the exceptional vertices have vanishing density.
def H1 : Prop :=
  ∀ t e : ℝ, 0 < t → 0 < e → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    ((S.filter (fun b =>
      t * (S.card : ℝ) ≤ ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) < e * S.card

-- Count by the second vertex, allowing unrestricted choices for the last two points.
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → ∀ S : Finset ℝ²,
    (((S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, b, c', d) := q
      a ≠ b ∧ b ≠ c' ∧ c' ≠ d ∧
      line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, c', d] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b] ≠ line[ℝ, b, c'] ∧
      line[ℝ, b, c'] ≠ line[ℝ, c', d])).card : ℝ) ≤
      t * (S.card : ℝ) ^ 4 + ((S.filter (fun b =>
      t * (S.card : ℝ) ≤ ((S.filter (fun a => a ≠ b ∧
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ))).card : ℝ) * (S.card : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R18.H2 := by
  intro sparse count c hc
  have ht : 0 < c / 2 := half_pos hc
  obtain ⟨N, hN⟩ := sparse (c / 2) (c / 2) ht ht
  refine ⟨max N 1, ?_⟩
  intro S hS hcap
  have hpos : 0 < S.card := (le_max_right N 1).trans hS
  have hp : 0 < (S.card : ℝ) ^ 3 := by positivity
  have h := mul_lt_mul_of_pos_right (hN S ((le_max_left N 1).trans hS) hcap) hp
  apply lt_of_le_of_lt (count (c / 2) ht S)
  linarith only [h, show c / 2 * (S.card : ℝ) * (S.card : ℝ) ^ 3 =
    c / 2 * (S.card : ℝ) ^ 4 by ring]

end OMA.R_Erdos101_erdos_101_R18_H2_R3
