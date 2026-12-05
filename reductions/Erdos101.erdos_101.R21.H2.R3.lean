import OMAReductions.R_Erdos101_erdos_101_R21

namespace OMA.R_Erdos101_erdos_101_R21_H2_R3

open EuclideanGeometry
open scoped Classical

-- Endpoint pairs with linearly many admissible middle points have vanishing density.
def H1 : Prop :=
  ∀ t d : ℝ, 0 < t → 0 < d → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S).filter (fun e =>
        t * (S.card : ℝ) ≤ ((S.filter (fun b =>
          e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
          line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])).card : ℝ))).card : ℝ) < d * (S.card : ℝ) ^ 2

-- Split endpoint fibers at threshold t. In a small fiber restrict the first
-- middle point, and in a large fiber bound all three choices by the set size.
def H2 : Prop :=
  ∀ (S : Finset ℝ²) (t d : ℝ), 0 < t → 0 < d →
    (((S ×ˢ S).filter (fun e =>
        t * (S.card : ℝ) ≤ ((S.filter (fun b =>
          e.1 ≠ e.2 ∧ e.1 ≠ b ∧ b ≠ e.2 ∧
          line[ℝ, e.1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, b, e.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, e.1, b] ≠ line[ℝ, b, e.2])).card : ℝ))).card : ℝ) ≤ d * (S.card : ℝ) ^ 2 →
    (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) ≤ (t + d) * (S.card : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R21.H2 := by
  intro sparse count c hc
  have hp : 0 < c / 3 := by linarith
  obtain ⟨N, hN⟩ := sparse (c / 3) (c / 3) hp hp
  refine ⟨max N 1, ?_⟩
  intro S hS hcap
  have hn := (le_max_left N 1).trans hS
  have hs : 0 < S.card := (le_max_right N 1).trans hS
  exact (count S _ _ hp hp (hN S hn hcap).le).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end OMA.R_Erdos101_erdos_101_R21_H2_R3
