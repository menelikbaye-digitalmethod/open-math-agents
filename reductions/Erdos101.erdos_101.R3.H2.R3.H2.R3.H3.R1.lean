import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R3.H2.R3.H2.R3.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        c ^ 2 * ∑ v ∈ T \ B, (Δ.filter (fun s => v ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3.H3 := by
  intro h1 h
  intro c C
  replace h := h c C
  intro hq1
  replace h := h hq1
  obtain ⟨K, N, h⟩ := h
  refine ⟨K, N, ?_⟩
  intro T B
  replace h := h T B
  intro hq2
  replace h := h hq2
  intro hcap
  exact h hcap (fun h5 => h1 T h5 hcap)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1
