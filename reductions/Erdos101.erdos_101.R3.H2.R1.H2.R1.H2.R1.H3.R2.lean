import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R3.H2.R1.H2.R1.H2.R1.H3.R2`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2

open EuclideanGeometry
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    (G.card : ℝ) < ε * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h
  intro K
  replace h := h K
  intro ε
  replace h := h ε
  intro hq1
  replace h := h hq1
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro V B
  replace h := h V B
  intro hq2
  replace h := h hq2
  intro hq3
  replace h := h hq3
  intro hcap
  exact h hcap (fun h5 => h1 (V ∪ B : Finset ℝ²) h5 hcap)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2
