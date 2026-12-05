import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R3.H2.R1.H2.R2.H1.R1.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (V ∪ B : Finset ℝ²).card → (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        η * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ^ 2 ≤
            (A'.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1.H3 := by
  intro h1 h
  intro K
  replace h := h K
  intro η
  replace h := h η
  intro hq1
  replace h := h hq1
  obtain ⟨d, h⟩ := h
  refine ⟨d, ?_⟩
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  obtain ⟨hw2, h⟩ := h
  refine ⟨hw2, ?_⟩
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro V B
  replace h := h V B
  intro hq3
  replace h := h hq3
  intro hq4
  replace h := h hq4
  intro hcap
  exact h hcap (fun h5 => h1 (V ∪ B : Finset ℝ²) h5 hcap)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1
