import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H1.R2.H2.R2.H2.R2.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        (∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card) = B.card →
        (∑ p ∈ W1, (B.filter (fun L => p ∈ L)).card) = B.card →
        (∑ p ∈ W2, (B.filter (fun L => p ∈ L)).card) = B.card →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H3 := by
  intro h1 h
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
  intro S W0 W1 W2 W3
  replace h := h S W0 W1 W2 W3
  intro hq3
  replace h := h hq3
  intro hq4
  replace h := h hq4
  intro hq5
  replace h := h hq5
  intro hq6
  replace h := h hq6
  intro hq7
  replace h := h hq7
  intro hq8
  replace h := h hq8
  intro hq9
  replace h := h hq9
  intro hq10
  replace h := h hq10
  intro hq11
  replace h := h hq11
  intro hq12
  replace h := h hq12
  intro hq13
  replace h := h hq13
  intro hcap
  exact h hcap (fun h5 => h1 S h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2_H3_R1
