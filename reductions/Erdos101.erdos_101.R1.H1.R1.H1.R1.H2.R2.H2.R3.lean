import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H1.R1.H1.R1.H2.R2.H2.R3`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (W1 ∪ W2 ∪ W3 : Finset ℝ²).card → (linesWithPointsFor 4 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²)).ncard) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∉ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H2 := by
  intro h1 h
  intro δ
  replace h := h δ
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
  intro W1 W2 W3
  replace h := h W1 W2 W3
  intro hq3
  replace h := h hq3
  intro hq4
  replace h := h hq4
  intro hq5
  replace h := h hq5
  intro hq6
  replace h := h hq6
  intro hcap
  exact h hcap (fun h5 => h1 (W1 ∪ W2 ∪ W3 : Finset ℝ²) h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H2_R3
