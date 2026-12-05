import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H2.R1.H2.R3.H2.R2.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
      (5 ≤ (U ∪ V ∪ W : Finset ℝ²).card → (linesWithPointsFor 4 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)).ncard) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        let Q := ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter (fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
          line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
          ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
            z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])
        Q.card = ∑ z ∈ W, (Q.filter (fun q =>
          z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
          z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2])).card →
        ∀ t : ℝ, (∀ p ∈ U ∪ V ∪ W, ∀ q ∈ U ∪ V ∪ W, p 0 + t * p 1 = q 0 + t * q 1 → p = q) →
        (Q.card : ℝ) ≤ η * (n : ℝ) ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2.H3 := by
  intro h1 h
  intro d
  replace h := h d
  intro η
  replace h := h η
  intro hq1
  replace h := h hq1
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro n
  replace h := h n
  intro hq2
  replace h := h hq2
  intro F G H
  replace h := h F G H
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
  intro U V W
  replace h := h U V W
  intro hq13
  replace h := h hq13
  intro hq14
  replace h := h hq14
  intro hq15
  replace h := h hq15
  intro hq16
  replace h := h hq16
  intro hcap
  exact h hcap (fun h5 => h1 (U ∪ V ∪ W : Finset ℝ²) h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R2_H3_R1
