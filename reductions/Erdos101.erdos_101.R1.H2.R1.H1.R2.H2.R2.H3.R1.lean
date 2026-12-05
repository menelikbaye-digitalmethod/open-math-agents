import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H2.R1.H1.R2.H2.R2.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  let QNV : Finset ℝ² → ℝ² × ℝ² → ℝ² × ℝ² → Prop := fun T u v =>
    (∃ z ∈ T, u.1 ≠ v.1 ∧ u.2 ≠ v.2 ∧ z ≠ u.1 ∧ z ≠ v.1 ∧ z ≠ u.2 ∧ z ≠ v.2 ∧
      line[ℝ, u.1, v.1] ≠ line[ℝ, u.2, v.2] ∧
      z ∈ line[ℝ, u.1, v.1] ∧ z ∈ line[ℝ, u.2, v.2]) ∧ u.1 0 ≠ v.1 0 ∧ u.2 0 ≠ v.2 0
  ∀ d M : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ Good' : Finset (ℝ² × ℝ²), Good' ⊆ S ×ˢ S →
          (∀ v ∈ Good',
            (Good'.filter (fun v' =>
              M < ((S ×ˢ S).filter (fun u => QNV S u v ∧ QNV S u v')).card)).card ≤ M) →
          c * (n : ℝ) ^ 2 ≤ (Good'.card : ℝ) →
          (∀ v ∈ Good', c * (n : ℝ) ≤ (((S ×ˢ S).filter (fun u => QNV S u v)).card : ℝ)) →
          False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2.H3 := by
  intro h1 h
  intro d M
  replace h := h d M
  intro c
  replace h := h c
  intro hq1
  replace h := h hq1
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro n
  replace h := h n
  intro hq2
  replace h := h hq2
  intro S
  replace h := h S
  intro hq3
  replace h := h hq3
  intro hcap
  exact h hcap (fun h5 => h1 S h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H2_R2_H3_R1
