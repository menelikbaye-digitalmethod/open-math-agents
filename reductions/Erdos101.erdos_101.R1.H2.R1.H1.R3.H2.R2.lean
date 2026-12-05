import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H2.R1.H1.R3.H2.R2`)

The step concerns a planar set `S` with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality for `S` available as a premise; the glue discharges it
from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality for `S` as a premise. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
      ∀ F : MvPolynomial (Fin 2) ℝ, Irreducible F → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ε * (n : ℝ)^2 < ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
        ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
          {p : ℝ² | eval (fun i => p i) F = 0 ∧ eval (fun i => p i) P = 0}.Infinite

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2 d ε hε
  obtain ⟨N, h⟩ := h2 d ε hε
  exact ⟨N, fun n hn S hS hcap => h n hn S hS hcap (fun h5 => h1 S h5 hcap)⟩

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R2
