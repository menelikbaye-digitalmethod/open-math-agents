import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H1.R3.H2.R1.H2.R3.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical
open Finset
open scoped BigOperators

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
  (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
  (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
  ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
  ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
  η * S.card ≤ W'.card →
  ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
  ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
  (∀ p ∈ W', p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) →
  (∀ p ∈ W', p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
  line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
  line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
  ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
  let P1 := W'.image (fun p => line[ℝ, q1, p])
  let P2 := W'.image (fun p => line[ℝ, q2, p])
  let P3 := W'.image (fun p => line[ℝ, q3, p])
  Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
  η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
  (∀ L ∈ P1, (W'.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
  (∀ L ∈ P2, (W'.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
  (∀ L ∈ P3, (W'.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
  c * S.card ≤ (W'.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3.H3 := by
  intro h1 h
  intro hq1
  replace h := h hq1
  intro hq2
  replace h := h hq2
  intro η
  replace h := h η
  intro hq3
  replace h := h hq3
  obtain ⟨d, h⟩ := h
  refine ⟨d, ?_⟩
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  obtain ⟨hw4, h⟩ := h
  refine ⟨hw4, ?_⟩
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro S W'
  replace h := h S W'
  intro hq5
  replace h := h hq5
  intro hq6
  replace h := h hq6
  intro hcap
  exact h hcap (fun h5 => h1 S h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R3_H3_R1
