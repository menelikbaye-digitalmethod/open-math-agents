import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R1.H1.R1.H1.R2.H2.R2.H3.R2`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical
open Finset

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    12 * A.card ≤ S.card * S.card - S.card) →
  (∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1)) →
  ∀ s C : ℕ, 0 < s → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
  NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) → B.card ^ 2 ≤ C * n →
  ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
  (G : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G.card →
  (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
  ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
  a ≠ b ∧ c' ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c',e] ∧
  p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c',e]) →
  (∀ L ∈ G, 3 ≤ (V.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ G, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
  (∀ p ∈ T, p ∈ L → p ∉ B) ∧
  (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
  ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ,a,b]) ∧
  ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
  ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i,j)) →
  ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
  c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2.H3 := by
  intro h1 h
  intro hq1
  replace h := h hq1
  intro hq2
  replace h := h hq2
  intro s C
  replace h := h s C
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
  intro n
  replace h := h n
  intro hq5
  replace h := h hq5
  intro T V B
  replace h := h T V B
  intro hq6
  replace h := h hq6
  intro hq7
  replace h := h hq7
  intro hq8
  replace h := h hq8
  intro hcap
  exact h hcap (fun h5 => h1 T h5 hcap)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R2_H3_R2
