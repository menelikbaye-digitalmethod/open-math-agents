import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R3.H2.R3.H2.R3.H3.R3.H2.R2`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R2

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∃ r : ℕ, 5 ≤ r ∧ ∀ b : ℕ, 0 < b → ∃ N : ℕ, ∀ T : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
    ∃ Bad : Finset (Finset ℝ²), b * Bad.card < T.card ^ r ∧
      ∀ R ∈ T.powersetCard r, R ∉ Bad → ∀ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun z : ℝ² => line[ℝ,v,z]) (X : Set ℝ²)) →
        ∀ F ⊆ X.powersetCard 2,
          (∀ e ∈ F, (∀ v ∈ R, ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
            (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X) →
          b * F.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3.H2 := by
  intro h1 h
  obtain ⟨r, h⟩ := h
  refine ⟨r, ?_⟩
  obtain ⟨hw1, h⟩ := h
  refine ⟨hw1, ?_⟩
  intro b
  replace h := h b
  intro hq2
  replace h := h hq2
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro T
  replace h := h T
  intro hq3
  replace h := h hq3
  intro hcap
  exact h hcap (fun h5 => h1 T h5 hcap)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R2
