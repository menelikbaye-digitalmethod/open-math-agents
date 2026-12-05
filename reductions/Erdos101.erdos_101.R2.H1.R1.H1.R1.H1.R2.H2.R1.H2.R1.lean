import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ (T : Finset (S × S × S)) (g : S × S → ℝˣ) (b : (S × S × S) → ℝˣ),
    ExplicitDisjoint T →
    (T : Set (S × S × S)).InjOn (fun e ↦ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)]) →
    (∀ e∈T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    (∃ c : ℝ² → Fin 3, ∀ e∈T, c e.1=0 ∧ c e.2.1=1 ∧ c e.2.2=2) →
    (∀ e∈T, (g (e.1,e.2.2) : ℝ)+(b e : ℝ)=1 ∧
      (e.2.2 : ℝ²)=(g (e.1,e.2.2) : ℝ) • (e.1 : ℝ²)+(b e : ℝ) • (e.2.1 : ℝ²)) →
    μ*(S.card : ℝ)^2 ≤ T.card →
    let E := T.image (fun e ↦ (e.1,e.2.2))
    let B := (E ×ˢ E).filter (fun p ↦ p.1.1 ≠ p.2.1 ∧ p.1.2 ≠ p.2.2 ∧
      (p.1.1,p.2.2)∈E ∧ (p.2.1,p.1.2)∈E)
    let d := fun p : (S × S) × (S × S) ↦ g p.1*g p.2/(g (p.1.1,p.2.2)*g (p.2.1,p.1.2))
    η*(B.card : ℝ)^2 ≤ (((B ×ˢ B).filter (fun p ↦ d p.1=d p.2)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h
  intro μ
  replace h := h μ
  intro hq1
  replace h := h hq1
  obtain ⟨η, h⟩ := h
  refine ⟨η, ?_⟩
  obtain ⟨hw2, h⟩ := h
  refine ⟨hw2, ?_⟩
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro S
  replace h := h S
  intro hq3
  replace h := h hq3
  intro hcap
  exact h hcap (fun h5 => h1 S h5 hcap)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1
