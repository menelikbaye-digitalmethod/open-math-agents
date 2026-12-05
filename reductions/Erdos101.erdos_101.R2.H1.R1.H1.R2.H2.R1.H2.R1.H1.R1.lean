import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R1.H1.R2.H2.R1.H2.R1.H1.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ)^2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0) →
      ∀ other : Bool,
        let i := fun e : S × S × S => (e.1 : ℝ²)
        let j := fun e : S × S × S => if other then (e.2.1 : ℝ²) else (e.2.2 : ℝ²)
        ∃ G : ℝ² → ℝ² → ℝ,
          (∀ p q, G p q ≠ 0 → ∃ e ∈ T, i e = p ∧ j e = q) ∧
          (∀ e ∈ T, ∀ t : ℝ, (e.2.2 : ℝ²) = (1-t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
            G (i e) (j e) = if other then t / (1-t) else 1-t) ∧
          δ * (S.card : ℝ)^4 ≤ ∑ a ∈ S ×ˢ S,
            ((T.filter fun e => G a.1 a.2 ≠ 0 ∧ G (i e) a.2 ≠ 0 ∧ G a.1 (j e) ≠ 0 ∧
              G (i e) (j e) * G a.1 a.2 = G (i e) a.2 * G a.1 (j e)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h
  intro ρ
  replace h := h ρ
  intro hq1
  replace h := h hq1
  obtain ⟨δ, h⟩ := h
  refine ⟨δ, ?_⟩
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

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
