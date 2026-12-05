import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R1.H1.R2.H2.R2.H3.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ S1 S2 S3 : Finset ℝ²,
      S1 ⊆ S ∧ S2 ⊆ S ∧ S3 ⊆ S ∧
      Disjoint S1 S2 ∧ Disjoint S1 S3 ∧ Disjoint S2 S3 →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T, (e.1 : ℝ²) ∈ S1 ∧ (e.2.1 : ℝ²) ∈ S2 ∧ (e.2.2 : ℝ²) ∈ S3 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) →
      ρ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        ρ * S.card ≤ (T.filter (fun e => e.2.1 = y₀)).card ∧
        ((T.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T.filter (fun e => e.2.1 = y₀)).card) →
    ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
      ∃ h s : ℝ² → ℝˣ, (∀ x ∈ S, s x ≠ 1) ∧
        ∀ e ∈ U, ∀ t : ℝ,
          (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
          (h e.2.2 : ℝ) = (1 - (s e.1 : ℝ)) * (h e.1 : ℝ) + (s e.1 : ℝ) * (h e.2.1 : ℝ) ∧
          t * (h e.2.2 : ℝ) = (s e.1 : ℝ) * (h e.2.1 : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2.H3 := by
  intro h1 h
  intro ρ
  replace h := h ρ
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

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1
