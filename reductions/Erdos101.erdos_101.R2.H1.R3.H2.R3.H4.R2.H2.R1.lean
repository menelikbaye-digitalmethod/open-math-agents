import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R3.H2.R3.H4.R2.H2.R1`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1

open Finset
open scoped Classical
open SimpleGraph.TripartiteFromTriangles
open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ η₀ ρ : ℝ, 0 < η₀ → 0 < ρ → ∃ C : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      (5 ≤ S.card → (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (S : Set ℝ²)).ncard) →
    ∀ T₀ : Finset (S × S × S), ExplicitDisjoint T₀ → η₀ * (S.card : ℝ) ^ 2 ≤ T₀.card →
      (T₀ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∀ e ∈ T₀, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ a b d : S → S → ℝˣ,
      (∀ e ∈ T₀, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
        (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
        d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2) →
      (∀ e ∈ T₀,
        (1 : ℝ) + (d e.1 e.2.1 : ℝ) ≠ 0 ∧
        (a e.1 e.2.2 : ℝ) * (1 + (d e.1 e.2.1 : ℝ)) = 1 ∧
        (e.2.2 : ℝ²) - (e.1 : ℝ²) = (b e.2.1 e.2.2 : ℝ) • ((e.2.1 : ℝ²) - (e.1 : ℝ²))) →
      (∀ x : S, (T₀.filter (fun e => e.1 = x)).card ≤ S.card) →
      η₀ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T₀.filter (fun e => e.1 = x)).card : ℝ) ^ 2 →
      (∃ y₀ : S,
        η₀ * S.card ≤ (T₀.filter (fun e => e.2.1 = y₀)).card ∧
        ((T₀.filter (fun e => e.2.1 = y₀)).image (fun e => e.1)).card =
          (T₀.filter (fun e => e.2.1 = y₀)).card) →
    ∀ W ⊆ T₀, ρ*(S.card : ℝ)^2 ≤ W.card →
    let seen (W : Finset (S × S × S)) (p : S × S × S) :=
      (∃ z, (p.1,p.2.1,z) ∈ W) ∧ (∃ y, (p.1,y,p.2.2) ∈ W) ∧ (∃ x, (x,p.2.1,p.2.2) ∈ W)
    let gain (p : S × S × S) := a p.1 p.2.2 * d p.1 p.2.1 / b p.2.1 p.2.2
    let count (W : Finset (S × S × S)) (v : ℝˣ) :=
      ((univ : Finset (S × S × S)).filter fun p => seen W p ∧ gain p = v).card
    ∃ U ⊆ W, η * (S.card : ℝ)^2 ≤ U.card ∧ ∃ B : Finset (S × S × S),
      B.card ≤ C*U.card ∧ ∀ p, seen U p → count W (gain p) ≤ W.card → p ∈ B

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2.H2 := by
  intro h1 h
  intro η₀ ρ
  replace h := h η₀ ρ
  intro hq1
  replace h := h hq1
  intro hq2
  replace h := h hq2
  obtain ⟨C, h⟩ := h
  refine ⟨C, ?_⟩
  obtain ⟨η, h⟩ := h
  refine ⟨η, ?_⟩
  obtain ⟨hw3, h⟩ := h
  refine ⟨hw3, ?_⟩
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro S
  replace h := h S
  intro hq4
  replace h := h hq4
  intro hcap
  exact h hcap (fun h5 => h1 S h5 hcap)

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R3_H4_R2_H2_R1
