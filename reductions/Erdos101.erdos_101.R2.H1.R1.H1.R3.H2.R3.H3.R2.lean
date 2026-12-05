import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3
import Mathlib

/-!
# Melchior's inequality as a premise (`Erdos101.R2.H1.R1.H1.R3.H2.R3.H3.R2`)

The step concerns a planar set with no five collinear points.

`H1` is the consequence of Melchior's inequality for such sets: with at least five points and no
five on a line, there are at most as many four-point lines as two-point (ordinary) lines. A dense
family of four-point lines therefore comes with at least as many ordinary lines.

`H2` is the step with that inequality available as a premise; the glue discharges it from `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- Melchior: with no five collinear points, four-point lines are at most as many as two-point
lines. -/
def H1 : Prop :=
  ∀ T : Finset ℝ², 5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ (linesWithPointsFor 2 (T : Set ℝ²)).ncard

/-- The step with Melchior's inequality as a premise. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  (5 ≤ W.card → (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
  (linesWithPointsFor 2 (W : Set ℝ²)).ncard) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * W.card →
  (∀ T₀ : Finset (W × W × W), (T₀ : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  η * (W.card : ℝ)^2 ≤ T₀.card → ∀ x : W, (T₀.filter (fun e => e.1 = x)).card ≤ W.card) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
  ∃ x ∈ W \ B, ∃ y ∈ W \ B, ∃ z ∈ W \ B, ∃ w ∈ W \ B,
  ({x, y, z, w} : Finset ℝ²).card = 4 ∧ x ∈ L ∧ y ∈ L ∧ z ∈ L ∧ w ∈ L ∧
  ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
  ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
  line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ x ∈ line[ℝ, a₁, b₁] ∧ x ∈ line[ℝ, c₁, d₁] ∧
  line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ y ∈ line[ℝ, a₂, b₂] ∧ y ∈ line[ℝ, c₂, d₂] ∧
  line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ z ∈ line[ℝ, a₃, b₃] ∧ z ∈ line[ℝ, c₃, d₃] ∧
  line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ w ∈ line[ℝ, a₄, b₄] ∧ w ∈ line[ℝ, c₄, d₄]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
  (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
  (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
  ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
  (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
  (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
  (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
  t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
  t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3.H3 := by
  intro h1 h
  intro C
  replace h := h C
  intro η
  replace h := h η
  intro hq1
  replace h := h hq1
  obtain ⟨ρ, h⟩ := h
  refine ⟨ρ, ?_⟩
  obtain ⟨hw2, h⟩ := h
  refine ⟨hw2, ?_⟩
  obtain ⟨N, h⟩ := h
  refine ⟨N, ?_⟩
  intro W B
  replace h := h W B
  intro hq3
  replace h := h hq3
  intro hcap
  exact h hcap (fun h5 => h1 W h5 hcap)

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3_H3_R2
