import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
import Mathlib

/-!
# Anchor-Pencil Cardinality and First-Coordinate Fiber Cap (`R3`) for `Erdos101.R2.H1.R1.H1.R3.H2`
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped BigOperators Classical

/-- Anchor-meeting four-point line cardinality bound. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card

/-- First-coordinate fiber cap and Cauchy–Schwarz cubic cherry energy on line-injective `T`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∀ (S : Finset ℝ²) (T : Finset (S × S × S)),
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      δ * (S.card : ℝ) ^ 2 ≤ T.card →
      (∀ x : S, (T.filter (fun e => e.1 = x)).card ≤ S.card) ∧
      δ ^ 2 * (S.card : ℝ) ^ 3 ≤ ∑ x : S, ((T.filter (fun e => e.1 = x)).card : ℝ) ^ 2

/-- Reciprocal co-weight extraction equipped with anchor-pencil and fiber-cap bounds. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3 C η hη
  obtain ⟨ρ, hρ, N, hN⟩ := h3 C η hη
  refine ⟨ρ, hρ, N, fun W B hWN hWnc hBW hBC A hAdense hAspec => ?_⟩
  have hfour : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun L hL => (hAspec L hL).1
  exact hN W B hWN hWnc hBW hBC A hAdense (h1 W B A hfour)
    (fun T₀ hinj hTd => (h2 η hη W T₀ hinj hTd).1) hAspec

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R3
