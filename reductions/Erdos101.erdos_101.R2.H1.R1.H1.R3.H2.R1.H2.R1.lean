import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles Finset
open scoped Classical

def H1 : Prop :=
  ∀ W B : Finset ℝ², B ⊆ W → (W \ B).card + B.card = W.card

def H2 : Prop :=
  ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∀ L ∈ A, (S.filter (fun p => p ∈ L)).card = 4

def H3 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ →
      ((S.filter (fun p => p ∈ L₁)) ∩ (S.filter (fun p => p ∈ L₂))).card ≤ 1

def H4 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
  ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
  (W \ B).card + B.card = W.card →
  (∀ L ∈ A, (W.filter (fun p => p ∈ L)).card = 4) →
  (∀ L₁ ∈ A, ∀ L₂ ∈ A, L₁ ≠ L₂ → ((W.filter (fun p => p ∈ L₁)) ∩ (W.filter (fun p => p ∈ L₂))).card ≤ 1) →
  (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
    (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
        line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
  ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
    (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
    (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
    ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
      (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
        (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
      (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
        t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) = t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4 C η hη
  obtain ⟨ρ, hρ, N, hN⟩ := h4 C η hη
  refine ⟨ρ, hρ, N, fun W B hWN h5 hBW hBcard A hAcard hA => ?_⟩
  have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) := fun L hL => (hA L hL).1
  exact hN W B hWN h5 hBW hBcard A hAcard (h1 W B hBW) (h2 W h5 A hA4) (h3 W A hA4) hA

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1
