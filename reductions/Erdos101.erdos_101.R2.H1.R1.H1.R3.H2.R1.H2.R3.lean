import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1
import Mathlib

/-!
# Minimum-Degree Incidence Core Extraction on Four-Point Lines

We reduce the non-vertical sixteen-anchor-disjoint four-point-line reciprocal affine
co-weight extraction by peeling away all lines passing through low-degree points.
Iteratively deleting every line incident to a point of current degree below a linear
threshold removes at most a bounded quadratic number of lines and produces a dense
subfamily in which every point on every surviving line has linear incidence degree inside
the surviving family itself.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Iterative low-degree peeling of a finite planar line family leaves a subfamily losing
at most a quadratic fraction of lines in which every point of W lying on a surviving line
has linear incidence degree within the surviving subfamily. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (c : ℝ), 0 ≤ c →
    ∃ A' ⊆ A,
      (A.card : ℝ) - c * (W.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
      ∀ L ∈ A', ∀ p ∈ W, p ∈ L →
        c * (W.card : ℝ) ≤ ((A'.filter (fun L' => p ∈ L')).card : ℝ)

/-- Reciprocal affine co-weight extraction on a minimum-degree core of non-vertical
sixteen-anchor-disjoint four-point lines where every active point has linear incidence
degree within the line family. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
    (∀ L ∈ A, ∀ p ∈ W, p ∈ L → η * (W.card : ℝ) ≤ (A.filter (fun L' => p ∈ L')).card) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
      (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
      let Q : Finset ℝ² := {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄}
      Q ⊆ B ∧ Q.card = 16 ∧
      line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
      line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
      line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
      line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄]) →
    ∃ T : Finset (W × W × W), ExplicitDisjoint T ∧ ρ * (W.card : ℝ)^2 ≤ T.card ∧
      (T : Set (W × W × W)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ A) ∧
      ∃ u : ℝ² → ℝˣ, ∃ t : (W × W × W) → ℝ,
        (∀ e ∈ T, (e.2.2 : ℝ²) = (1 - t e) • (e.1 : ℝ²) + (t e) • (e.2.1 : ℝ²) ∧
          (u (e.2.2 : ℝ²) : ℝ) = (1 - t e) * (u (e.1 : ℝ²) : ℝ) + (t e) * (u (e.2.1 : ℝ²) : ℝ)) ∧
        (∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 →
          t e₁ * (u (e₁.2.1 : ℝ²) : ℝ) * (u (e₂.2.2 : ℝ²) : ℝ) =
            t e₂ * (u (e₂.2.1 : ℝ²) : ℝ) * (u (e₁.2.2 : ℝ²) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1.H2 := by
  intro hpeel hcore C η hη
  obtain ⟨ρ, hρ, N, hN⟩ := hcore C (η / 2) (by linarith)
  refine ⟨ρ, hρ, N, ?_⟩
  intro W B hW h5 hBW hBC A hAcard hA
  obtain ⟨A', hA'sub, hA'card, hA'deg⟩ := hpeel W A (η / 2) (by linarith)
  have hA'dense : (η / 2) * (W.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by linarith
  have hA'prop : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
      (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
      ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧ p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
      let Q : Finset ℝ² := {a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄}
      Q ⊆ B ∧ Q.card = 16 ∧
      line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
      line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
      line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
      line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄] :=
    fun L hL => hA L (hA'sub hL)
  obtain ⟨T, hTD, hTcard, hTinj, hTmem, u, t, haff, hcross⟩ :=
    hN W B hW h5 hBW hBC A' hA'dense hA'deg hA'prop
  refine ⟨T, hTD, hTcard, hTinj, ?_, u, t, haff, hcross⟩
  intro e he
  obtain ⟨h12, h13, h23, hline⟩ := hTmem e he
  exact ⟨h12, h13, h23, hA'sub hline⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R3
