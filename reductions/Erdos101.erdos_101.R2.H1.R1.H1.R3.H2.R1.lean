import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3
import Mathlib

/-!
# Vertical Four-Point Line Elimination on Anchor-Disjoint Families

We reduce `Erdos101.erdos_101.R2.H1.R1.H1.R3.H2` by discarding vertical four-point lines
before extracting the dense line-injective collinear-triple family and reciprocal affine
co-weight. Distinct vertical four-point lines partition at most `|W| / 4` lines of `A`,
which is asymptotically negligible compared to `η * |W|^2`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- Distinct vertical four-point lines of a finite planar set `W` are pairwise disjoint,
so there are at most `|W| / 4` of them. -/
def H1 : Prop :=
  ∀ (W : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ W.card

/-- Reciprocal affine co-weight extraction restricted to non-vertical sixteen-anchor-disjoint
four-point lines. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ,
    ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
          (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
          ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
            ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
            p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
            ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
              ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3.H2 := by
  intro h1 h2 C η hη
  obtain ⟨ρ, hρ, N₀, hN₀⟩ := h2 C (η / 2) (by linarith)
  refine ⟨ρ, hρ, max N₀ (Nat.ceil (1 / (2 * η)) + 1), ?_⟩
  intro W B hW h5 hBW hBC A hAcard hA
  let Av := A.filter (fun L => ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Anv := A.filter (fun L => ¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  have hAsub : A ⊆ Av ∪ Anv := by
    intro L hL
    by_cases hv : ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hv⟩)
  have hsplit : A.card ≤ Av.card + Anv.card :=
    (Finset.card_le_card hAsub).trans (Finset.card_union_le Av Anv)
  have hvert : 4 * Av.card ≤ W.card := h1 W A (fun L hL => (hA L hL).1)
  have hAvR : (4 : ℝ) * (Av.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hvert
  have hspR : (A.card : ℝ) ≤ (Av.card : ℝ) + (Anv.card : ℝ) := by exact_mod_cast hsplit
  have hN1 : Nat.ceil (1 / (2 * η)) + 1 ≤ W.card := le_trans (le_max_right N₀ _) hW
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by
    have : (1 : ℕ) ≤ W.card := by omega
    exact_mod_cast this
  have hceil : 1 / (2 * η) ≤ (W.card : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : Nat.ceil (1 / (2 * η)) ≤ W.card))
  have h1le : 1 ≤ 2 * η * (W.card : ℝ) := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * η)).mp hceil
    linarith
  have hW4 : (W.card : ℝ) / 4 ≤ (η / 2) * (W.card : ℝ) ^ 2 := by nlinarith
  have hAnv_card : (η / 2) * (W.card : ℝ) ^ 2 ≤ (Anv.card : ℝ) := by linarith
  have hAnv : ∀ L ∈ Anv, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ (∀ q ∈ B, q ∉ L) ∧
      (¬ ∃ p ∈ W, ∃ q ∈ W, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0) ∧
      ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B, ∃ p₄ ∈ W \ B,
        ({p₁, p₂, p₃, p₄} : Finset ℝ²).card = 4 ∧
        p₁ ∈ L ∧ p₂ ∈ L ∧ p₃ ∈ L ∧ p₄ ∈ L ∧
        ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ a₄ b₄ c₄ d₄ : ℝ²,
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²) ⊆ B ∧
          ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} : Finset ℝ²).card = 16 ∧
          line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
          line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
          line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃] ∧
          line[ℝ, a₄, b₄] ≠ line[ℝ, c₄, d₄] ∧ p₄ ∈ line[ℝ, a₄, b₄] ∧ p₄ ∈ line[ℝ, c₄, d₄] := by
    intro L hL
    obtain ⟨hLA, hLnv⟩ := Finset.mem_filter.mp hL
    obtain ⟨h4, hB, hrest⟩ := hA L hLA
    exact ⟨h4, hB, hLnv, hrest⟩
  obtain ⟨T, hTD, hTcard, hTinj, hTmem, u, t, haff, hcross⟩ :=
    hN₀ W B (le_trans (le_max_left N₀ _) hW) h5 hBW hBC Anv hAnv_card hAnv
  refine ⟨T, hTD, hTcard, hTinj, ?_, u, t, haff, hcross⟩
  intro e he
  obtain ⟨h12, h13, h23, hline⟩ := hTmem e he
  exact ⟨h12, h13, h23, (Finset.mem_filter.mp hline).1⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1
