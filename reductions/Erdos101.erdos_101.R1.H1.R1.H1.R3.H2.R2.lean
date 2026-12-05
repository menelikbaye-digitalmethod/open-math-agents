import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3

/-!
# Three-Partite Rainbow Extraction and Iterative Minimum-Degree Core Peeling

Reduces `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H2` (bounded-degree curve capture for
twelve-anchor-disjoint three-point lines) into three stages:
1. `H1`: Three-coloring rainbow averaging on `W \ B`, extracting pairwise disjoint parts
   `W1, W2, W3 ⊆ W \ B` and `A1 ⊆ A` (`|A| ≤ 27 * |A1|`) where every line meets all three parts.
2. `H2`: Iterative minimum-degree core peeling across `(W1, W2, W3, A1)`, retaining at least
   `(ρ / 2) * |W|^2` lines while guaranteeing linear degree `≥ (ρ / 6) * |W|` at every
   surviving point of `U1 ∪ U2 ∪ U3`.
3. `H3`: Bounded-degree curve capture for the regularized three-partite twelve-anchor-disjoint
   configuration.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2

open EuclideanGeometry MvPolynomial
open scoped BigOperators Classical

/-- Three-coloring rainbow extraction: any family of three-point lines inside `U` admits three
pairwise disjoint subsets `W1, W2, W3 ⊆ U` and a subfamily `A1 ⊆ A` with `|A| ≤ 27 * |A1|`
whose lines each meet all three parts. -/
def H1 : Prop :=
  ∀ U : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, ∃ p₁ ∈ U, ∃ p₂ ∈ U, ∃ p₃ ∈ U,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) →
    ∃ W1 W2 W3 : Finset ℝ²,
      W1 ⊆ U ∧ W2 ⊆ U ∧ W3 ⊆ U ∧
      Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
      ∃ A1 ⊆ A, A.card ≤ 27 * A1.card ∧
        ∀ L ∈ A1, (W1.filter (fun p => p ∈ L)).Nonempty ∧
          (W2.filter (fun p => p ∈ L)).Nonempty ∧
          (W3.filter (fun p => p ∈ L)).Nonempty

/-- Iterative minimum-degree core peeling on a dense three-partite line family. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ W W1 W2 W3 : Finset ℝ²,
    W1 ⊆ W → W2 ⊆ W → W3 ⊆ W →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ∀ A1 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A1.card : ℝ) →
      (∀ L ∈ A1, (W1.filter (fun p => p ∈ L)).Nonempty ∧
        (W2.filter (fun p => p ∈ L)).Nonempty ∧
        (W3.filter (fun p => p ∈ L)).Nonempty) →
      ∃ U1 ⊆ W1, ∃ U2 ⊆ W2, ∃ U3 ⊆ W3, ∃ A2 ⊆ A1,
        (ρ / 2) * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) ∧
        (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
          (U2.filter (fun p => p ∈ L)).Nonempty ∧
          (U3.filter (fun p => p ∈ L)).Nonempty) ∧
        ∀ p ∈ U1 ∪ U2 ∪ U3, (ρ / 6) * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)

/-- Bounded-degree curve capture for regularized three-partite twelve-anchor-disjoint lines. -/
def H3 : Prop :=
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
    U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
    Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
    ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
      (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
        (U2.filter (fun p => p ∈ L)).Nonempty ∧
        (U3.filter (fun p => p ∈ L)).Nonempty) →
      (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
        ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
          p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
          ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
            ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
            line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
            line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
            line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.H2 := by
  intro h1 h2 h3 C η hη
  let ρ : ℝ := η / 27
  have hρ : 0 < ρ := by positivity
  obtain ⟨d, c, hc, N, hN⟩ := h3 C (ρ / 6) (by positivity)
  refine ⟨d, c, hc, N, ?_⟩
  intro W B hNW hcap hBW hBcard A hAcard hAprop
  have hA3 : ∀ L ∈ A, ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L := by
    intro L hL
    obtain ⟨_, p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L, _⟩ := hAprop L hL
    exact ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23, hLeq, hp3L⟩
  obtain ⟨W1, W2, W3, hW1, hW2, hW3, hd12, hd13, hd23, A1, hA1A, hA1card, hA1meet⟩ :=
    h1 (W \ B) A hA3
  have hA1real : ρ * (W.card : ℝ) ^ 2 ≤ (A1.card : ℝ) := by
    have h1r : (A.card : ℝ) ≤ 27 * (A1.card : ℝ) := by exact_mod_cast hA1card
    dsimp only [ρ]
    linarith
  obtain ⟨U1, hU1, U2, hU2, U3, hU3, A2, hA2A1, hA2card, hA2meet, hA2deg⟩ :=
    h2 ρ hρ W W1 W2 W3 (hW1.trans Finset.sdiff_subset) (hW2.trans Finset.sdiff_subset)
      (hW3.trans Finset.sdiff_subset) hd12 hd13 hd23 A1 hA1real hA1meet
  have hA2rho6 : (ρ / 6) * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) := by
    have hnn : (0 : ℝ) ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  exact hN W B U1 U2 U3 hNW hcap hBW hBcard
    (hU1.trans hW1) (hU2.trans hW2) (hU3.trans hW3)
    (hd12.mono hU1 hU2) (hd13.mono hU1 hU3) (hd23.mono hU2 hU3)
    A2 hA2rho6 hA2meet hA2deg (fun L hL => hAprop L (hA1A (hA2A1 hL)))

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2
