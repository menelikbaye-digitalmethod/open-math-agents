import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2

/-!
# Multi-part incidence double-count and cubic W1-V-pair count for R1.H1.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R1.H1.R2.H2.R2.H2` into three steps:
- `H1`: exact incidence double-counts on `W0`, `W1`, and `W2`.
- `H2`: cubic `W1`-V-pair lower bound `(η ^ 3 / 2) * |S|^3 ≤ |V_1|`.
- `H3`: bounded-degree curve capture carrying these multi-part incidence invariants.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Exact rainbow incidence double-counting on `W0`, `W1`, and `W2`. -/
def H1 : Prop :=
  ∀ W0 W1 W2 : Finset ℝ², ∀ B : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ B, (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧ (W2.filter (fun p => p ∈ L)).card = 1) →
    (∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card) = B.card ∧
    (∑ p ∈ W1, (B.filter (fun L => p ∈ L)).card) = B.card ∧
    (∑ p ∈ W2, (B.filter (fun L => p ∈ L)).card) = B.card

/-- Cubic `W1`-centered V-pair lower bound `(η ^ 3 / 2) * |S|^3`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
    η * S.card ≤ W1.card →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
      (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
        (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ)

/-- Bounded-degree curve capture carrying the `W0/W1/W2` double-counts and cubic `W1`-V-pair bound. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B.filter (fun L => p ∈ L)).card) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        (∑ p ∈ W0, (B.filter (fun L => p ∈ L)).card) = B.card →
        (∑ p ∈ W1, (B.filter (fun L => p ∈ L)).card) = B.card →
        (∑ p ∈ W2, (B.filter (fun L => p ∈ L)).card) = B.card →
        (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨N2, hN2⟩ := h2 η hη
  obtain ⟨d, c, hc, N3, hN3⟩ := h3 η hη
  refine ⟨d, c, hc, max N2 N3, ?_⟩
  intro S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0
  obtain ⟨hdc0, hdc1, hdc2⟩ := h1 W0 W1 W2 B (fun L hL => ⟨(hBrb L hL).2.1, (hBrb L hL).2.2.1, (hBrb L hL).2.2.2.1⟩)
  have hV1 := hN2 S W0 W1 W2 W3 ((le_max_left ..).trans hS) hW1c B (fun L hL => (hBrb L hL).1) hBdeg
  exact hN3 S W0 W1 W2 W3 ((le_max_right ..).trans hS) hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0 hdc0 hdc1 hdc2 hV1

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
