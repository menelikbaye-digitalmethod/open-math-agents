import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2

/-!
# Non-vertical line extraction for four-partite rainbow curve capture

We reduce the regularized four-partite rainbow curve-capture step
`OMA.R_Erdos101_erdos_101_R1_H1_R2.H2` by separating out vertical lines:

1. `H1` (vertical-line elimination): since distinct vertical lines partition `S` and each
   four-point line carries four points of `S`, at most `|S| / 4` lines in `B` are vertical,
   leaving a subfamily `B' ⊆ B` of density `η / 2` consisting entirely of non-vertical lines.
2. `H2` (non-vertical four-partite rainbow curve capture): any dense four-partite rainbow
   family of non-vertical four-point lines places a positive proportion of `W0` on a
   bounded-degree nonzero curve.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any dense four-partite rainbow family of four-point lines contains a positive-density
subfamily consisting solely of non-vertical lines. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ B' ⊆ B, (η / 2) * (S.card : ℝ) ^ 2 ≤ B'.card ∧
          ∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0

/-- Non-vertical four-partite rainbow curve capture: a positive-density family of non-vertical
four-point rainbow lines places a linear fraction of `W0` on a bounded-degree nonzero curve. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Reducing regularized four-partite rainbow curve capture to non-vertical rainbow families. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2.H2 := by
  intro h1 h2 η hη
  obtain ⟨N₁, hN₁⟩ := h1 η hη
  obtain ⟨d, c, hc, N₂, hN₂⟩ := h2 (η / 2) (by linarith)
  refine ⟨d, c, hc, max N₁ N₂, ?_⟩
  intro S W0 W1 W2 W3 hN h0 h1s h2s h3s hd01 hd02 hd03 hd12 hd13 hd23 hcap
    hW0 hW1 hW2 hW3 B hB hBr _hdeg
  obtain ⟨B', hB'sub, hB'card, hnonv⟩ :=
    hN₁ S W0 W1 W2 W3 ((le_max_left N₁ N₂).trans hN) h0 h1s h2s h3s
      hd01 hd02 hd03 hd12 hd13 hd23 hcap B hB hBr
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  exact hN₂ S W0 W1 W2 W3 ((le_max_right N₁ N₂).trans hN) h0 h1s h2s h3s
    hd01 hd02 hd03 hd12 hd13 hd23 hcap
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    B' hB'card (fun L hL => hBr L (hB'sub hL)) hnonv

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
