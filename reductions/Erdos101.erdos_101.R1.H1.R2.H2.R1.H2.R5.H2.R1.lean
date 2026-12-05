import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5

-- Reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2.R1 of step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R5.H2

/-!
# Four-Class High-Degree Core Extraction for Non-Vertical Rainbow Curve Capture

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H2` by peeling low-degree points
from all four color classes simultaneously:

1. `H1` (Four-class high-degree rainbow core extraction): iteratively deleting any point in
   `W0 ∪ W1 ∪ W2 ∪ W3` incident to fewer than `(η / 8) |S|` remaining lines of `B'` removes
   at most `|S| * (η / 8) |S| = (η / 8) |S|^2` lines, leaving subsets
   `W0' ⊆ W0`, `W1' ⊆ W1`, `W2' ⊆ W2`, `W3' ⊆ W3` and a subfamily `B'' ⊆ B'` with:
   - at least `(η / 8) |S|^2` lines in `B''`,
   - at least `(η / 8) |S|` points in each color class `Wi'`,
   - every line `L ∈ B''` meeting each `Wi'` in a unique point, and
   - every point in `W0'`, `W1'`, `W2'`, `W3'` incident to at least `(η / 8) |S|` lines of `B''`.
2. `H2` (Four-class linear-degree rainbow curve capture): the same non-vertical four-partite
   rainbow curve capture problem under the uniform linear pencil-degree lower bound on every
   point of all four color classes `W0`, `W1`, `W2`, and `W3`.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Four-class high-degree rainbow core extraction: peeling points of degree below
`(η / 8) |S|` across all four color classes retains a dense four-partite rainbow subfamily
where every point in each color class has linear pencil degree. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ S W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0' ⊆ W0, ∃ W1' ⊆ W1, ∃ W2' ⊆ W2, ∃ W3' ⊆ W3, ∃ B'' ⊆ B',
          (η / 8) * (S.card : ℝ) ≤ W0'.card ∧
          (η / 8) * (S.card : ℝ) ≤ W1'.card ∧
          (η / 8) * (S.card : ℝ) ≤ W2'.card ∧
          (η / 8) * (S.card : ℝ) ≤ W3'.card ∧
          (η / 8) * (S.card : ℝ) ^ 2 ≤ B''.card ∧
          (∀ L ∈ B'',
            (W0'.filter (fun p => p ∈ L)).card = 1 ∧
            (W1'.filter (fun p => p ∈ L)).card = 1 ∧
            (W2'.filter (fun p => p ∈ L)).card = 1 ∧
            (W3'.filter (fun p => p ∈ L)).card = 1) ∧
          (∀ p ∈ W0', (η / 8) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card) ∧
          (∀ p ∈ W1', (η / 8) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card) ∧
          (∀ p ∈ W2', (η / 8) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card) ∧
          (∀ p ∈ W3', (η / 8) * (S.card : ℝ) ≤ (B''.filter (fun L => p ∈ L)).card)

/-- Non-vertical four-partite rainbow curve capture under a uniform linear pencil-degree lower
bound on every point of all four color classes `W0`, `W1`, `W2`, `W3`. -/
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
        (∀ p ∈ W0, η * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W1, η * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W2, η * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card) →
        (∀ p ∈ W3, η * (S.card : ℝ) ≤ (B'.filter (fun L => p ∈ L)).card) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5.H2 := by
  intro hcore hcap η hη
  obtain ⟨d, c, hc, N, hN⟩ := hcap (η / 8) (by linarith)
  refine ⟨d, c, hc, N, ?_⟩
  intro S W0 W1 W2 W3 hSN h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 hnc
    _hW0 _hW1 _hW2 _hW3 B' hB' hBr hnonv _hdeg0
  obtain ⟨W0', hW0'sub, W1', hW1'sub, W2', hW2'sub, W3', hW3'sub, B'', hB''sub,
    hW0'card, hW1'card, hW2'card, hW3'card, hB''card, hB''uniq,
    hdeg0, hdeg1, hdeg2, hdeg3⟩ :=
    hcore η hη S W0 W1 W2 W3 h0 h1 h2 h3 hd01 hd02 hd03 hd12 hd13 hd23 B' hB' hBr
  obtain ⟨F, hFne, hFdeg, hFcnt⟩ :=
    hN S W0' W1' W2' W3' hSN
      (hW0'sub.trans h0) (hW1'sub.trans h1) (hW2'sub.trans h2) (hW3'sub.trans h3)
      (hd01.mono hW0'sub hW1'sub) (hd02.mono hW0'sub hW2'sub) (hd03.mono hW0'sub hW3'sub)
      (hd12.mono hW1'sub hW2'sub) (hd13.mono hW1'sub hW3'sub) (hd23.mono hW2'sub hW3'sub)
      hnc hW0'card hW1'card hW2'card hW3'card
      B'' hB''card
      (fun L hL => ⟨(hBr L (hB''sub hL)).1, hB''uniq L hL⟩)
      (fun L hL => hnonv L (hB''sub hL))
      hdeg0 hdeg1 hdeg2 hdeg3
  refine ⟨F, hFne, hFdeg, hFcnt.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW0'sub)

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R5_H2_R1
