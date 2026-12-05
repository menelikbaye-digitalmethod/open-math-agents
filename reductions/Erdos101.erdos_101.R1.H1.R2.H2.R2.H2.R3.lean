import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2

/-!
# Four-partite density cap and heavy W0-center extraction for R1.H1.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R1.H1.R2.H2.R2.H2` into three steps:
- `H1`: disjoint four-partite budget `W0.card + W1.card + W2.card + W3.card ≤ S.card` and `4 * η ≤ 1`.
- `H2`: averaging the cubic `W0`-V-pair count over `W0` extracts a heavy vertex `p₀ ∈ W0` with
  `(η ^ 3 / 2) * |S|^2 ≤ |V(p₀)|`.
- `H3`: bounded-degree curve capture carrying `4 * η ≤ 1` and the heavy center `p₀ ∈ W0`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Four-partite disjoint cardinality budget and density cap `4 * η ≤ 1`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W0 W1 W2 W3 : Finset ℝ², 1 ≤ S.card →
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    η * S.card ≤ W0.card → η * S.card ≤ W1.card →
    η * S.card ≤ W2.card → η * S.card ≤ W3.card →
    W0.card + W1.card + W2.card + W3.card ≤ S.card ∧ 4 * η ≤ 1

/-- Averaging the cubic `W0`-V-pair count extracts a heavy center `p₀ ∈ W0` with quadratic
V-pair count `(η ^ 3 / 2) * |S|^2`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ S W0 : Finset ℝ², 1 ≤ S.card → W0 ⊆ S →
    ∀ B : Finset (AffineSubspace ℝ ℝ²),
      (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
        (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
      ∃ p₀ ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 ≤
        (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ p₀ ∈ P.1 ∧ p₀ ∈ P.2)).card : ℝ)

/-- Bounded-degree curve capture carrying `4 * η ≤ 1` and a heavy `W0` V-pair center `p₀`. -/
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
        4 * η ≤ 1 →
        (∃ p₀ ∈ W0, (η ^ 3 / 2) * (S.card : ℝ) ^ 2 ≤
          (((B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ p₀ ∈ P.1 ∧ p₀ ∈ P.2)).card : ℝ)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨d, c, hc, N, hN⟩ := h3 η hη
  refine ⟨d, c, hc, max 1 N, ?_⟩
  intro S W0 W1 W2 W3 hS hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0
  obtain ⟨_, h4η⟩ := h1 η hη S W0 W1 W2 W3 (by omega) hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c
  have hp0 := h2 η hη S W0 (by omega) hW0 B hV0
  exact hN S W0 W1 W2 W3 ((le_max_right ..).trans hS) hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23 hnc
    hW0c hW1c hW2c hW3c B hBdense hBrb hBdeg t ht hV0 h4η hp0

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R3
