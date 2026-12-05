import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2

/-!
# Rainbow incidence double-count and cubic W0-V-pair count for R2.H1.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R2.H1.R2.H2.R2.H2` into three steps:
- `H1`: exact incidence double-counts over `W0` and `W1`: `∑ p ∈ W0, deg(p) = A'.card` and
  `∑ p ∈ W1, deg(p) = A'.card`.
- `H2`: cubic `W0`-V-pair lower bound `(ρ ^ 3 / 2) * S.card ^ 3 ≤ |V_0|` for `Nat.ceil (2 / ρ) + 1 ≤ S.card`.
- `H3`: Menelaus-ratio concentration carrying these incidence double-counts and cubic V-pair bound.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Exact rainbow incidence double-counting on `W0` and `W1`. -/
def H1 : Prop :=
  ∀ W0 W1 : Finset ℝ², ∀ A' : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A', (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1) →
    (∑ p ∈ W0, (A'.filter (fun L => p ∈ L)).card) = A'.card ∧
    (∑ p ∈ W1, (A'.filter (fun L => p ∈ L)).card) = A'.card

/-- Cubic `W0`-centered V-pair lower bound `(ρ ^ 3 / 2) * |S|^3` on regularized rainbow cores. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
    ρ * S.card ≤ W0.card →
    ∀ A' : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A'.filter (fun L => p ∈ L)).card) →
      (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
        (((A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ)

/-- Menelaus-ratio concentration carrying exact incidence double-counts and cubic V-pair count. -/
def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
      ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A'.filter (fun L => p ∈ L)).card) →
        (∑ p ∈ W0, (A'.filter (fun L => p ∈ L)).card) = A'.card →
        (∑ p ∈ W1, (A'.filter (fun L => p ∈ L)).card) = A'.card →
        (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤
          (((A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)).card : ℝ) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨N2, hN2⟩ := h2 ρ hρ
  obtain ⟨k, η, hη, N3, hN3⟩ := h3 ρ hρ
  refine ⟨k, η, hη, max N2 N3, ?_⟩
  intro S hS hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c A' hAdense hArb hAdeg
  obtain ⟨hdc0, hdc1⟩ := h1 W0 W1 A' (fun L hL => ⟨(hArb L hL).2.1, (hArb L hL).2.2.1⟩)
  have hV := hN2 S W0 W1 W2 W3 ((le_max_left ..).trans hS) hW0c A' (fun L hL => (hArb L hL).1) hAdeg
  exact hN3 S ((le_max_right ..).trans hS) hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c A' hAdense hArb hAdeg hdc0 hdc1 hV

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2
