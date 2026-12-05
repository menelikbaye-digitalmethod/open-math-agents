import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2

/-!
# General-position non-vertical shear and four-partite density cap for R2.H1.R2.H2.R2.H2

We reduce `Erdos101.erdos_101.R2.H1.R2.H2.R2.H2` into three steps:
- `H1`: existence of a horizontal shear `p ↦ p 0 + t * p 1` strictly injective on `S`.
- `H2`: disjoint four-partite cardinality budget `W0.card + W1.card + W2.card + W3.card ≤ S.card`,
  forcing `4 * ρ ≤ 1` whenever `1 ≤ S.card`.
- `H3`: Menelaus-ratio concentration carrying the non-vertical shear `t` and `4 * ρ ≤ 1`.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Existence of a horizontal shear `p ↦ p 0 + t * p 1` strictly injective on any finite `S ⊆ ℝ²`. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1

/-- Disjoint four-partite cardinality budget `W0 + W1 + W2 + W3 ≤ S` and density cap `4 * ρ ≤ 1`. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ S W0 W1 W2 W3 : Finset ℝ², 1 ≤ S.card →
    W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
    Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
    Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
    ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
    W0.card + W1.card + W2.card + W3.card ≤ S.card ∧ 4 * ρ ≤ 1

/-- Menelaus-ratio concentration carrying the injective shear parameter `t` and `4 * ρ ≤ 1`. -/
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
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        W0.card + W1.card + W2.card + W3.card ≤ S.card → 4 * ρ ≤ 1 →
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
  obtain ⟨k, η, hη, N, hN⟩ := h3 ρ hρ
  refine ⟨k, η, hη, max 1 N, ?_⟩
  intro S hS hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c A' hAdense hArb hAdeg
  obtain ⟨t, ht⟩ := h1 S
  obtain ⟨hsum, h4ρ⟩ := h2 ρ hρ S W0 W1 W2 W3 (by omega) hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c
  exact hN S ((le_max_right ..).trans hS) hcap W0 W1 W2 W3 hW0 hW1 hW2 hW3 h01 h02 h03 h12 h13 h23
    hW0c hW1c hW2c hW3c A' hAdense hArb hAdeg t ht hsum h4ρ

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R3
