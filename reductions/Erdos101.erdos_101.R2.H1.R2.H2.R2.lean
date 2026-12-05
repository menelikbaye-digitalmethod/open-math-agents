import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2

/-!
# Minimum-degree core regularization for intrinsic affine Menelaus-ratio concentration

We reduce `Erdos101.erdos_101.R2.H1.R2.H2` by isolating four-partite rainbow minimum-degree
core regularization (`H1`): iterative pruning of low-degree vertices across all four parts
extracts subsets `W0 ⊆ V0, W1 ⊆ V1, W2 ⊆ V2, W3 ⊆ V3` and a subfamily `A' ⊆ A` retaining
at least half of the rainbow lines, with every surviving point lying on at least
`(ρ / 2) * S.card` lines of `A'` and every surviving part having linear size `(ρ / 2) * S.card`.
The second step (`H2`) asks for Menelaus-ratio concentration on the resulting regularized core.

Credit: @DPS0340
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Rainbow four-partite minimum-degree core regularization: from any dense four-partite
rainbow family of four-point lines, extract subsets of all four parts and at least half of
the lines so that every surviving point has linear degree `(ρ / 2) * S.card` and every
surviving part has linear size `(ρ / 2) * S.card`. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ →
    ∀ S : Finset ℝ², 1 ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        ∃ W0 W1 W2 W3 : Finset ℝ²,
          W0 ⊆ V0 ∧ W1 ⊆ V1 ∧ W2 ⊆ V2 ∧ W3 ⊆ V3 ∧
          (ρ / 2) * S.card ≤ W0.card ∧ (ρ / 2) * S.card ≤ W1.card ∧
          (ρ / 2) * S.card ≤ W2.card ∧ (ρ / 2) * S.card ≤ W3.card ∧
          ∃ A' ⊆ A, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ A'.card ∧
            (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
              (W0.filter (fun p => p ∈ L)).card = 1 ∧
              (W1.filter (fun p => p ∈ L)).card = 1 ∧
              (W2.filter (fun p => p ∈ L)).card = 1 ∧
              (W3.filter (fun p => p ∈ L)).card = 1) ∧
            (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, (ρ / 2) * S.card ≤ (A'.filter (fun L => p ∈ L)).card)

/-- Menelaus-ratio concentration on a regularized four-partite rainbow core where every part
has linear size and every point in all four parts has linear degree. -/
def H2 : Prop :=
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

lemma mem_sub_of_filter_card_one {W V : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hWV : W ⊆ V) (hW : (W.filter (fun p => p ∈ L)).card = 1)
    (hV : (V.filter (fun p => p ∈ L)).card = 1) {p : ℝ²} (hpV : p ∈ V) (hpL : p ∈ L) :
    p ∈ W := by
  have hsub : W.filter (fun q => q ∈ L) ⊆ V.filter (fun q => q ∈ L) :=
    Finset.filter_subset_filter _ hWV
  have heq : W.filter (fun q => q ∈ L) = V.filter (fun q => q ∈ L) :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hpW : p ∈ W.filter (fun q => q ∈ L) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨hpV, hpL⟩
  exact (Finset.mem_filter.mp hpW).1

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2.H2 := by
  intro hreg hconc ρ hρ
  obtain ⟨k, η, hη, N, hN⟩ := hconc (ρ / 2) (half_pos hρ)
  refine ⟨k, η, hη, max 1 N, ?_⟩
  intro S hS hcap V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23 A hAdense hA
  obtain ⟨W0, W1, W2, W3, hW0V, hW1V, hW2V, hW3V, hW0c, hW1c, hW2c, hW3c,
    A', hA'A, hA'dense, hA'rb, hA'deg⟩ :=
    hreg ρ hρ S (by omega) hcap V0 V1 V2 V3 hV0 hV1 hV2 hV3 h01 h02 h03 h12 h13 h23 A hAdense hA
  obtain ⟨B, hBA', hBdense, K, hKcard, hK⟩ :=
    hN S (by omega) hcap W0 W1 W2 W3
      (hW0V.trans hV0) (hW1V.trans hV1) (hW2V.trans hV2) (hW3V.trans hV3)
      (h01.mono hW0V hW1V) (h02.mono hW0V hW2V) (h03.mono hW0V hW3V)
      (h12.mono hW1V hW2V) (h13.mono hW1V hW3V) (h23.mono hW2V hW3V)
      hW0c hW1c hW2c hW3c A' hA'dense hA'rb hA'deg
  refine ⟨B, hBA'.trans hA'A, hBdense, K, hKcard, ?_⟩
  intro L1 hL1 L2 hL2 L3 hL3 x hxV y hyV z hzV w1 hw1V w2 hw2V w3 hw3V
    hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3
  have hxW : x ∈ W0 := mem_sub_of_filter_card_one hW0V (hA'rb L1 (hBA' hL1)).2.1 (hA L1 (hA'A (hBA' hL1))).2.1 hxV hx1
  have hyW : y ∈ W1 := mem_sub_of_filter_card_one hW1V (hA'rb L1 (hBA' hL1)).2.2.1 (hA L1 (hA'A (hBA' hL1))).2.2.1 hyV hy1
  have hzW : z ∈ W2 := mem_sub_of_filter_card_one hW2V (hA'rb L2 (hBA' hL2)).2.2.2.1 (hA L2 (hA'A (hBA' hL2))).2.2.2.1 hzV hz2
  have hw1W : w1 ∈ W2 := mem_sub_of_filter_card_one hW2V (hA'rb L1 (hBA' hL1)).2.2.2.1 (hA L1 (hA'A (hBA' hL1))).2.2.2.1 hw1V hw11
  have hw2W : w2 ∈ W1 := mem_sub_of_filter_card_one hW1V (hA'rb L2 (hBA' hL2)).2.2.1 (hA L2 (hA'A (hBA' hL2))).2.2.1 hw2V hw22
  have hw3W : w3 ∈ W0 := mem_sub_of_filter_card_one hW0V (hA'rb L3 (hBA' hL3)).2.1 (hA L3 (hA'A (hBA' hL3))).2.1 hw3V hw33
  exact hK L1 hL1 L2 hL2 L3 hL3 x hxW y hyW z hzW w1 hw1W w2 hw2W w3 hw3W
    hx1 hy1 hw11 hx2 hw22 hz2 hw33 hy3 hz3 t1 t2 t3 ht1 ht2 ht3

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2
