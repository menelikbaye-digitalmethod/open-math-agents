import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2

/-!
# Non-vertical line extraction for intrinsic affine Menelaus-ratio concentration

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R2.H2` by separating out vertical lines:

1. `H1` (vertical-line elimination): since distinct vertical lines are pairwise disjoint on `S`
   and each four-point line contains four points of `S`, at most `|S| / 4` lines of `A` are
   vertical, leaving a dense subfamily `A' ⊆ A` (`|A'| ≥ (ρ / 2) |S|^2`) of non-vertical lines.
2. `H2` (non-vertical Menelaus-ratio concentration): any dense four-partite rainbow family of
   non-vertical four-point lines admits a dense subfamily `B ⊆ A'` whose intrinsic affine
   Menelaus ratios across all triangles of lines take values in a set `K : Finset ℝˣ` of
   uniformly bounded cardinality.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Vertical-line elimination for four-partite rainbow families: at most `|S| / 4` four-point
lines are vertical, leaving at least `(ρ / 2) |S|^2` non-vertical lines. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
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
        ∃ A' ⊆ A, (ρ / 2) * (S.card : ℝ) ^ 2 ≤ A'.card ∧
          ∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0

/-- Intrinsic affine Menelaus-ratio concentration for non-vertical four-partite rainbow families. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

/-- Reducing Menelaus-ratio concentration to non-vertical rainbow families. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨N₁, hN₁⟩ := h1 ρ hρ
  obtain ⟨k, η, hη, N₂, hN₂⟩ := h2 (ρ / 2) (by linarith)
  refine ⟨k, η, hη, max N₁ N₂, ?_⟩
  intro S hN hcap V0 V1 V2 V3 h0 h1s h2s h3s hd01 hd02 hd03 hd12 hd13 hd23 A hA hAr
  obtain ⟨A', hA'sub, hA'card, hnonv⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) hcap V0 V1 V2 V3 h0 h1s h2s h3s
      hd01 hd02 hd03 hd12 hd13 hd23 A hA hAr
  obtain ⟨B, hBsub, hBcard, K, hKcard, hKmen⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hN) hcap V0 V1 V2 V3 h0 h1s h2s h3s
      hd01 hd02 hd03 hd12 hd13 hd23 A' hA'card (fun L hL => hAr L (hA'sub hL)) hnonv
  exact ⟨B, hBsub.trans hA'sub, hBcard, K, hKcard, hKmen⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1
