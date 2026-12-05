import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3

/-!
# Vertical-edge triangle elimination for anchor-disjoint four-point triangles

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R3.H2` by separating triangles that contain a
vertical four-point edge from triangles whose three edges are all non-vertical:

1. `H1` (vertical-edge triangle bound): distinct vertical four-point lines of `T` are pairwise
   disjoint on `T` and each carries four points of `T`, so at most `|T| / 4` vertical four-point
   lines exist, yielding at most `4 * |T|^2` triangles in `T.powersetCard 3` with a vertical
   four-point edge.
2. `H2` (non-vertical triangle sparsity): under the exact anchor-disjoint four-point hypotheses,
   the triangles whose three edges are all non-vertical satisfy `c * |S_nonvert| < |T|^3`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Triangles in `T.powersetCard 3` containing a vertical four-point edge have cardinality
at most `4 * T.card ^ 2`. -/
def H1 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

/-- Sparsity of anchor-disjoint four-point triangles whose three edges are all non-vertical. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        c * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card <
          T.card ^ 3

/-- Combining the quadratic vertical-edge triangle bound (`H1`) with non-vertical triangle
sparsity (`H2`) proves `OMA.R_Erdos101_erdos_101_R3_H2_R3.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3.H2 := by
  intro h1 h2 c C hc
  obtain ⟨K, N₂, hN₂⟩ := h2 (2 * c) C (by omega)
  refine ⟨K, max N₂ (8 * c + 1), ?_⟩
  intro T B hN hcap hBT hBC hlines W hW
  have hnonv := hN₂ T B ((le_max_left N₂ (8 * c + 1)).trans hN) hcap hBT hBC hlines W hW
  have hvert := h1 T
  let S := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let Sv := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let Snv := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  have hsub : S ⊆ Sv ∪ Snv := by
    intro s hs
    obtain ⟨hs3, hnc, hall⟩ := Finset.mem_filter.mp hs
    by_cases hv : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0
    · obtain ⟨x, hx, y, hy, hxy, h0⟩ := hv
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, h0, (hall x hx y hy hxy).1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs3, hnc, ?_, hall⟩)
      intro x hx y hy hxy h0
      exact hv ⟨x, hx, y, hy, hxy, h0⟩
  have hcard : S.card ≤ Sv.card + Snv.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Sv Snv)
  have hT_ge : 8 * c + 1 ≤ T.card := (le_max_right N₂ (8 * c + 1)).trans hN
  have hTpos : 0 < T.card := by omega
  have hvert_lt : 2 * c * Sv.card < T.card ^ 3 := by
    calc 2 * c * Sv.card ≤ 2 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hvert
      _ = (8 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  have h2 : 2 * c * S.card < 2 * T.card ^ 3 := by
    have : 2 * c * S.card ≤ 2 * c * Sv.card + 2 * c * Snv.card := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcard
    change 2 * c * Snv.card < T.card ^ 3 at hnonv
    omega
  change c * S.card < T.card ^ 3
  have h2' : 2 * (c * S.card) < 2 * T.card ^ 3 := by
    rw [← Nat.mul_assoc]; exact h2
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1
