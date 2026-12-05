import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2
import Mathlib

/-!
# Vertical and Horizontal Edge Triangle Elimination for Clash-Free Four-Point Triangles
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Triangles in `T.powersetCard 3` containing a vertical four-point edge have cardinality `≤ 4 * T.card ^ 2`. -/
def H1 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

/-- Triangles in `T.powersetCard 3` containing a horizontal four-point edge have cardinality `≤ 4 * T.card ^ 2`. -/
def H2 : Prop :=
  ∀ T : Finset ℝ²,
    ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 1 = y 1 ∧
        line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ 4 * T.card ^ 2

/-- Sparsity of clash-free four-point triangles avoiding vertical and horizontal edges. -/
def H3 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let clash (s : Finset ℝ²) : Prop :=
          ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
          ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
            p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
        c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter
          (fun s => ¬ clash s)).card < T.card ^ 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2.H2 := by
  intro h1 h2 h3 c C hc
  obtain ⟨K, N₂, hN₂⟩ := h3 (3 * c) C (by omega)
  refine ⟨K, max N₂ (12 * c + 1), ?_⟩
  intro T B hN hcap hBT hBC hlines W hW
  have hclean := hN₂ T B ((le_max_left N₂ (12 * c + 1)).trans hN) hcap hBT hBC hlines W hW
  have hvert := h1 T
  have hhor := h2 T
  let clash (s : Finset ℝ²) : Prop :=
    ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
    ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
      p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
  let S := ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)
  let Sv := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let Sh := (T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 1 = y 1 ∧
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let Sc := ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)
  have hsub : S ⊆ Sv ∪ Sh ∪ Sc := by
    intro s hs
    obtain ⟨hs1, hncl⟩ := Finset.mem_filter.mp hs
    obtain ⟨hs3, hnc, hall⟩ := Finset.mem_filter.mp hs1
    by_cases hv : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 0 = y 0
    · obtain ⟨x, hx, y, hy, hxy, h0'⟩ := hv
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, h0', (hall x hx y hy hxy).1⟩))
    by_cases hh : ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ x 1 = y 1
    · obtain ⟨x, hx, y, hy, hxy, h1'⟩ := hh
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hs3, x, hx, y, hy, hxy, h1', (hall x hx y hy hxy).1⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs3, hnc,
      fun x hx y hy hxy => ⟨fun h => hv ⟨x, hx, y, hy, hxy, h⟩, fun h => hh ⟨x, hx, y, hy, hxy, h⟩⟩, hall⟩, hncl⟩)
  have hcard : S.card ≤ Sv.card + Sh.card + Sc.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Sv Sh) Sc.card))
  have hT_ge : 12 * c + 1 ≤ T.card := (le_max_right N₂ (12 * c + 1)).trans hN
  have hTpos : 0 < T.card := by omega
  have hvert_lt : 3 * c * Sv.card < T.card ^ 3 := by
    calc 3 * c * Sv.card ≤ 3 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hvert
      _ = (12 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  have hhor_lt : 3 * c * Sh.card < T.card ^ 3 := by
    calc 3 * c * Sh.card ≤ 3 * c * (4 * T.card ^ 2) := Nat.mul_le_mul_left _ hhor
      _ = (12 * c) * T.card ^ 2 := by ring
      _ < T.card * T.card ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = T.card ^ 3 := by ring
  change 3 * c * Sc.card < T.card ^ 3 at hclean
  have h3s : 3 * c * S.card ≤ 3 * c * Sv.card + 3 * c * Sh.card + 3 * c * Sc.card := by
    have := Nat.mul_le_mul_left (3 * c) hcard
    linarith
  change c * S.card < T.card ^ 3
  have h3s' : 3 * (c * S.card) < 3 * T.card ^ 3 := by
    rw [← Nat.mul_assoc]; omega
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R1
