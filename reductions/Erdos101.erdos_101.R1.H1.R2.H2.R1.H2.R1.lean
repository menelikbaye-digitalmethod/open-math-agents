import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1
import Mathlib

/-!
# Horizontal and Unit-Slope Line Elimination for Non-Vertical Rainbow Curve Capture

We split `OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H2` into three steps:
1. `H1`: horizontal four-point line cap (`4 * |Ah| ≤ |S|`).
2. `H2`: unit-slope diagonal four-point line cap (`4 * |Ad| ≤ |S|`).
3. `H3`: rainbow curve capture restricted to four-point lines avoiding vertical, horizontal,
   and unit-slope directions.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Any finite family of four-point lines of `S` contains at most `|S| / 4` horizontal lines. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

/-- Any finite family of four-point lines of `S` contains at most `|S| / 4` unit-slope lines. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)).card ≤ S.card

/-- Four-partite rainbow curve capture for lines avoiding vertical, horizontal, and unit slopes. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B'' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B''.card →
        (∀ L ∈ B'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ B'', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨d, c, hc, N₀, hN₀⟩ := h3 (η / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / η) + 1)
  refine ⟨d, c, hc, max N₀ N₁, ?_⟩
  intro S W0 W1 W2 W3 hN h0 h1s h2s h3s hd01 hd02 hd03 hd12 hd13 hd23 hcap
    hW0 hW1 hW2 hW3 B' hB' hBr hnonv
  let Bh := B'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Bd := B'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  let B'' := B'.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
    p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1)
  have hsub : B' ⊆ Bh ∪ Bd ∪ B'' := by
    intro L hL
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    by_cases hd : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hd⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq => ?_⟩)
    exact ⟨fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
      fun h => hd ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : B'.card ≤ Bh.card + Bd.card + B''.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Bh Bd) B''.card))
  have hcardR : (B'.card : ℝ) ≤ (Bh.card : ℝ) + (Bd.card : ℝ) + (B''.card : ℝ) := by
    exact_mod_cast hcard_le
  have hhR : (4 : ℝ) * (Bh.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h1 S B' (fun L hL => (hBr L hL).1)
  have hdR : (4 : ℝ) * (Bd.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h2 S B' (fun L hL => (hBr L hL).1)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 1 / η ≤ (S.card : ℝ) := by
    have hc' : 1 / η ≤ (Nat.ceil (1 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / η) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ η * (S.card : ℝ) := by
    have := (div_le_iff₀ hη).mp hSge
    linarith
  have hlin : (S.card : ℝ) / 2 ≤ (η / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  have hB''card : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B''.card : ℝ) := by linarith
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  refine hN₀ S W0 W1 W2 W3 ((le_max_left N₀ N₁).trans hN) h0 h1s h2s h3s
    hd01 hd02 hd03 hd12 hd13 hd23 hcap
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    B'' hB''card (fun L hL => hBr L (Finset.mem_filter.mp hL).1) ?_
  intro L hL p hp q hq hpL hqL hpq
  obtain ⟨hLB', hnd⟩ := Finset.mem_filter.mp hL
  obtain ⟨h1', h2'⟩ := hnd p hp q hq hpL hqL hpq
  exact ⟨hnonv L hLB' p hp q hq hpL hqL hpq, h1', h2'⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R1
