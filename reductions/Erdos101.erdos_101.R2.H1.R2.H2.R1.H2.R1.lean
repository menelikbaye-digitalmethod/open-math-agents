import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1
import Mathlib

/-!
# Horizontal and Unit-Slope Line Elimination for Non-Vertical Menelaus Concentration

We split `OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1.H2` into three steps:
1. `H1`: horizontal four-point line cap (`4 * |Ah| ≤ |S|`).
2. `H2`: unit-slope diagonal four-point line cap (`4 * |Ad| ≤ |S|`).
3. `H3`: Menelaus-ratio concentration restricted to lines avoiding vertical, horizontal,
   and unit-slope directions.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1

open EuclideanGeometry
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

/-- Intrinsic affine Menelaus-ratio concentration for lines avoiding vertical, horizontal,
and unit slopes. -/
def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
        (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A'', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
          p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
        ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨k, η, hη, N₀, hN₀⟩ := h3 (ρ / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / ρ) + 1)
  refine ⟨k, η, hη, max N₀ N₁, ?_⟩
  intro S hN hcap V0 V1 V2 V3 h0 h1s h2s h3s hd01 hd02 hd03 hd12 hd13 hd23 A' hA' hAr hnonv
  let Ah := A'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Ad := A'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  let A'' := A'.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
    p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1)
  have hsub : A' ⊆ Ah ∪ Ad ∪ A'' := by
    intro L hL
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    by_cases hd : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hd⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq => ?_⟩)
    exact ⟨fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
      fun h => hd ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : A'.card ≤ Ah.card + Ad.card + A''.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Ah Ad) A''.card))
  have hcardR : (A'.card : ℝ) ≤ (Ah.card : ℝ) + (Ad.card : ℝ) + (A''.card : ℝ) := by
    exact_mod_cast hcard_le
  have hhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h1 S A' (fun L hL => (hAr L hL).1)
  have hdR : (4 : ℝ) * (Ad.card : ℝ) ≤ (S.card : ℝ) := by
    exact_mod_cast h2 S A' (fun L hL => (hAr L hL).1)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 1 / ρ ≤ (S.card : ℝ) := by
    have hc' : 1 / ρ ≤ (Nat.ceil (1 / ρ) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / ρ) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ ρ * (S.card : ℝ) := by
    have := (div_le_iff₀ hρ).mp hSge
    linarith
  have hlin : (S.card : ℝ) / 2 ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  have hA''card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ) := by linarith
  obtain ⟨B, hBsub, hBcard, K, hKcard, hKmen⟩ :=
    hN₀ S ((le_max_left N₀ N₁).trans hN) hcap V0 V1 V2 V3 h0 h1s h2s h3s
      hd01 hd02 hd03 hd12 hd13 hd23 A'' hA''card
      (fun L hL => hAr L (Finset.mem_filter.mp hL).1)
      (fun L hL p hp q hq hpL hqL hpq => by
        obtain ⟨hLA', hnd⟩ := Finset.mem_filter.mp hL
        obtain ⟨h1', h2'⟩ := hnd p hp q hq hpL hqL hpq
        exact ⟨hnonv L hLA' p hp q hq hpL hqL hpq, h1', h2'⟩)
  exact ⟨B, hBsub.trans (Finset.filter_subset _ A'), hBcard, K, hKcard, hKmen⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R1
