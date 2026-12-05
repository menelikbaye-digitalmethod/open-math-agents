import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1
open EuclideanGeometry
open scoped Classical

def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card ∧
    ∀ r : ℝ², (A.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ 1

def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card ∧
    ∀ r : ℝ², (A.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ 1

def H3 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ W0 W1 W2 W3 : Finset ℝ²,
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ρ * S.card ≤ W0.card → ρ * S.card ≤ W1.card →
      ρ * S.card ≤ W2.card → ρ * S.card ≤ W3.card →
      ∀ A'' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A''.card →
        (∀ L ∈ A'', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A'', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, ρ * S.card ≤ (A''.filter (fun L => p ∈ L)).card) →
        ∃ B ⊆ A'', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ W0, ∀ y ∈ W1, ∀ z ∈ W2, ∀ w1 ∈ W2, ∀ w2 ∈ W1, ∀ w3 ∈ W0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 → x ∈ L2 → w2 ∈ L2 → z ∈ L2 → w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y → z = (1 - t2) • x + t2 • w2 → z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 ρ hρ
  obtain ⟨k, η, hη, N₀, hN₀⟩ := h3 (ρ / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (4 / ρ) + 1)
  refine ⟨k, η, hη, max N₀ N₁, ?_⟩
  intro S hN hcap W0 W1 W2 W3 h0 h1s h2s h3s d01 d02 d03 d12 d13 d23 c0 c1 c2 c3 A' hA'card hA'rb hA'deg
  let Av := A'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A'.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A'' := A'.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A' ⊆ Av ∪ Ah ∪ A'' := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq =>
      ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩)
  have hcardR : (A'.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (A''.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Av Ah) A''.card))
  obtain ⟨hv_g, hv_p⟩ := h1 S A' (fun L hL => (hA'rb L hL).1)
  obtain ⟨hh_g, hh_p⟩ := h2 S A' (fun L hL => (hA'rb L hL).1)
  have hvR : (4 : ℝ) * (Av.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hv_g
  have hhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hh_g
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 4 / ρ ≤ (S.card : ℝ) := by
    have hc' : 4 / ρ ≤ (Nat.ceil (4 / ρ) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / ρ) ≤ S.card := le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h4le : (4 : ℝ) ≤ ρ * (S.card : ℝ) := by have := (div_le_iff₀ hρ).mp hSge; linarith
  have hlin : (S.card : ℝ) / 2 ≤ (ρ / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  have hA''card : (ρ / 2) * (S.card : ℝ) ^ 2 ≤ (A''.card : ℝ) := by linarith
  have hdeg'' : ∀ r ∈ W0 ∪ W1 ∪ W2 ∪ W3, (ρ / 2) * (S.card : ℝ) ≤ ((A''.filter (fun L => r ∈ L)).card : ℝ) := by
    intro r hr
    let Bv := A'.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
    let Bh := A'.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    have hpsub : A'.filter (fun L => r ∈ L) ⊆ Bv ∪ Bh ∪ A''.filter (fun L => r ∈ L) := by
      intro L hL; obtain ⟨hLA, hrL⟩ := Finset.mem_filter.mp hL
      by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA, hrL, hv⟩))
      by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, hrL, hh⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLA,
        fun p hp q hq hpL hqL hpq => ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
          fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩, hrL⟩)
    have hpleR : ((A'.filter (fun L => r ∈ L)).card : ℝ) ≤
        (Bv.card : ℝ) + (Bh.card : ℝ) + ((A''.filter (fun L => r ∈ L)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le Bv Bh) _))
    have hbvR : (Bv.card : ℝ) ≤ 1 := by exact_mod_cast hv_p r
    have hbhR : (Bh.card : ℝ) ≤ 1 := by exact_mod_cast hh_p r
    have hd0 := hA'deg r hr
    linarith
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨B, hBA'', hBcard, hK⟩ := hN₀ S ((le_max_left N₀ N₁).trans hN) hcap W0 W1 W2 W3
    h0 h1s h2s h3s d01 d02 d03 d12 d13 d23 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    A'' hA''card (fun L hL => hA'rb L (Finset.mem_filter.mp hL).1) (fun L hL => (Finset.mem_filter.mp hL).2) hdeg''
  exact ⟨B, hBA''.trans (Finset.filter_subset _ A'), hBcard, hK⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1
