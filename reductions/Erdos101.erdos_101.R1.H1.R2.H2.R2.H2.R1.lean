import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2
import Mathlib

namespace OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1
open EuclideanGeometry MvPolynomial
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
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W0 W1 W2 W3 : Finset ℝ², N ≤ S.card →
      W0 ⊆ S → W1 ⊆ S → W2 ⊆ S → W3 ⊆ S →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W0.card → η * S.card ≤ W1.card →
      η * S.card ≤ W2.card → η * S.card ≤ W3.card →
      ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (S.card : ℝ) ^ 2 ≤ B'.card →
        (∀ L ∈ B', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (W0.filter (fun p => p ∈ L)).card = 1 ∧ (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧ (W3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ B', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ W0 ∪ W1 ∪ W2 ∪ W3, η * S.card ≤ (B'.filter (fun L => p ∈ L)).card) →
        ∀ t : ℝ, (∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W0.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨d, c, hc, N₀, hN₀⟩ := h3 (η / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (4 / η) + 1)
  refine ⟨d, c, hc, max N₀ N₁, ?_⟩
  intro S W0 W1 W2 W3 hN h0 h1s h2s h3s d01 d02 d03 d12 d13 d23 hcap c0 c1 c2 c3 B hBcard hBrb hBdeg t ht _
  let Bv := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Bh := B.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let B' := B.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : B ⊆ Bv ∪ Bh ∪ B' := by
    intro L hL
    by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq =>
      ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩)
  have hcardR : (B.card : ℝ) ≤ (Bv.card : ℝ) + (Bh.card : ℝ) + (B'.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Bv Bh) B'.card))
  obtain ⟨hv_g, hv_p⟩ := h1 S B (fun L hL => (hBrb L hL).1)
  obtain ⟨hh_g, hh_p⟩ := h2 S B (fun L hL => (hBrb L hL).1)
  have hvR : (4 : ℝ) * (Bv.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hv_g
  have hhR : (4 : ℝ) * (Bh.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hh_g
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by
    have : 1 ≤ S.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < S.card by omega)
  have hSge : 4 / η ≤ (S.card : ℝ) := by
    have hc' : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / η) ≤ S.card := le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h4le : (4 : ℝ) ≤ η * (S.card : ℝ) := by have := (div_le_iff₀ hη).mp hSge; linarith
  have hlin : (S.card : ℝ) / 2 ≤ (η / 2) * (S.card : ℝ) ^ 2 := by nlinarith
  have hB'card : (η / 2) * (S.card : ℝ) ^ 2 ≤ (B'.card : ℝ) := by linarith
  have hdeg' : ∀ r ∈ W0 ∪ W1 ∪ W2 ∪ W3, (η / 2) * (S.card : ℝ) ≤ ((B'.filter (fun L => r ∈ L)).card : ℝ) := by
    intro r hr
    let Pv := B.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
    let Ph := B.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    have hpsub : B.filter (fun L => r ∈ L) ⊆ Pv ∪ Ph ∪ B'.filter (fun L => r ∈ L) := by
      intro L hL; obtain ⟨hLB, hrL⟩ := Finset.mem_filter.mp hL
      by_cases hv : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLB, hrL, hv⟩))
      by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLB, hrL, hh⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLB,
        fun p hp q hq hpL hqL hpq => ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
          fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩, hrL⟩)
    have hpleR : ((B.filter (fun L => r ∈ L)).card : ℝ) ≤
        (Pv.card : ℝ) + (Ph.card : ℝ) + ((B'.filter (fun L => r ∈ L)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hpsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le Pv Ph) _))
    have hbvR : (Pv.card : ℝ) ≤ 1 := by exact_mod_cast hv_p r
    have hbhR : (Ph.card : ℝ) ≤ 1 := by exact_mod_cast hh_p r
    have hd0 := hBdeg r hr
    linarith
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  exact hN₀ S W0 W1 W2 W3 ((le_max_left N₀ N₁).trans hN) h0 h1s h2s h3s d01 d02 d03 d12 d13 d23 hcap
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    B' hB'card (fun L hL => hBrb L (Finset.mem_filter.mp hL).1) (fun L hL => (Finset.mem_filter.mp hL).2) hdeg' t ht

end OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1
