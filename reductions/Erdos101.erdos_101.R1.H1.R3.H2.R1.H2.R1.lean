import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1
import Mathlib

/-!
# Horizontal and Unit-Slope Focal-Ray Elimination for Three-Web Curve Capture
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- At most `9` points of `W` share their second coordinate with `{q1, q2, q3}`. -/
def H1 : Prop :=
  ∀ S W : Finset ℝ², W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (W.filter (fun p => p 1 = q1 1 ∨ p 1 = q2 1 ∨ p 1 = q3 1)).card ≤ 9

/-- At most `9` points of `W` share `p 0 - p 1` with `{q1, q2, q3}`. -/
def H2 : Prop :=
  ∀ S W : Finset ℝ², W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
      ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
      (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
        line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      (W.filter (fun p =>
        p 0 - p 1 = q1 0 - q1 1 ∨ p 0 - p 1 = q2 0 - q2 1 ∨ p 0 - p 1 = q3 0 - q3 1)).card ≤ 9

/-- Focal-triangle three-web curve capture avoiding vertical, horizontal, and unit-slope focal rays. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W' : Finset ℝ², N ≤ S.card → W' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W'.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W', (p 0 ≠ q1 0 ∧ p 0 ≠ q2 0 ∧ p 0 ≠ q3 0) ∧
          (p 1 ≠ q1 1 ∧ p 1 ≠ q2 1 ∧ p 1 ≠ q3 1) ∧
          (p 0 - p 1 ≠ q1 0 - q1 1 ∧ p 0 - p 1 ≠ q2 0 - q2 1 ∧ p 0 - p 1 ≠ q3 0 - q3 1)) →
        (∀ p ∈ W', p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W'.image (fun p => line[ℝ, q1, p])
        let P2 := W'.image (fun p => line[ℝ, q2, p])
        let P3 := W'.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W'.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W'.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W'.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W'.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 h3 η hη
  obtain ⟨d, c, hc, N₀, hN₀⟩ := h3 (η / 6) (by linarith)
  let N₁ : ℕ := Nat.ceil (36 / η) + 1
  refine ⟨d, c, hc, max N₀ N₁, ?_⟩
  intro S W hN hWS hcap hWcard q1 q2 q3 hq1 hq2 hq3 hnc hWnv hWprop hWdeg
    P1 P2 P3 hd12 hd23 hd31 _ _ _ hfib1 hfib2 hfib3
  let Wh := W.filter (fun p => p 1 = q1 1 ∨ p 1 = q2 1 ∨ p 1 = q3 1)
  let Wd := W.filter (fun p =>
    p 0 - p 1 = q1 0 - q1 1 ∨ p 0 - p 1 = q2 0 - q2 1 ∨ p 0 - p 1 = q3 0 - q3 1)
  let W' := W.filter (fun p =>
    (p 1 ≠ q1 1 ∧ p 1 ≠ q2 1 ∧ p 1 ≠ q3 1) ∧
    (p 0 - p 1 ≠ q1 0 - q1 1 ∧ p 0 - p 1 ≠ q2 0 - q2 1 ∧ p 0 - p 1 ≠ q3 0 - q3 1))
  have hW'sub : W' ⊆ W := Finset.filter_subset _ W
  have hWh_le : Wh.card ≤ 9 := h1 S W hWS hcap q1 q2 q3 hq1 hq2 hq3 hnc hWprop
  have hWd_le : Wd.card ≤ 9 := h2 S W hWS hcap q1 q2 q3 hq1 hq2 hq3 hnc hWprop
  have hWsplit : W ⊆ Wh ∪ Wd ∪ W' := by
    intro p hp
    by_cases hh : p 1 = q1 1 ∨ p 1 = q2 1 ∨ p 1 = q3 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hh⟩))
    by_cases hd : p 0 - p 1 = q1 0 - q1 1 ∨ p 0 - p 1 = q2 0 - q2 1 ∨ p 0 - p 1 = q3 0 - q3 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hd⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,
      ⟨fun h => hh (Or.inl h), fun h => hh (Or.inr (Or.inl h)), fun h => hh (Or.inr (Or.inr h))⟩,
      ⟨fun h => hd (Or.inl h), fun h => hd (Or.inr (Or.inl h)), fun h => hd (Or.inr (Or.inr h))⟩⟩)
  have hWcard_le : W.card ≤ Wh.card + Wd.card + W'.card :=
    (Finset.card_le_card hWsplit).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Wh Wd) W'.card))
  have hWcard_R : (W.card : ℝ) ≤ (Wh.card : ℝ) + (Wd.card : ℝ) + (W'.card : ℝ) := by exact_mod_cast hWcard_le
  have hWh_R : (Wh.card : ℝ) ≤ 9 := by exact_mod_cast hWh_le
  have hWd_R : (Wd.card : ℝ) ≤ 9 := by exact_mod_cast hWd_le
  have hS_ge : 36 / η ≤ (S.card : ℝ) := by
    have hc' : 36 / η ≤ (Nat.ceil (36 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (36 / η) ≤ S.card :=
      le_trans (Nat.le_succ _) ((le_max_right N₀ N₁).trans hN)
    exact hc'.trans (by exact_mod_cast hle)
  have h18_le : (18 : ℝ) ≤ (η / 2) * (S.card : ℝ) := by
    have := (div_le_iff₀ hη).mp hS_ge
    linarith
  have hW'_lb : (η / 2) * (S.card : ℝ) ≤ (W'.card : ℝ) := by linarith
  have hSnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hPsub : ∀ q : ℝ², W'.image (fun p => line[ℝ, q, p]) ⊆ W.image (fun p => line[ℝ, q, p]) :=
    fun q => Finset.image_subset_image hW'sub
  have hfib_le : ∀ (q : ℝ²),
      (∀ L ∈ W.image (fun p => line[ℝ, q, p]), (W.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3) →
      (∀ L ∈ W'.image (fun p => line[ℝ, q, p]), (W'.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3) := by
    intro q hfib L hL
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hW'sub)).trans (hfib L (hPsub q hL))
  have hPcard_lb : ∀ (q : ℝ²),
      (∀ L ∈ W'.image (fun p => line[ℝ, q, p]), (W'.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3) →
      (η / 6) * (S.card : ℝ) ≤ ((W'.image (fun p => line[ℝ, q, p])).card : ℝ) := by
    intro q hfib
    have hcov : W'.card ≤ 3 * (W'.image (fun p => line[ℝ, q, p])).card := by
      have hfw := Finset.card_eq_sum_card_image (f := fun p => line[ℝ, q, p]) W'
      calc W'.card = ∑ L ∈ W'.image (fun p => line[ℝ, q, p]),
              (W'.filter (fun p => line[ℝ, q, p] = L)).card := hfw
        _ ≤ ∑ _L ∈ W'.image (fun p => line[ℝ, q, p]), 3 := Finset.sum_le_sum hfib
        _ = 3 * (W'.image (fun p => line[ℝ, q, p])).card := by simp [mul_comm]
    have hcovR : (W'.card : ℝ) ≤ 3 * ((W'.image (fun p => line[ℝ, q, p])).card : ℝ) := by
      exact_mod_cast hcov
    linarith
  have hfib1' := hfib_le q1 hfib1
  have hfib2' := hfib_le q2 hfib2
  have hfib3' := hfib_le q3 hfib3
  obtain ⟨F, hFne, hFdeg, hFvan⟩ := hN₀ S W' ((le_max_left N₀ N₁).trans hN)
    (hW'sub.trans hWS) hcap (by nlinarith) q1 q2 q3 hq1 hq2 hq3 hnc
    (fun p hp => ⟨hWnv p (hW'sub hp), (Finset.mem_filter.mp hp).2.1, (Finset.mem_filter.mp hp).2.2⟩)
    (fun p hp => hWprop p (hW'sub hp))
    (fun p hp => let ⟨A, hAc, hAp⟩ := hWdeg p (hW'sub hp); ⟨A, by nlinarith, hAp⟩)
    (hd12.mono (hPsub q1) (hPsub q2))
    (hd23.mono (hPsub q2) (hPsub q3))
    (hd31.mono (hPsub q3) (hPsub q1))
    (hPcard_lb q1 hfib1') (hPcard_lb q2 hfib2') (hPcard_lb q3 hfib3')
    hfib1' hfib2' hfib3'
  refine ⟨F, hFne, hFdeg, hFvan.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hW'sub)

end OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1
