import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1
import Mathlib

/-!
# Vertical and Horizontal Line Elimination for Sixteen-Pool Disjoint-Anchor Four-Lines
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Any finite family of four-point lines of `S` contains at most `|S| / 4` vertical lines. -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card

/-- Any finite family of four-point lines of `S` contains at most `|S| / 4` horizontal lines. -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card

/-- Sixteen-pool disjoint-anchor four-line bound restricted to non-vertical, non-horizontal lines. -/
def H3 : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ (∀ i, ∃ p ∈ U i, p ∈ L) ∧
      ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    (G.card : ℝ) < ε * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 K ε hε
  obtain ⟨N₀, hN₀⟩ := h3 K (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro V B hN hVB hnc hB2 χ U hU hdisj hgen G hG
  let Gv := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Gh := G.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let G' := G.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : G ⊆ Gv ∪ Gh ∪ G' := by
    intro L hL
    by_cases hv : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq => ?_⟩)
    exact ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : G.card ≤ Gv.card + Gh.card + G'.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Gv Gh) G'.card))
  have hcardR : (G.card : ℝ) ≤ (Gv.card : ℝ) + (Gh.card : ℝ) + (G'.card : ℝ) := by exact_mod_cast hcard_le
  have hvR : (4 : ℝ) * (Gv.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast h1 V G (fun L hL => (hG L hL).1)
  have hhR : (4 : ℝ) * (Gh.card : ℝ) ≤ (V.card : ℝ) := by
    exact_mod_cast h2 V G (fun L hL => (hG L hL).1)
  have hG'lt : (G'.card : ℝ) < (ε / 2) * (V.card : ℝ) ^ 2 := by
    refine hN₀ V B ((le_max_left N₀ N₁).trans hN) hVB hnc hB2 χ U hU hdisj hgen G' ?_
    intro L hL
    obtain ⟨hLG, hnd⟩ := Finset.mem_filter.mp hL
    exact ⟨(hG L hLG).1, (hG L hLG).2, hnd⟩
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 1 ≤ V.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < V.card by omega)
  have hVge : 1 / ε ≤ (V.card : ℝ) := by
    have hc' : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / ε) ≤ V.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ ε * (V.card : ℝ) := by
    have := (div_le_iff₀ hε).mp hVge
    linarith
  have hlin : (V.card : ℝ) / 2 ≤ (ε / 2) * (V.card : ℝ) ^ 2 := by nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1
