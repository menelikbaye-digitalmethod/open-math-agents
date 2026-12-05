import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2
import Mathlib

/-!
# Vertical and Horizontal Line Elimination for Anchor-Generated Rainbow Curve Capture
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Vertical four-point line global cap (`4 * |Av| ≤ |S|`) and per-point cap (`≤ 1`). -/
def H1 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ S.card ∧
    ∀ r : ℝ², (A.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ 1

/-- Horizontal four-point line global cap (`4 * |Ah| ≤ |S|`) and per-point cap (`≤ 1`). -/
def H2 : Prop :=
  ∀ S : Finset ℝ², ∀ A : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ S.card ∧
    ∀ r : ℝ², (A.filter (fun L => r ∈ L ∧ ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ 1

/-- Algebraic curve capture restricted to non-vertical, non-horizontal rainbow four-point lines. -/
def H3 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        η * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * (V.card : ℝ) ^ 2 ≤
            (A'.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.H1 := by
  intro h1 h2 h3 K η hη
  obtain ⟨d, c, hc, N₀, hN₀⟩ := h3 K (η / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (4 / η) + 1)
  refine ⟨d, c, hc, max N₀ N₁, ?_⟩
  intro V B hN hVB hcol hB2 hcap hanch V0 V1 V2 V3 hsub hdisj A hA hdeg0 hAcard
  let Av := A.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hAsub : A ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases hv : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq => ?_⟩)
    exact ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩, fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : A.card ≤ Av.card + Ah.card + A'.card :=
    (Finset.card_le_card hAsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Av Ah) A'.card))
  have hcardR : (A.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (A'.card : ℝ) := by exact_mod_cast hcard_le
  obtain ⟨hv_glob, hv_pt⟩ := h1 V A (fun L hL => (hA L hL).1)
  obtain ⟨hh_glob, hh_pt⟩ := h2 V A (fun L hL => (hA L hL).1)
  have hvR : (4 : ℝ) * (Av.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hv_glob
  have hhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hh_glob
  have hVpos : (0 : ℝ) < (V.card : ℝ) := by
    have : 1 ≤ V.card := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hN)
    exact_mod_cast (show 0 < V.card by omega)
  have hVge : 4 / η ≤ (V.card : ℝ) := by
    have hc' : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / η) ≤ V.card :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hN))
    exact hc'.trans (by exact_mod_cast hle)
  have h4le : (4 : ℝ) ≤ η * (V.card : ℝ) := by
    have := (div_le_iff₀ hη).mp hVge
    linarith
  have hlin : (V.card : ℝ) / 2 ≤ (η / 2) * (V.card : ℝ) ^ 2 := by nlinarith
  have hA'card : (η / 2) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) := by linarith
  have hdeg0' : ∀ r ∈ V0, (η / 2) * (V.card : ℝ) ≤ ((A'.filter (fun L => r ∈ L)).card : ℝ) := by
    intro r hr
    let Bv := A.filter (fun L => r ∈ L ∧ ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
    let Bh := A.filter (fun L => r ∈ L ∧ ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
    have hpsub : A.filter (fun L => r ∈ L) ⊆ Bv ∪ Bh ∪ A'.filter (fun L => r ∈ L) := by
      intro L hL
      obtain ⟨hLA, hrL⟩ := Finset.mem_filter.mp hL
      by_cases hv : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLA, hrL, hv⟩))
      by_cases hh : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLA, hrL, hh⟩))
      refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hLA,
        fun p hp q hq hpL hqL hpq => ⟨fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
          fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩⟩, hrL⟩)
    have hple : (A.filter (fun L => r ∈ L)).card ≤ Bv.card + Bh.card + (A'.filter (fun L => r ∈ L)).card :=
      (Finset.card_le_card hpsub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le Bv Bh) _))
    have hpleR : ((A.filter (fun L => r ∈ L)).card : ℝ) ≤
        (Bv.card : ℝ) + (Bh.card : ℝ) + ((A'.filter (fun L => r ∈ L)).card : ℝ) := by exact_mod_cast hple
    have hbvR : (Bv.card : ℝ) ≤ 1 := by exact_mod_cast hv_pt r
    have hbhR : (Bh.card : ℝ) ≤ 1 := by exact_mod_cast hh_pt r
    have hd0 := hdeg0 r hr
    linarith
  obtain ⟨F, hFne, hFdeg, hFcap⟩ := hN₀ V B ((le_max_left N₀ N₁).trans hN) hVB hcol hB2 hcap hanch
    V0 V1 V2 V3 hsub hdisj A' (fun L hL => hA L (Finset.mem_filter.mp hL).1)
    (fun L hL => (Finset.mem_filter.mp hL).2) hdeg0' hA'card
  refine ⟨F, hFne, hFdeg, hFcap.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ A))

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1
