import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2
import Mathlib

/-!
# Vertical and Horizontal Line Elimination for Raz-Sharir-de Zeeuw Collinear-Triple Bound
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Vertical lines determined by pairs in disjoint sets `S0, S1` number at most `S0.card`. -/
def H1 : Prop :=
  ∀ S0 S1 : Finset ℝ², Disjoint S0 S1 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 0 = q 0)).card ≤ S0.card

/-- Horizontal lines determined by pairs in disjoint sets `S0, S1` number at most `S0.card`. -/
def H2 : Prop :=
  ∀ S0 S1 : Finset ℝ², Disjoint S0 S1 →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1)).card ≤ S0.card

/-- Raz-Sharir-de Zeeuw bound restricted to non-vertical, non-horizontal lines. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G0 G1 G2 : MvPolynomial (Fin 2) ℝ,
      Irreducible G0 → Irreducible G1 → Irreducible G2 →
      2 ≤ G0.totalDegree → G0.totalDegree ≤ d →
      2 ≤ G1.totalDegree → G1.totalDegree ≤ d →
      2 ≤ G2.totalDegree → G2.totalDegree ≤ d →
      ¬ (Associated G0 G1 ∧ Associated G0 G2 ∧ G0.totalDegree = 3) →
      ∀ S0 S1 S2 : Finset ℝ²,
        S0.card ≤ n → S1.card ≤ n → S2.card ≤ n →
        Disjoint S0 S1 → Disjoint S0 S2 → Disjoint S1 S2 →
        (∀ p ∈ S0, MvPolynomial.eval (fun i => p i) G0 = 0) →
        (∀ p ∈ S1, MvPolynomial.eval (fun i => p i) G1 = 0) →
        (∀ p ∈ S2, MvPolynomial.eval (fun i => p i) G2 = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, ∃ p ∈ S0, ∃ q ∈ S1, ∃ r ∈ S2, L = line[ℝ, p, q] ∧ r ∈ L) →
          (∀ L ∈ A, ∀ p ∈ S0, ∀ q ∈ S1, L = line[ℝ, p, q] → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
          (A.card : ℝ) < c * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 h3 d c hc
  obtain ⟨N₀, hN₀⟩ := h3 d (c / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (4 / c) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn G0 G1 G2 hi0 hi1 hi2 hd0l hd0u hd1l hd1u hd2l hd2u hncub
    S0 S1 S2 hS0 hS1 hS2 hd01 hd02 hd12 hG0 hG1 hG2 A hA
  let Av := A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1)
  let A' := A.filter (fun L => ∀ p ∈ S0, ∀ q ∈ S1, L = line[ℝ, p, q] → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A ⊆ Av ∪ Ah ∪ A' := by
    intro L hL
    by_cases hv : ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ S0, ∃ q ∈ S1, L = line[ℝ, p, q] ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hLpq => ?_⟩)
    exact ⟨fun h => hv ⟨p, hp, q, hq, hLpq, h⟩, fun h => hh ⟨p, hp, q, hq, hLpq, h⟩⟩
  have hcard_le : A.card ≤ Av.card + Ah.card + A'.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Av Ah) A'.card))
  have hcardR : (A.card : ℝ) ≤ (Av.card : ℝ) + (Ah.card : ℝ) + (A'.card : ℝ) := by exact_mod_cast hcard_le
  have hvR : (Av.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h1 S0 S1 hd01 A).trans hS0
  have hhR : (Ah.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast (h2 S0 S1 hd01 A).trans hS0
  have hA'lt : (A'.card : ℝ) < (c / 2) * (n : ℝ) ^ 2 :=
    hN₀ n ((le_max_left N₀ N₁).trans hn) G0 G1 G2 hi0 hi1 hi2 hd0l hd0u hd1l hd1u hd2l hd2u hncub
      S0 S1 S2 hS0 hS1 hS2 hd01 hd02 hd12 hG0 hG1 hG2 A'
      (fun L hL => hA L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 4 / c ≤ (n : ℝ) := by
    have hc' : 4 / c ≤ (Nat.ceil (4 / c) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (4 / c) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc'.trans (by exact_mod_cast hle)
  have h4le : (4 : ℝ) ≤ c * (n : ℝ) := by
    have := (div_le_iff₀ hc).mp hn_ge
    linarith
  have hlin : 2 * (n : ℝ) ≤ (c / 2) * (n : ℝ) ^ 2 := by nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1
