import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1
import Mathlib

/-!
# Horizontal and Unit-Slope Line Splitting for Non-Vertical Off-Curve Lines

We split `OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1.H2` into three steps:
1. `H1`: horizontal four-point line cap (`4 * |Ah| ≤ |S|`).
2. `H2`: unit-slope four-point line cap (`4 * |Ad| ≤ |S|`).
3. `H3`: off-curve four-point line bound for lines avoiding vertical, horizontal, and unit slopes.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R1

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

/-- Off-curve four-point line bound restricted to lines avoiding vertical, horizontal, and
unit-slope directions. -/
def H3 : Prop :=
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (∃ p : ℝ², p ∈ L ∧ eval (fun i => p i) F ≠ 0) ∧
            ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 d ε hε
  obtain ⟨N₀, hN₀⟩ := h3 d (ε / 2) (by linarith)
  let N₁ : ℕ := max 1 (Nat.ceil (1 / ε) + 1)
  refine ⟨max N₀ N₁, ?_⟩
  intro n hn S hSn hcap F hF hF4 hFd hvan A hA
  let Ah := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Ad := A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1)
  let A' := A.filter (fun L => ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q →
    p 1 ≠ q 1 ∧ p 0 - p 1 ≠ q 0 - q 1)
  have hsub : A ⊆ Ah ∪ Ad ∪ A' := by
    intro L hL
    by_cases hh : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    by_cases hd : ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - p 1 = q 0 - q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hd⟩))
    refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, fun p hp q hq hpL hqL hpq => ?_⟩)
    exact ⟨fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩,
      fun h => hd ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩⟩
  have hcard_le : A.card ≤ Ah.card + Ad.card + A'.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le Ah Ad) A'.card))
  have hcardR : (A.card : ℝ) ≤ (Ah.card : ℝ) + (Ad.card : ℝ) + (A'.card : ℝ) := by
    exact_mod_cast hcard_le
  have hhR : (4 : ℝ) * (Ah.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (h1 S A (fun L hL => (hA L hL).1)).trans hSn
  have hdR : (4 : ℝ) * (Ad.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (h2 S A (fun L hL => (hA L hL).1)).trans hSn
  have hA'bound : (A'.card : ℝ) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
    refine hN₀ n ((le_max_left N₀ N₁).trans hn) S hSn hcap F hF hF4 hFd hvan A' ?_
    intro L hL
    obtain ⟨hLA, hnd⟩ := Finset.mem_filter.mp hL
    obtain ⟨h4, hoff, hnv⟩ := hA L hLA
    exact ⟨h4, hoff, fun p hp q hq hpL hqL hpq =>
      ⟨hnv p hp q hq hpL hqL hpq, (hnd p hp q hq hpL hqL hpq).1, (hnd p hp q hq hpL hqL hpq).2⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := (le_max_left 1 _).trans ((le_max_right N₀ N₁).trans hn)
    exact_mod_cast (show 0 < n by omega)
  have hn_ge : 1 / ε ≤ (n : ℝ) := by
    have hc : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hle : Nat.ceil (1 / ε) ≤ n :=
      le_trans (Nat.le_succ _) ((le_max_right 1 _).trans ((le_max_right N₀ N₁).trans hn))
    exact hc.trans (by exact_mod_cast hle)
  have h1le : (1 : ℝ) ≤ ε * (n : ℝ) := by
    have := (div_le_iff₀ hε).mp hn_ge
    linarith
  have hlin : (n : ℝ) / 2 ≤ (ε / 2) * (n : ℝ) ^ 2 := by nlinarith
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R1
