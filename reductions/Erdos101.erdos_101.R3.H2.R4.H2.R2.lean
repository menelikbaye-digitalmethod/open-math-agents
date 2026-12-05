import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4

-- Reduction Erdos101.erdos_101.R3.H2.R4.H2.R2 of step Erdos101.erdos_101.R3.H2.R4.H2
-- Credit: @thehimalayanleo

/-!
# Pair counting settles the large-`δ` range

A line with exactly four points of `W` contains six pairs of points of `W`, and two distinct
points determine their line, so `6 * #(four-point lines) ≤ C(|W|, 2)`, i.e.
`12 * #(four-point lines) ≤ |W| ^ 2`. This splits step `R3.H2.R4.H2` into:
- `H1`: that pair-counting bound, for every finite planar set;
- `H2`: the step for `δ ≤ 1 / 12`, the range the counting bound does not reach.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Pair counting: at most `|U| ^ 2 / 12` lines contain exactly four points of `U`. -/
def H1 : Prop :=
  ∀ U : Finset ℝ², 12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card ^ 2

/-- The step `R3.H2.R4.H2` restricted to `δ ≤ 1 / 12`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 12 → ∃ N : ℕ, ∀ W B : Finset ℝ²,
    N ≤ W.card → Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * W.card →
    ∀ M0 M1 : Finset (AffineSubspace ℝ ℝ²),
      Disjoint M0 M1 → M0.card + M1.card ≤ K * W.card →
      (∀ M ∈ M0 ∪ M1,
        (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
        (W.filter (fun p => p ∈ M)).card ≤ 2) →
      (∀ p ∈ W, (∃ L0 ∈ M0, p ∈ L0) ∧ (∃ L1 ∈ M1, p ∈ L1)) →
      ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) < δ * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4.H2 := by
  intro h1 h2 K δ hδ
  by_cases hsmall : δ ≤ 1 / 12
  · exact h2 K δ hδ hsmall
  · push_neg at hsmall
    refine ⟨1, fun W B hW _ _ _ M0 M1 _ _ _ _ => ?_⟩
    have hn : (1 : ℝ) ≤ W.card := by exact_mod_cast hW
    have hcount : (12 : ℝ) * (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤ (W.card : ℝ) ^ 2 := by
      exact_mod_cast h1 W
    have hpos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_right hsmall hpos]

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2
