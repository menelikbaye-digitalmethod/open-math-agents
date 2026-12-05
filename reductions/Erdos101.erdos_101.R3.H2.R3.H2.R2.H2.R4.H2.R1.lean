import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4
import Mathlib

/-!
# Points cut out by pairs of lines through `B` (`R3.H2.R3.H2.R2.H2.R4.H2.R1`)

`H1` is a counting lemma: if every point of `T \ B` lies on two distinct lines `line[ℝ, a, b]`
and `line[ℝ, c, d]` with `a, b, c, d ∈ B`, then `(T \ B).card ≤ B.card ^ 4`, since two distinct
lines meet in at most one point, so each quadruple of `B` accounts for at most one point.

`H2` is the step `R3.H2.R3.H2.R2.H2.R4.H2` with the statement of `H1` as an additional leading premise; this is the
counting fact the step's line and point families need. `main` applies `H2` to the proof of `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Points on two distinct lines spanned by points of `B` number at most `B.card ^ 4`. -/
def H1 : Prop :=
  ∀ T B : Finset ℝ²,
    (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (T \ B).card ≤ B.card ^ 4

/-- The step with the counting fact of `H1` as a leading premise. -/
def H2 : Prop :=
  (∀ T B : Finset ℝ²,
      (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
        line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      (T \ B).card ≤ B.card ^ 4) →
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ p ∈ T, ∀ q ∈ T, p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let clash (s : Finset ℝ²) : Prop :=
            ∃ v ∈ T, ∃ x ∈ T, ∃ y ∈ T, s = {v, x, y} ∧
            ∃ p ∈ T \ B, ∃ q ∈ T \ B, v ≠ p ∧ v ≠ q ∧ p ≠ q ∧
              p ∈ line[ℝ, v, x] ∧ q ∈ line[ℝ, v, y] ∧ ¬ Disjoint (W p) (W q)
        c * (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).filter (fun s => ¬ clash s)).card < T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2
  unfold H2 at h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4.H2
  exact h2 h1

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R4_H2_R1
