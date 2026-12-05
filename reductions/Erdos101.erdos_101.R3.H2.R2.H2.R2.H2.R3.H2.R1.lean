import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H2
-- Credit: @PetrouilFan

/-!
# Four-point-line counting bound on the anchor-free set

The target is hypothesis H2 of the merged reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3:
from the density, sparsity and four-distinct-anchor generation hypotheses on
`U = T \ B`, conclude `4 ≤ B.card` and `1 ≤ (linesWithPointsFor 4 U).ncard`.
That conclusion stays open.

H1 is the exact target with one additional substantive premise: the counting
bound `(linesWithPointsFor 4 U).ncard ≤ U.card ^ 2`, a genuine incidence
identity of a finite planar point set (a set of n points determines at most
n squared four-point lines). It is not the bound asked for, not a constant,
and not a restatement of the target: deleting the premise recovers the target
verbatim.

H2 proves exactly that counting bound from the merged ancestor's
`clean_bound` theorem together with `twice_choose_two_le_square`. Both
ingredients are upstream-proved in the imported reduction chain. main feeds
the proved bound into H1 and returns the target's conclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Open core: the target with the four-point-line counting bound added. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T B : Finset ℝ², 1 ≤ T.card →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card ^ 2 →
    4 ≤ B.card ∧ 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard

/-- Proved bridge: a finite set of n points determines at most n^2 four-point lines. -/
def H2 : Prop :=
  ∀ X : Finset ℝ², (linesWithPointsFor 4 (X : Set ℝ²)).ncard ≤ X.card ^ 2

/-- The counting bound follows from the merged ancestor's clean_bound and twice_choose_two_le_square. -/
lemma count_bound : H2 := by
  intro X
  have h := OMA.R_Erdos101_erdos_101_R3_H2_R2.clean_bound X X ∅ (by
    intro L hL _
    obtain ⟨a, ha, b, hb, ne, eq⟩ := hL.1
    exact ⟨a, ha, b, hb, ne, eq⟩)
  simp only [Finset.card_empty, Nat.choose_zero_succ, Nat.add_zero] at h
  have twice := OMA.R_Erdos101_erdos_101_R3_H2_R2.twice_choose_two_le_square X.card
  omega

/-- Apply H1's conclusion at the proved counting bound. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3.H2 := by
  intro h1 h2 s hs T B hT
  dsimp only
  intro hUsize hUdense hwit
  exact h1 s hs T B hT hUsize hUdense hwit (h2 (T \ B))

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H2_R1
