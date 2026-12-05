import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2.R4 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R4.H2
-- Credit: @usjpin

/-!
# The anchor set has size at least `√|T|`

In the step, every point of `U = T \ B` lies on two distinct lines spanned by pairs of points of `B`,
and every such line carries at most two points of `U`.

* `H1` is the incidence count behind this. Count the pairs (point `p` of `U`, line `ℓ` spanned by
  `B` with `p ∈ ℓ`). Every point of `U` gives at least two pairs. Every line gives at most two
  pairs, and `B` spans at most `|B| (|B| - 1) / 2` lines. So `2 |U| ≤ |B| (|B| - 1)`.
* `H2` is the step with the consequence `|T| ≤ |B| (|B| - 1)` as an extra premise. The premise
  follows from `|T| ≤ 2 |U|`. Together with `|B|² ≤ C |T|` it fixes `|B|` at order `√|T|`.

`main` derives the premise from `H1` and passes it to `H2`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4

open EuclideanGeometry
open scoped Classical

/-- Incidence count: if every point of `U` lies on two distinct lines spanned by points of `B`, and
every line spanned by two points of `B` has at most two points of `U`, then
`2 * U.card ≤ B.card * (B.card - 1)`. -/
def H1 : Prop :=
  ∀ B U : Finset ℝ²,
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a ≠ b ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    2 * U.card ≤ B.card * (B.card - 1)

/-- The step with the anchor bound `T.card ≤ B.card * (B.card - 1)` as an extra premise. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    T.card ≤ B.card * (B.card - 1) →
    False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N, hN⟩ := h2 s C hs
  refine ⟨N, ?_⟩
  intro T B hNT h5 hlines hBT hBC hcov hG h4 U hTU h4U hcap hU
  have hcount : 2 * U.card ≤ B.card * (B.card - 1) :=
    h1 B U hcap (fun p hp => by
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, -, -, -, -, hcd, hl, hpa, hpc⟩ := hU p hp
      exact ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hl, hpa, hpc⟩)
  exact hN T B hNT h5 hlines hBT hBC hcov hG h4 hTU h4U hcap hU (le_trans hTU hcount)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R4
