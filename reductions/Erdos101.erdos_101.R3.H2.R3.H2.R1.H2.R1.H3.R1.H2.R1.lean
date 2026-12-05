import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1

-- Reduction Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R1.H2.R1 of step Erdos101.erdos_101.R3.H2.R3.H2.R1.H2.R1.H3.R1.H2
-- Credit: @John-A-McMahon

/-!
# Anchor witness sets have three or four anchors

`H1` is a local counting lemma about the witness map: if `W p = {a, b, c, d}` with `a ≠ b`,
`c ≠ d` and `line[ℝ, a, b] ≠ line[ℝ, c, d]`, then `W p ⊆ B` and `3 ≤ (W p).card ≤ 4`
(two distinct lines cannot be spanned by the same pair of points).

`H2` is the step with these facts as an additional premise, so that downstream counting
arguments (each four-point line of a clean triangle carries at least `12` distinct anchors)
can use them directly.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Every witness set is a set of three or four anchors. -/
def H1 : Prop :=
  ∀ (B : Finset ℝ²) (S : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    (∀ p ∈ S, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
    ∀ p ∈ S, W p ⊆ B ∧ 3 ≤ (W p).card ∧ (W p).card ≤ 4

/-- The step with the witness-size facts as an additional premise. -/
def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        (T \ B).card ≤ B.card ^ 4 →
        (∀ p ∈ T \ B, W p ⊆ B ∧ 3 ≤ (W p).card ∧ (W p).card ≤ 4) →
        c * ((T.powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x 0 ≠ y 0 ∧ x 1 ≠ y 1 ∧ x 0 - x 1 ≠ y 0 - y 1) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))).card <
          T.card ^ 3

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1.H2
  intro c C hc
  obtain ⟨K, N, hN⟩ := h2 c C hc
  refine ⟨K, N, ?_⟩
  intro T B hm0 hm1 hm2 hm3 hm4 W hW hB4
  exact hN T B hm0 hm1 hm2 hm3 hm4 W hW hB4 (h1 B (T \ B) W hW)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
