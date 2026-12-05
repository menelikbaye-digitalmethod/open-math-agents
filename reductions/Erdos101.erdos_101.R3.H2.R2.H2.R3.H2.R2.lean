import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3
import Mathlib

/-!
# Pair-counting bound settles small densities for `Erdos101.R3.H2.R2.H2.R3.H2`

A four-point line of a finite set `T` contains exactly `4 * 3 = 12` ordered pairs of distinct
points of `T`, and two distinct lines share no such pair (a pair of distinct points spans a
unique line). Hence any family `A` of four-point lines of `T` satisfies the classical bound
`12 * |A| ≤ |T| * (|T| - 1)`, so `2 * s * |A| < |T|^2` holds for every density parameter
`s ≤ 6` without using the anchors at all. The remaining core is the same anchor-disjoint
sparsity statement, now only for densities `s ≥ 7`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- Ordered-pair counting bound for any family of four-point lines of a finite plane set. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    12 * A.card ≤ T.card * (T.card - 1)

/-- Anchor-disjoint quadratic rich-line sparsity for all densities `s ≥ 7`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 7 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      2 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3.H2 := by
  intro h1 h2 s C hs
  by_cases hs7 : 7 ≤ s
  · exact h2 s C hs7
  · refine ⟨1, fun T B hN _ _ _ _ _ A hA => ?_⟩
    have h12 : 12 * A.card ≤ T.card * (T.card - 1) := h1 T A (fun L hL => (hA L hL).1)
    have hsA : 2 * s * A.card ≤ 12 * A.card := Nat.mul_le_mul_right A.card (by omega)
    have hlt : T.card * (T.card - 1) < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [pow_two]
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2
-- Re-run after the statement or reduction merged upstream.
