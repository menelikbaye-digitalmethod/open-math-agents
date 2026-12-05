import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Melchior plus pair counting settles the density `s = 7` for `Erdos101.R3.H2.R2.H2.R3.H2.R2.H2`

The parent core asks, for every density `s ≥ 7`, that an anchor-disjoint family `A` of
four-point lines of `T` satisfies `2 * s * |A| < |T|^2`.

- `H1` (proved in a companion pull request): for a finite planar set `T` with at least five
  points and no five collinear, every family `A` of four-point lines of `T` satisfies
  `14 * |A| ≤ |T| * (|T| - 1)`. Proof: an ordered pair of distinct points spans exactly one
  line, so counting ordered pairs gives `2 t2 + 12 t4 ≤ |T| (|T| - 1)`, where `tk` is the number
  of lines with exactly `k` points; Melchior's inequality gives `t4 ≤ t2`, and `|A| ≤ t4`.
- `H2`: the same anchor-disjoint sparsity statement as the parent, now only for `s ≥ 8`.

`main` treats `s = 7` with `H1` (taking `N = 5`, so that `14 |A| ≤ |T| (|T| - 1) < |T|^2`) and
passes every `s ≥ 8` to `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Melchior-strengthened pair-counting bound: with at least five points and no five collinear,
any family of four-point lines has at most `|T| (|T| - 1) / 14` members. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    14 * A.card ≤ T.card * (T.card - 1)

/-- Anchor-disjoint quadratic rich-line sparsity for all densities `s ≥ 8`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 8 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 s C hs
  by_cases hs8 : 8 ≤ s
  · exact h2 s C hs8
  · have hs7 : s = 7 := by omega
    subst hs7
    refine ⟨5, fun T B hN hnc _ _ _ _ A hA => ?_⟩
    have h14 : 14 * A.card ≤ T.card * (T.card - 1) :=
      h1 T A hN hnc (fun L hL => (hA L hL).1)
    have hlt : T.card * (T.card - 1) < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [pow_two]
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1
