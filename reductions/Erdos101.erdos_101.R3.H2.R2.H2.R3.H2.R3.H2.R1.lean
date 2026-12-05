import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Melchior plus pair counting settles the densities `s ≤ 3` for `Erdos101.R3.H2.R2.H2.R3.H2.R3.H2`

The parent core forbids, for every `s > 0`, a linear-size subconfiguration `U ⊆ T` with
`|T| ≤ 4 s |U|` carrying an anchor-disjoint family `L` of four-point lines of `U` with
`|T|^2 ≤ 4 s |L|` and linear minimum degree.

- `H1` (proved in a companion pull request): for a finite planar set `U` with at least five
  points and no five collinear, every family `L` of four-point lines of `U` satisfies
  `14 * |L| ≤ |U| * (|U| - 1)`. Proof: an ordered pair of distinct points spans exactly one
  line, so counting ordered pairs gives `2 t2 + 12 t4 ≤ |U| (|U| - 1)`, where `tk` is the number
  of lines with exactly `k` points; Melchior's inequality gives `t4 ≤ t2`, and `|L| ≤ t4`.
- `H2`: the same core impossibility statement as the parent, now only for `s ≥ 4`.

`main` treats `1 ≤ s ≤ 3` with `H1`: taking `N = 60`, the bound `|T| ≤ 12 |U|` forces
`|U| ≥ 5`, `U` inherits no five collinear from `T`, and then
`14 |L| ≤ |U| (|U| - 1) < |T|^2 ≤ 12 |L|` is impossible. Every `s ≥ 4` goes to `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Melchior-strengthened pair-counting bound: with at least five points and no five collinear,
any family of four-point lines has at most `|T| (|T| - 1) / 14` members. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    5 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    14 * A.card ≤ T.card * (T.card - 1)

/-- Anchor-disjoint core impossibility under clean-anchor deletion sparsity, for `s ≥ 4`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H2 := by
  intro h1 h2 s C hs
  by_cases hs4 : 4 ≤ s
  · exact h2 s C hs4
  · refine ⟨60, fun T B hN hnc _ _ _ _ => ?_⟩
    rintro ⟨U, L, hUT, hTU, hTL, hL, _⟩
    have hU12 : T.card ≤ 12 * U.card :=
      hTU.trans (Nat.mul_le_mul_right U.card (by omega))
    have hL12 : T.card ^ 2 ≤ 12 * L.card :=
      hTL.trans (Nat.mul_le_mul_right L.card (by omega))
    have hU5 : 5 ≤ U.card := by omega
    have hncU : NonCollinearFor 5 (U : Set ℝ²) :=
      NonCollinearFor.subset (Finset.coe_subset.mpr hUT) hnc
    have h14 : 14 * L.card ≤ U.card * (U.card - 1) :=
      h1 U L hU5 hncU (fun l hl => (hL l hl).1)
    have hUle : U.card ≤ T.card := Finset.card_le_card hUT
    have hm : U.card * (U.card - 1) ≤ T.card * (T.card - 1) :=
      Nat.mul_le_mul hUle (by omega)
    have hlt : T.card * (T.card - 1) < T.card * T.card :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [pow_two] at hL12
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1
