import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4

/-!
# High-degree core and anchor-pair lower bound for anchor-free sets

Reduce `OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4.H2` by eliminating the
ambient set `T` and peeling quantifier `G` in favor of the anchor-free set
`U = T \ B` together with an explicit finite set `L4` of four-point lines of
`U`, a high-degree core `U' ⊆ U`, and the quadratic anchor lower bound
`2 * U.card ≤ B.card * (B.card - 1)`.

1. `H1`: given `(T, B)` and `U = T \ B` satisfying the density and anchor-line
   conditions, extract `L4` and `U' ⊆ U` with `9 * U.card ≤ 2 * s * U'.card`,
   point degree at least `(3 / (2 * s)) * U.card` in `L4`, anchor-pair bound
   `2 * U.card ≤ B.card * (B.card - 1)`, and disjointness of `L4` from anchor
   joins.
2. `H2`: refute such anchor-generated high-degree four-point configurations on
   `(U, B, U', L4)` alone.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Extract the finite four-point line family `L4` of `U = T \ B`, a linear-size
high-degree subset `U' ⊆ U`, the quadratic anchor-pair bound, and disjointness
from anchor joins. -/
def H1 : Prop :=
  ∀ s : ℕ, 0 < s → ∀ T B : Finset ℝ², 2 ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∃ U' ⊆ U, ∃ L4 : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      3 * U.card ^ 2 ≤ 4 * s * L4.card ∧
      9 * U.card ≤ 2 * s * U'.card ∧
      (∀ p ∈ U', 3 * U.card ≤ 2 * s * (L4.filter (fun L => p ∈ L)).card) ∧
      2 * U.card ≤ B.card * (B.card - 1) ∧
      (∀ L ∈ L4, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → line[ℝ, a, b] ≠ L)

/-- Refutation of dense four-point line configurations on `(U, B, U', L4)` with
the high-degree core and anchor-pair bounds. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ U B U' : Finset ℝ²,
    ∀ L4 : Finset (AffineSubspace ℝ ℝ²), N ≤ U.card → Disjoint U B →
      NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) →
      B.card ^ 2 ≤ C * U.card → 2 * U.card ≤ B.card * (B.card - 1) →
      U' ⊆ U → (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      3 * U.card ^ 2 ≤ 4 * s * L4.card → 9 * U.card ≤ 2 * s * U'.card →
      (∀ p ∈ U', 3 * U.card ≤ 2 * s * (L4.filter (fun L => p ∈ L)).card) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
      (∀ L ∈ L4, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → line[ℝ, a, b] ≠ L) →
      (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      False

/-- Reduce `R4.H2` to the high-degree anchor-free configuration refutation. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4.H2 := by
  intro hextract hrefute s C hs
  obtain ⟨N, hN⟩ := hrefute s (2 * C) hs
  refine ⟨max 2 (2 * N), ?_⟩
  intro T B hT hnc _hm hBT hB2 _hgen _hpeel _hT4 U hTU hU4 hcap2 h4dist
  have h2T : 2 ≤ T.card := (le_max_left 2 (2 * N)).trans hT
  have h2N : 2 * N ≤ T.card := (le_max_right 2 (2 * N)).trans hT
  have hUN : N ≤ U.card := by omega
  have hdisj : Disjoint U B := disjoint_sdiff_self_left
  have hunion : U ∪ B = T := sdiff_union_of_subset hBT
  have hncUB : NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) := by
    rwa [hunion]
  have hB2U : B.card ^ 2 ≤ 2 * C * U.card := by
    calc
      B.card ^ 2 ≤ C * T.card := hB2
      _ ≤ C * (2 * U.card) := Nat.mul_le_mul_left C hTU
      _ = 2 * C * U.card := by ring
  obtain ⟨U', hU'sub, L4, hL4mem, hL4card, hU'card, hdeg, hBpair, hnoanc⟩ :=
    hextract s hs T B h2T hnc hBT hTU hU4 hcap2 h4dist
  exact hN U B U' L4 hUN hdisj hncUB hB2U hBpair hU'sub hL4mem hL4card hU'card
    hdeg hcap2 hnoanc h4dist

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3
