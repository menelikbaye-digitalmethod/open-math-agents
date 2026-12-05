import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3

/-!
# Linear-Minimum-Degree Four-Point Line Core Extraction for `Erdos101.R3.H2.R2.H2.R3.H2.R3`

To rule out an anchor-disjoint family `A` of four-point lines of `T` satisfying
`T.card ^ 2 ≤ 2 * s * A.card`, we factor out the combinatorial core-extraction step:

1. `H1` (iterative minimum-degree core extraction): any family `A` of four-point lines of `T`
   with `T.card ^ 2 ≤ m * A.card` (`0 < m`) admits a linear-size subconfiguration `U ⊆ T`
   (`T.card ≤ 2 * m * U.card`) and a dense subfamily `L ⊆ A` (`T.card ^ 2 ≤ 2 * m * L.card`)
   of four-point lines in `U` such that every point of `U` lies on at least `T.card / (2 * m)`
   lines of `L`.
2. `H2` (open geometric core): sufficiently large anchor-generated configurations `(T, B)`
   satisfying the clean-anchor deletion sparsity hypothesis admit no such linear-size,
   linear-minimum-degree anchor-disjoint four-point line core.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Iterative minimum-degree core extraction for any dense finite family of four-point lines. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    T.card ^ 2 ≤ m * A.card →
    ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ L ⊆ A ∧ T.card ≤ 2 * m * U.card ∧ T.card ^ 2 ≤ 2 * m * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, T.card ≤ 2 * m * (L.filter (p ∈ ·)).card)

/-- Anchor-disjoint core impossibility under clean-anchor deletion sparsity. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3.H2 := by
  intro hCore hSparse s C hs
  obtain ⟨N, hN⟩ := hSparse s C hs
  refine ⟨N, fun T B hT hnc hBT hB hgen hdel A hA => ?_⟩
  by_contra hdense
  push Not at hdense
  have hm : 0 < 2 * s := by omega
  obtain ⟨U, L, hUT, hLA, hUcard, hLcard, hL4, hdeg⟩ :=
    hCore (2 * s) hm T A (fun l hl => (hA l hl).1) hdense
  have h4sU : T.card ≤ 4 * s * U.card := by
    have : 2 * (2 * s) * U.card = 4 * s * U.card := by ring
    omega
  have h4sL : T.card ^ 2 ≤ 4 * s * L.card := by
    have : 2 * (2 * s) * L.card = 4 * s * L.card := by ring
    omega
  have h4sdeg : ∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card := by
    intro p hp
    have := hdeg p hp
    have heq : 2 * (2 * s) * (L.filter (p ∈ ·)).card = 4 * s * (L.filter (p ∈ ·)).card := by ring
    omega
  exact hN T B hT hnc hBT hB hgen hdel
    ⟨U, L, hUT, h4sU, h4sL, fun l hl => ⟨hL4 l hl, (hA l (hLA hl)).2⟩, h4sdeg⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
