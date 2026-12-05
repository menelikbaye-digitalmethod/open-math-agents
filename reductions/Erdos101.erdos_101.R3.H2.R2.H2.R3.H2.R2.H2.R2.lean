import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Linear-minimum-degree four-point-line core extraction for Erdos101.R3.H2.R2.H2.R3.H2.R2.H2

For densities s >= 7, ruling out an anchor-disjoint family A of four-point lines of T with
T.card ^ 2 <= 2 * s * A.card reduces via iterative minimum-degree peeling:
- H1: Any family A of four-point lines of T satisfying T.card ^ 2 <= m * A.card (0 < m)
  contains a linear-size subconfiguration U <= T (T.card <= 2 * m * U.card) and a dense
  subfamily L <= A (T.card ^ 2 <= 2 * m * L.card) of four-point lines in U such that every
  point of U lies on at least T.card / (2 * m) lines of L.
- H2: No sufficiently large anchor-generated configuration (T, B) satisfying the deletion
  sparsity hypothesis admits such an anchor-disjoint linear-minimum-degree core for s >= 7.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2

open EuclideanGeometry Finset
open scoped Classical

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ l ∈ A, l ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    T.card ^ 2 ≤ m * A.card →
    ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ L ⊆ A ∧ T.card ≤ 2 * m * U.card ∧ T.card ^ 2 ≤ 2 * m * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
      (∀ p ∈ U, T.card ≤ 2 * m * (L.filter (p ∈ ·)).card)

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
    ∀ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T → T.card ≤ 4 * s * U.card → T.card ^ 2 ≤ 4 * s * L.card →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) →
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card) →
      False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2.H2 := by
  intro hcore himp s C hs7
  obtain ⟨N, hN⟩ := himp s C hs7
  refine ⟨N, fun T B hTN hnc hBT hBC hgen hdel A hA => ?_⟩
  by_contra hnot
  have hge : T.card ^ 2 ≤ 2 * s * A.card := by omega
  obtain ⟨U, L, hUT, hLA, hTU, hTL, hL4, hdeg⟩ :=
    hcore (2 * s) (by omega) T A (fun l hl => (hA l hl).1) hge
  have h4 : 2 * (2 * s) = 4 * s := by ring
  rw [h4] at hTU hTL
  have hdeg' : ∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card := by
    intro p hp
    have := hdeg p hp
    rwa [h4] at this
  exact hN T B hTN hnc hBT hBC hgen hdel U L hUT hTU hTL
    (fun l hl => ⟨hL4 l hl, (hA l (hLA hl)).2⟩) hdeg'

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R2
