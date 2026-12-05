import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Split the positive-slope case by the size of the slope. A line in `L'` with positive slope either
has slope below one (`H1`), above one (`H2`) or exactly one (`H3`): if no pair of distinct points
on it has `(Δy)^2 < (Δx)^2` and none has `(Δx)^2 < (Δy)^2`, then every pair has `(Δy)^2 = (Δx)^2`.
By pigeonhole one of the three subfamilies keeps a third of `L'`, so it satisfies
`3 * T.card ^ 2 ≤ 96 * s * L_i.card`. `H3` (all lines parallel to the diagonal) is elementary:
such lines are pairwise disjoint and each carries four points of `U`.
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @idyllize

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

private def BaseSetup (s C : ℕ) (T B U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) : Prop :=
  NonCollinearFor 5 (T : Set ℝ²) ∧ B ⊆ T ∧ 3 ≤ B.card ∧ B.card ^ 2 ≤ C * T.card ∧
  8 * B.card ≤ T.card ∧ T.card ≤ 8 * ((T \ B) \ U).card ∧
  (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) ∧
  (∀ G ⊆ B, let U0 := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
      a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
    (∀ l ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ l).filter (fun p => p ∉ U0)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = l) →
    T.card ^ 2 ≤ s * U0.card ^ 2) ∧
  U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧ 4 * U.card ≤ 3 * T.card ∧
  3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
  ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
  T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
  12 * L.card ≤ U.card * (U.card - 1) ∧
  (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
  (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

/-- Positive slope below one. -/
def H1 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    ¬ ∃ (U : Finset ℝ²) (L L' : Finset (AffineSubspace ℝ ℝ²)),
      BaseSetup s C T B U L ∧ L' ⊆ L ∧ 3 * T.card ^ 2 ≤ 96 * s * L'.card ∧
      ∀ l ∈ L', (∀ p ∈ l, ∀ q ∈ l, p ≠ q → 0 < (q 1 - p 1) * (q 0 - p 0)) ∧
        ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 1 - p 1) ^ 2 < (q 0 - p 0) ^ 2

/-- Positive slope above one. -/
def H2 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    ¬ ∃ (U : Finset ℝ²) (L L' : Finset (AffineSubspace ℝ ℝ²)),
      BaseSetup s C T B U L ∧ L' ⊆ L ∧ 3 * T.card ^ 2 ≤ 96 * s * L'.card ∧
      ∀ l ∈ L', (∀ p ∈ l, ∀ q ∈ l, p ≠ q → 0 < (q 1 - p 1) * (q 0 - p 0)) ∧
        ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 0 - p 0) ^ 2 < (q 1 - p 1) ^ 2

/-- Slope exactly one (all lines parallel to the diagonal). -/
def H3 : Prop :=
  ∀ s C : ℕ, 6 ≤ s → 1 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    ¬ ∃ (U : Finset ℝ²) (L L' : Finset (AffineSubspace ℝ ℝ²)),
      BaseSetup s C T B U L ∧ L' ⊆ L ∧ 3 * T.card ^ 2 ≤ 96 * s * L'.card ∧
      ∀ l ∈ L', (∀ p ∈ l, ∀ q ∈ l, p ≠ q → 0 < (q 1 - p 1) * (q 0 - p 0)) ∧
        ∀ p ∈ l, ∀ q ∈ l, p ≠ q → (q 1 - p 1) ^ 2 = (q 0 - p 0) ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 s C hs hC
  obtain ⟨N1, hN1⟩ := h1 s C hs hC
  obtain ⟨N2, hN2⟩ := h2 s C hs hC
  obtain ⟨N3, hN3⟩ := h3 s C hs hC
  refine ⟨max N1 (max N2 N3), ?_⟩
  intro T B hTN hex
  obtain ⟨U, L, L', hbase, hsub, hcard, hpos⟩ := hex
  have hT1 : N1 ≤ T.card := le_trans (le_max_left _ _) hTN
  have hT2 : N2 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTN
  have hT3 : N3 ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTN
  let L1 := L'.filter (fun l : AffineSubspace ℝ ℝ² =>
    ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 1 - p 1) ^ 2 < (q 0 - p 0) ^ 2)
  let L2 := L'.filter (fun l : AffineSubspace ℝ ℝ² =>
    ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 0 - p 0) ^ 2 < (q 1 - p 1) ^ 2)
  let L3 := L'.filter (fun l : AffineSubspace ℝ ℝ² =>
    ∀ p ∈ l, ∀ q ∈ l, p ≠ q → (q 1 - p 1) ^ 2 = (q 0 - p 0) ^ 2)
  have hcov : L' ⊆ L1 ∪ L2 ∪ L3 := by
    intro l hl
    simp only [L1, L2, L3, Finset.mem_union, Finset.mem_filter]
    by_cases ha : ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 1 - p 1) ^ 2 < (q 0 - p 0) ^ 2
    · exact Or.inl (Or.inl ⟨hl, ha⟩)
    · by_cases hb : ∃ p ∈ l, ∃ q ∈ l, p ≠ q ∧ (q 0 - p 0) ^ 2 < (q 1 - p 1) ^ 2
      · exact Or.inl (Or.inr ⟨hl, hb⟩)
      · refine Or.inr ⟨hl, fun p hp q hq hpq => ?_⟩
        push_neg at ha hb
        exact le_antisymm (hb p hp q hq hpq) (ha p hp q hq hpq)
  have hle : L'.card ≤ L1.card + L2.card + L3.card := by
    have e1 := Finset.card_le_card hcov
    have e2 := Finset.card_union_le (L1 ∪ L2) L3
    have e3 := Finset.card_union_le L1 L2
    omega
  have hscale : ∀ M : ℕ, L'.card ≤ 3 * M → 3 * T.card ^ 2 ≤ 96 * s * M := by
    intro M hM
    calc 3 * T.card ^ 2 ≤ 32 * s * L'.card := hcard
      _ ≤ 32 * s * (3 * M) := Nat.mul_le_mul_left _ hM
      _ = 96 * s * M := by ring
  by_cases c1 : L'.card ≤ 3 * L1.card
  · exact hN1 T B hT1 ⟨U, L, L1, hbase, (Finset.filter_subset _ _).trans hsub, hscale _ c1,
      fun l hl => ⟨hpos l (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩⟩
  by_cases c2 : L'.card ≤ 3 * L2.card
  · exact hN2 T B hT2 ⟨U, L, L2, hbase, (Finset.filter_subset _ _).trans hsub, hscale _ c2,
      fun l hl => ⟨hpos l (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩⟩
  have c3 : L'.card ≤ 3 * L3.card := by omega
  exact hN3 T B hT3 ⟨U, L, L3, hbase, (Finset.filter_subset _ _).trans hsub, hscale _ c3,
    fun l hl => ⟨hpos l (Finset.mem_filter.1 hl).1, (Finset.mem_filter.1 hl).2⟩⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
