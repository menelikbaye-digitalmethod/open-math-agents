import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R2.H3.R1.H2.R1.H2: hypothesis H2 of the reduction
-- The regime 1 ≤ η is vacuous: W0 and W1 are disjoint subsets of S, each of size at least
-- |S|, which is impossible once |S| ≥ 1.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R2_H3_R1_H2_R1.H2 := by
  intro _ _ η hη h1
  refine ⟨0, 1, one_pos, 1, ?_⟩
  intro S W0 W1 W2 W3 hN hW0 hW1 _ _ hd01 _ _ _ _ _ _ _ h0c h1c _ _ B' _ _ _
  exfalso
  have hS : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hle : (S.card : ℝ) ≤ η * S.card := le_mul_of_one_le_left hS h1
  have a0 : S.card ≤ W0.card := by exact_mod_cast hle.trans h0c
  have a1 : S.card ≤ W1.card := by exact_mod_cast hle.trans h1c
  have hu : (W0 ∪ W1).card = W0.card + W1.card := Finset.card_union_of_disjoint hd01
  have hs : (W0 ∪ W1).card ≤ S.card := Finset.card_le_card (Finset.union_subset hW0 hW1)
  omega
