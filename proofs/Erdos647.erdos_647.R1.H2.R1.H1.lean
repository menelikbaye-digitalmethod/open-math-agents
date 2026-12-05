import OMAReductions.R_Erdos647_erdos_647_R1_H2_R1
import Mathlib

/-!
# Erdos647.erdos_647.R1.H2.R1.H1: the charging count

Every `n ∈ B` lies in the interval `[max L (m+T+1), min U (m + σ 0 m - 3)]` of some `m ≤ U`,
so `B` is covered by the union of these intervals and its size is at most the sum of their sizes.
-/

open ArithmeticFunction.sigma Finset

theorem OMA.solution : OMA.R_Erdos647_erdos_647_R1_H2_R1.H1 := by
  intro L U T B hB hm
  have hsub : B ⊆ (range (U + 1)).biUnion
      (fun m => Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3))) := by
    intro n hn
    obtain ⟨lo, hi⟩ := mem_Icc.mp (hB hn)
    obtain ⟨m, hmU, h1, h2⟩ := hm n hn
    rw [mem_biUnion]
    refine ⟨m, mem_range.mpr (by omega), mem_Icc.mpr ⟨max_le lo (by omega), le_min hi (by omega)⟩⟩
  calc B.card ≤ ((range (U + 1)).biUnion
      (fun m => Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3)))).card := card_le_card hsub
    _ ≤ ∑ m ∈ range (U + 1), (Icc (max L (m + T + 1)) (min U (m + σ 0 m - 3))).card :=
        card_biUnion_le
    _ = ∑ m ∈ range (U + 1), (min U (m + σ 0 m - 3) + 1 - max L (m + T + 1)) := by
        refine sum_congr rfl fun m _ => ?_
        rw [Nat.card_Icc]
