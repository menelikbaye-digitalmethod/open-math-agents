import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1

/-!
Proof of `OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H3`: for a set `B` containing `0`, the
`3`-fold sumset is contained in every `k`-fold sumset with `k ≥ 3`, since `k = 3 + (k - 3)` and
`0 ∈ (k - 3) • B`. Hence bounded gaps in `3 • B` give bounded gaps in `k • B` with the same gap.

Credit: @joe-salamy-2
-/

open AdditiveCombinatorics Filter Real Set
open scoped Pointwise

namespace OMARelGapBook

lemma zero_mem_nsmul {B : Set ℕ} (h0 : 0 ∈ B) : ∀ k : ℕ, 0 ∈ k • B
  | 0 => by simp
  | k + 1 => by
      rw [succ_nsmul]
      exact ⟨0, zero_mem_nsmul h0 k, 0, h0, by simp⟩

end OMARelGapBook

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H2_R1.H3 := by
  intro B d h0 hgaps k hk n
  obtain ⟨m, hmn, hm, hnear⟩ := hgaps n
  refine ⟨m, hmn, ?_, hnear⟩
  rw [show k = 3 + (k - 3) by omega, add_nsmul]
  exact ⟨m, hm, 0, OMARelGapBook.zero_mem_nsmul h0 (k - 3), by simp⟩

