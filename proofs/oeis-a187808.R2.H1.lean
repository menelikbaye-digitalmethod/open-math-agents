import OMAReductions.R_oeis_a187808_R2
import Mathlib

open OMA.S_oeis_a187808
/-! The finite range `≤ 500`, case by case with explicit witnesses (primality by `norm_num`). -/

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_oeis_a187808_R2.H1 := by

  constructor
  · intro n hn hN
    unfold a
    interval_cases n
    · exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨34, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨34, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨113, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨74, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨167, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨193, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨167, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨127, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨52, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨253, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨113, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨64, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨29, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨77, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨20, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨19, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨32, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨55, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨8, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨49, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨47, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨10, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨119, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨85, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨223, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨28, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨5, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨283, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨13, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨73, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨14, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨115, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨43, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨22, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨97, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨67, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨38, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨17, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨193, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨50, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨4, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨35, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨25, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨53, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
    · exact Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by norm_num), by norm_num, by norm_num, by norm_num⟩⟩
  · intro n hn hN hS
    interval_cases n
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact absurd (by decide) hS
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact absurd (by decide) hS
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact absurd (by decide) hS
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨98, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨118, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨77, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨88, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨85, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨157, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨97, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨50, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
