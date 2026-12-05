import OMAReductions.R_oeis_a057368_R1_H3_R1
import Mathlib

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H3_R1.H1 := by
  intro n hp h4 h5
  have h2 := hp.two_le
  interval_cases n
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨58, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨36, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · omega
  · omega
  · omega
  · exact absurd hp (by norm_num)
  · omega
  · omega
  · omega
