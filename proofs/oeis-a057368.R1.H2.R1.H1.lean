import OMAReductions.R_oeis_a057368_R1_H2_R1
import Mathlib


/-! Each `n ≤ 3000` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a057368_R1_H2_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨100, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨48, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨46, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨44, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨40, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨68, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨70, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨34, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨50, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨24, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨38, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨32, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨118, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨56, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨22, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨18, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨20, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨26, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨30, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨6, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨12, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨14, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨28, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨8, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨16, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨10, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨4, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exfalso; revert h0; decide
  · exfalso; exact h2 (by norm_num)
  · exfalso; revert h0; decide
