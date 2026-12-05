import OMAReductions.R_oeis_a214495_R1

/-!
# Proof of `oeis-a214495.R1.H1`: finite twin-prime witnesses for `1 ≤ n ≤ 8`

For each `n ∈ {1, ..., 8}`, we exhibit an explicit positive integer `k` such that
`(3^n - k) * 3^n - 1` and `(3^n - k) * 3^n + 1` are both prime:
`k = 1, 1, 11, 19, 7, 1, 23, 31` respectively.
-/

theorem OMA.solution : OMA.R_oeis_a214495_R1.H1 := by
  intro n hn hpos
  interval_cases n
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
