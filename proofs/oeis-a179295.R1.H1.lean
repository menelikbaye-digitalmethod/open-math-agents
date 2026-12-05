import OMAReductions.R_oeis_a179295_R1
-- Step oeis-a179295.R1.H1: hypothesis H1 of reduction oeis-a179295.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `p ≤ 400` has an explicit prime `q` with `p + q + 1` prime;
the other values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a179295_R1.H1 := by
  intro p hp hprime
  interval_cases p
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨29, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨23, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
