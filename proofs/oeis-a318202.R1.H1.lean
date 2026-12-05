import OMAReductions.R_oeis_a318202_R1
-- Step oeis-a318202.R1.H1: hypothesis H1 of reduction oeis-a318202.R1
-- Credit: @muhuuh

/-!
A finite check: every prime `11 ≤ p ≤ 400` is an explicit sum of three twin primes;
the other values are not prime (all facts by `norm_num`).
-/

theorem OMA.solution : OMA.R_oeis_a318202_R1.H1 := by
  intro p hp hprime h11
  interval_cases p
  · exact ⟨3, 3, 5, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 7, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 11, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 13, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 17, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 19, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 17, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 31, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 31, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 29, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 41, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 43, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 13, 43, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 17, 41, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 61, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 61, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 59, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 73, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 73, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 13, 73, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨5, 19, 73, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨11, 17, 73, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 71, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 101, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 103, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 107, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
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
  · exact ⟨3, 17, 107, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 19, 109, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 31, 103, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 107, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 139, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 137, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 151, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 149, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 13, 151, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 19, 151, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 73, 103, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 149, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 181, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 179, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 191, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 193, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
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
  · exact ⟨3, 11, 197, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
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
  · exact ⟨3, 29, 191, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 31, 193, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 197, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 227, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 229, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 227, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 241, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 13, 241, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 19, 241, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 73, 193, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 239, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 271, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 271, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 11, 269, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 283, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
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
  · exact ⟨3, 107, 197, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 109, 199, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 281, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 311, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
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
  · exact ⟨3, 17, 311, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 107, 227, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 31, 313, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 107, 239, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 3, 347, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 7, 349, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 17, 347, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 59, 311, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 29, 347, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 31, 349, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 73, 313, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact ⟨3, 197, 197, (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), (by unfold OMA.S_oeis_a318202.Twin; norm_num), by norm_num⟩
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
  · exact absurd hprime (by norm_num)
