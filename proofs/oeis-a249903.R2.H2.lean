import OMAReductions.R_oeis_a249903_R2

-- Step oeis-a249903.R2.H2: hypothesis H2 of reduction oeis-a249903.R2
-- Credit: @loopstudioapp
-- If 3 does not divide n then 3 divides 2n + 1 or 2n - 1, which would force n = 1 or n = 2.

theorem OMA.solution : OMA.R_oeis_a249903_R2.H2 := by
  intro n hn hm hp
  by_contra h3
  have hr : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with hr | hr
  · have hd : 3 ∣ 2 * n + 1 := by omega
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  · have hd : 3 ∣ 2 * n - 1 := by omega
    rcases hm.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
