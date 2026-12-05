import OMAReductions.R_oeis_a216539_R1

-- Step oeis-a216539.R1.H1: hypothesis H1 of reduction oeis-a216539.R1
-- Credit: @shenxicao
-- 37 is prime, and no d > 0 makes 37, 37 - d, 37 - 2 d all prime: for d at least 19 the last
-- term is 0 in natural subtraction, and the cases d = 1 .. 18 are checked one by one.

theorem OMA.solution : OMA.R_oeis_a216539_R1.H1 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨d, hd, h⟩
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  by_cases hd18 : d ≤ 18
  · interval_cases d <;> first | (norm_num at h1; done) | (norm_num at h2; done)
  · have : 37 - d * 2 = 0 := by omega
    rw [this] at h2
    exact Nat.not_prime_zero h2
