import OMAStatements.S_oeis_a072251

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution_aux (n : ℕ) :
    (3 : ℤ) ∣ (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) - 1 := by
  have h : (4 : ℤ) - 1 ∣ 4 ^ n - 1 ^ n := sub_dvd_pow_sub_pow 4 1 n
  obtain ⟨k, hk⟩ := h
  have h4 : (4 : ℤ) ^ n = 3 * k + 1 := by
    norm_num at hk
    linarith
  have h2 : (2 : ℤ) ^ (2 * n + 1) = 2 * 4 ^ n := by
    rw [pow_succ, pow_mul, mul_comm]
    norm_num
  refine ⟨2 * (23 - 6 * (n : ℤ)) * k + 15 - 4 * n, ?_⟩
  rw [h2, h4]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  have hd := OMA.solution_aux n
  unfold OMA.S_oeis_a072251.a
  have := Int.mul_ediv_cancel' hd
  linarith
