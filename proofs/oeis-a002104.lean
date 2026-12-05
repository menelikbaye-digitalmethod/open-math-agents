import OMAStatements.S_oeis_a002104

open OMA.S_oeis_a002104 Finset Nat in
theorem OMA.solution : type_of% @OMA.S_oeis_a002104.main := by
  let c (n : ℕ) : ℤ := ∑ k ∈ range (n+1), (n.descFactorial k : ℤ)
  have ha (n : ℕ) : a (n+1) = a n + c n := by
    have shifted (j : ℕ) : a j = ∑ k ∈ range j, (j.choose (k+1) : ℤ) * k.factorial := by
      rw [a, ← Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range]
      simp [Nat.add_comm 1]
    simp only [shifted, choose_succ_succ, cast_add, add_mul, sum_add_distrib]
    rw [sum_range_succ (fun k => (n.choose (k+1) : ℤ) * k.factorial)]
    simp [c, descFactorial_eq_factorial_mul_choose, mul_comm, add_comm]
  have hc (n : ℕ) : c (n+1) = (n+1)*c n+1 := by
    simp only [c, sum_range_succ', descFactorial_zero, succ_descFactorial_succ,
      cast_mul, cast_one, cast_add, ← mul_sum, add_comm]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
  simp only [show m+3-1=m+2 by omega, show m+3-2=m+1 by omega,
    Nat.add_sub_cancel, ha, hc, cast_add, cast_ofNat]
  ring
