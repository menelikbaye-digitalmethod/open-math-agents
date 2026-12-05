import OMAStatements.S_oeis_a296159

open OMA.S_oeis_a296159

theorem T (m : ℕ) : a (m+5) = a (m+1) + m/2 + 2 - (m+1)/2%2 := by
  rw [a, a, show (m+5-1)/2 = m/2+1+1 by omega, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, Finset.sum_congr rfl fun i hi =>
    show i*((m+5-i)%2) = i*((m+1-i)%2) by have := Finset.mem_Icc.1 hi; congr 1; omega,
    show (m+5-(m/2+1+1))%2 = 1 - (m+5-(m/2+1))%2 by omega]
  rcases Nat.mod_two_eq_zero_or_one (m+5-(m/2+1)) with h|h <;> rw [h] <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a296159.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have := T (m+5); have := T (m+4); have := T (m+1); have := T m
  simp only [add_assoc, Nat.reduceAdd, Nat.reduceSubDiff] at *
  omega
