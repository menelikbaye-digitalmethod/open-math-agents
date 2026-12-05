import OMAReductions.R_mo_417511_R1

-- Step mo-417511.R1.H1: hypothesis H1 of reduction mo-417511.R1
-- Credit: @uchiha-asha
-- H1 := ∀ n : ℕ, 4 ≤ n → Even n → ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ n.totient ≤ m.totient

theorem t2 (k : ℕ) : (2 * k).totient ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | h
    · rcases j.eq_zero_or_pos with rfl | hj
      · simp
      rw [Nat.totient_two_mul_of_even ⟨j, rfl⟩, ← two_mul]
      have := ih j (by omega)
      omega
    · exact (Nat.totient_two_mul_of_odd h).trans_le (Nat.totient_le k)

theorem OMA.solution : OMA.R_mo_417511_R1.H1 := by
  intro n hn ⟨k, hk⟩
  obtain ⟨p, hp, hkp, hpk⟩ := Nat.exists_prime_lt_and_le_two_mul k (by omega)
  refine ⟨p, hp.one_lt.le, ?_, ?_⟩
  · by_contra h
    have := hp.eq_one_or_self_of_dvd 2 ⟨k, by omega⟩
    omega
  · rw [Nat.totient_prime hp, show n = 2 * k by omega]
    have := t2 k
    omega
