import OMAStatements.S_oeis_a139262

open OMA.S_oeis_a139262 in
theorem OMA.solution : type_of% @OMA.S_oeis_a139262.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have c (j : ℕ) : ((j:ℤ)+1) * (j+1).centralBinom = 2*(2*j+1)*j.centralBinom :=
    mod_cast Nat.succ_mul_centralBinom_succ j
  have h (j : ℕ) : 2 * a j = (j+1) * j.centralBinom - 4^j := by
    rcases j with _ | j
    · simp [a]
    · obtain ⟨c, hc⟩ := Nat.two_dvd_centralBinom_succ j
      exact Int.mul_ediv_cancel' ⟨(j+2)*c - 2*4^j, by rw [hc, pow_succ]; push_cast; ring⟩
  grind
