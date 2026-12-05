import OMAStatements.S_oeis_a280607

/-! Disproof of the conjecture package of A280607 (Colin Barker, Jan 07 2017).
The closed form (claimed for n > 3) gives a(4) = 10001, a(5) = 100111, a(6) = 1000001, and the automaton
gives a(3) = 111, so the recurrence claimed for n > 4 would need
1000001 = 10 * 100111 + 10001 - 10 * 111 = 1010001 at n = 6. -/

open OMA.S_oeis_a280607 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a280607.main) := by
  rintro ⟨hc, hr⟩
  have h6 := hr 6 (by norm_num)
  have c4 := hc 4 (by norm_num)
  have c5 := hc 5 (by norm_num)
  have c6 := hc 6 (by norm_num)
  have h3 : a 3 = 111 := by decide
  have h3' : (a 3 : ℚ) = 111 := by exact_mod_cast h3
  norm_num at h6 c4 c5 c6
  linarith
