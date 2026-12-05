import OMAStatements.S_oeis_a379427

open OMA.S_oeis_a379427

lemma P (k n : ℕ) (h : Nat.count Nat.Prime n + 1 = k := by decide) (p : n.Prime := by decide) :
    prime k = n := h ▸ Nat.nth_count p

theorem OMA.solution : type_of% @OMA.S_oeis_a379427.main := by
  intro m _ h
  have a := h 1; have b := h 2; have c := h 5; have e := h 7
  simp [P 1 2, P 2 3, P 3 5, P 5 11, P 6 13, P 7 17, P 8 19] at a b c e
  have d := @Nat.Prime.eq_one_or_self_of_dvd
  have := d a 3; have := d a 5; have := d b 2; have := d b 5; have := d c 3; have := d c 5
  have := d e 5; have := m.mod_lt (by norm_num : 30 > 0)
  interval_cases h : m % 30 <;> omega
