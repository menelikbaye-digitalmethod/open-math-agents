import OMAReductions.R_oeis_a070542_R1

theorem OMA.solution : OMA.R_oeis_a070542_R1.H1 := by
  rintro n (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> refine ⟨by norm_num, ?_⟩ <;>
  rintro ⟨p, q, hp, hq, hne, hpd, hqd, h⟩ <;>
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial] at hpd hqd <;>
  have := Nat.le.intro h <;> obtain rfl := Nat.eq_sub_of_add_eq' h <;>
  interval_cases p <;> norm_num at *
