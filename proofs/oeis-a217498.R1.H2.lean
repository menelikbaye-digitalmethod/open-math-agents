import OMAReductions.R_oeis_a217498_R1
theorem OMA.solution : OMA.R_oeis_a217498_R1.H2 := fun n _ h _ => by
  have := Nat.mod_lt n three_pos
  interval_cases e : n % 3 <;> simp [OMA.S_oeis_a217498.f, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, e] at h
