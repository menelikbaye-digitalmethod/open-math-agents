import OMAStatements.S_oeis_a163250

theorem f : ∀ n, n^2+4*n+8 ≤ Nat.fib (n+6) ∧ (n+1)^2+4*(n+1)+8 ≤ Nat.fib (n+7)
  | 0 => by decide
  | n+1 => ⟨(f n).2, by rw [show n+1+7 = n+6+2 by rfl, Nat.fib_add_two]; nlinarith [f n]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  rintro (_|_|_|m) h
  all_goals simp [OMA.S_oeis_a163250.a] at *
  have := f m; have := f (m+1)
  rw [show m+3+6 = m+7+2 by rfl, Nat.fib_add_two]
  ring_nf at *
  omega
