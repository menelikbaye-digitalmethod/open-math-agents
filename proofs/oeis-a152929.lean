import OMAStatements.S_oeis_a152929

open OMA.S_oeis_a152929 in
theorem k : ∀ n, 2 * a (n+1) = 163 * (Nat.fib (n+1) : ℤ) + 63 * lucas (n+1) ∧ 2 * a (n+2) = 163 * (Nat.fib (n+2) : ℤ) + 63 * lucas (n+2)
  | 0 => by decide
  | n+1 => ⟨(k n).2, by have := k n; simp only [a, lucas, Nat.fib_add_two] at *; push_cast at *; omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a152929.main := by
  rintro (_|m) h
  · omega
  · exact (k m).1
