import OMAStatements.S_oeis_a259458

open OMA.S_oeis_a259458 PowerSeries

private lemma rf_factorial (m n : ℕ) :
    rf ((m + 1 : ℕ) : ℚ) n = ((m + n).factorial : ℚ) / m.factorial := by
  have h : rf ((m + 1 : ℕ) : ℚ) n = ((m + 1).ascFactorial n : ℚ) := by
    simp [rf, Nat.ascFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_add]
  rw [h, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast Nat.factorial_mul_ascFactorial m n

theorem OMA.solution : type_of% @OMA.S_oeis_a259458.main := by
  congr 1
  funext n
  have h5 : rf 5 n = ((n + 4).factorial : ℚ) / 24 := by
    simpa [Nat.add_comm, show (4 : ℕ).factorial = 24 by decide] using rf_factorial 4 n
  have h3 : rf 3 n = ((n + 2).factorial : ℚ) / 2 := by
    simpa [Nat.add_comm, show (2 : ℕ).factorial = 2 by decide] using rf_factorial 2 n
  rw [h5, h3]
  unfold a
  rw [Nat.factorial_succ (n + 3), Nat.factorial_succ (n + 2),
    Nat.factorial_succ (n + 1), Nat.factorial_succ n]
  push_cast
  field_simp <;> ring
