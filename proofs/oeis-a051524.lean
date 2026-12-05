import OMAStatements.S_oeis_a051524
open OMA.S_oeis_a051524 in
theorem OMA.solution : type_of% @OMA.S_oeis_a051524.main := by
  have h n : 0 ≤ (-1) ^ n * T n 0 ∧ 0 ≤ (-1) ^ (n + 1) * T n 1 := by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      cases ih
      simp only [T, pow_succ] at *
      constructor <;> nlinarith
  have e n : a n = (-1) ^ (n + 1) * T n 1 := by
    rw [a, ← abs_of_nonneg (h n).2]
    simp [abs_mul]
  intro n
  simp only [e, T, pow_succ]
  grind
