import OMAStatements.S_oeis_a134449

open OMA.S_oeis_a134449 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a134449.main := by
  have ev (s n : ℕ) :
      ∑ i ∈ range n, (-1 : ℤ) ^ (i * (2 * s)) * ((i * (2 * s) : ℕ) : ℤ) = s * n * (n - 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      simp [neg_one_pow_eq_ite, parity_simps]
      ring
  have od (s t : ℕ) : ∑ i ∈ range (2 * t + 1), (-1 : ℤ) ^ (i * (2 * s + 1)) *
      ((i * (2 * s + 1) : ℕ) : ℤ) = t * (2 * s + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [mul_add_one, sum_range_succ, sum_range_succ, ih]
      simp [neg_one_pow_eq_ite, parity_simps]
      ring
  have key (k : ℕ) : 16 * a (2 * k) = (2 * k : ℤ) ^ 4 + 4 * (2 * k : ℤ) ^ 3 - 2 * (2 * k : ℤ) ^ 2 -
      4 * (2 * k : ℤ) ∧ 16 * a (2 * k + 1) = (2 * k + 1 : ℤ) ^ 4 - 1 := by
    induction k with
    | zero => simp [a, row, sum_range_succ]
    | succ k ih =>
      have h1 : a (2 * (k + 1)) = a (2 * k + 1) + row (2 * (k + 1)) := sum_range_succ _ _
      have h2 : a (2 * (k + 1) + 1) = a (2 * (k + 1)) + row (2 * (k + 1) + 1) :=
        sum_range_succ _ _
      have r1 : row (2 * (k + 1)) = _ := ev (k + 1) _
      have r2 : row (2 * (k + 1) + 1) = _ := od (k + 1) _
      push_cast at *
      exact ⟨by linear_combination 16 * h1 + ih.2 + 16 * r1,
        by linear_combination 16 * h2 + 16 * h1 + ih.2 + 16 * r1 + 16 * r2⟩
  rintro n -
  constructor <;> rintro ⟨k, rfl⟩
  · rw [← two_mul]
    push_cast
    exact (key k).1
  · push_cast
    exact (key k).2
