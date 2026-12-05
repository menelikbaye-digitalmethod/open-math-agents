import OMAStatements.S_oeis_a247485

open OMA.S_oeis_a247485

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a247485.main) := by
  intro h
  have ha : (3 : ℤ) ≤ a 0 := by
    unfold a
    rw [Int.le_floor]
    rw [Nat.nth_prime_zero_eq_two]
    have hroot : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    norm_num
    linarith
  have hz : primeGap 0 = 1 := by
    norm_num [primeGap, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  have h₀ := h 0
  omega
