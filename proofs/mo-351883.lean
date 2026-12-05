import OMAStatements.S_mo_351883

open OMA.S_mo_351883

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_mo_351883.main := by
  intro a _ h
  have step (n k : ℕ) : a (n+1) (k+1) = (n : ℝ) * a n (k+1) + a n k := by
    cases n with
    | zero => simpa using h 0 k
    | succ n =>
      rw [h (n+1) k, sum_range_succ, h n k, mul_sum]
      congr 1
      · apply sum_congr rfl
        intro i hi
        rw [Nat.factorial_succ, Nat.cast_mul]
        push_cast
        ring
      · simp only [div_self (by positivity : (↑(n+1).factorial : ℝ) ≠ 0), one_mul]
  let t (j : ℕ) : PowerSeries ℝ := C (j : ℝ) + X
  let b (i : ℕ) : PowerSeries ℝ := C (a (i+1) 0 - i * a i 0)
  have row (n : ℕ) : PowerSeries.mk (a (n+1)) = t n * PowerSeries.mk (a n) + b n := by
    ext k
    cases k with
    | zero => simp [t, b, add_mul]
    | succ k => simpa only [t, b, add_mul, map_add, coeff_C_mul, coeff_succ_X_mul, coeff_C, coeff_mk, Nat.succ_ne_zero, if_false, add_zero] using step n k
  change ∀ n, PowerSeries.mk (a n) =
    (∏ j ∈ range n, t j) * PowerSeries.mk (a 0) +
      ∑ i ∈ range n, b i * ∏ j ∈ Ico (i+1) n, t j
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [row, ih, prod_range_succ, sum_range_succ, mul_add, mul_sum]
    simp only [Ico_self, prod_empty, mul_one]
    have hs : ∀ i ∈ range n, t n * (b i * ∏ j ∈ Ico (i+1) n, t j) =
        b i * ∏ j ∈ Ico (i+1) (n+1), t j := by
      intro i hi
      rw [prod_Ico_succ_top (mem_range.mp hi)]
      ring
    rw [sum_congr rfl hs]
    ring
