import OMAStatements.S_oeis_a266849

open OMA.S_oeis_a266849 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = 0) ∨ (t % 2 = 1 ∧ i ≠ 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 71 l c r = (c && !r || !l && !c) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma G (m : ℕ) : 9 * ∑ k ∈ range (m + 1), (10 : ℤ) ^ (m - k) = 10 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', mul_add]
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

lemma K (n : ℕ) :
    180 * (a n : ℤ) = (1 + (-1) ^ n) * 90 * 10 ^ n + (1 - (-1) ^ n) * (100 * 100 ^ n - 10 - 9 * 10 ^ n) := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_eq_single n (fun k _ hk => if_neg (by omega)) (by simp; omega), if_pos (by omega), h.neg_one_pow,
      show 2 * n - n = n by omega]
    ring
  · have h2 := Nat.odd_iff.mp h
    have e : (10 : ℤ) ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = (10 : ℤ) ^ (2 * n - k) -
        (if k = n + 1 then 10 ^ (n - 1) else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n - 1 by omega]; ring),
      sum_sub_distrib, sum_ite_eq', if_pos (by rw [mem_range]; omega), h.neg_one_pow,
      show (100 : ℤ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
    have := G (2 * n)
    rw [pow_succ] at this
    linarith

lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  show (a (m + 6) : ℤ) = 10101 * a (m + 4) - 1010100 * a (m + 2) + 1000000 * a m
  exact mul_left_cancel₀ (by norm_num : (180 : ℤ) ≠ 0)
    (by linear_combination K (m + 6) - 10101 * K (m + 4) + 1010100 * K (m + 2) - 1000000 * K m)

theorem OMA.solution : type_of% @OMA.S_oeis_a266849.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 110 ∧ a 2 = 100 ∧ a 3 = 1111011 ∧ a 4 = 10000 ∧
      a 5 = 11111101111 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
      F - (10101 : ℤ) • (F * X ^ 2) + (1010100 : ℤ) • (F * X ^ 4) - (1000000 : ℤ) • (F * X ^ 6) by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 110 * X - 10001 * X ^ 2 - 99 * X ^ 3 + 10000 * X ^ 4 - 110000 * X ^ 5 : ℤ⟦X⟧) =
      X ^ 0 + (110 : ℤ) • X ^ 1 - (10001 : ℤ) • X ^ 2 - (99 : ℤ) • X ^ 3 + (10000 : ℤ) • X ^ 4 -
        (110000 : ℤ) • X ^ 5 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [v]
  · have := R n (by omega)
    split_ifs <;> omega
