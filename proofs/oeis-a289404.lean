import OMAStatements.S_oeis_a289404

open OMA.S_oeis_a289404 PowerSeries

private lemma state_swap (t : ℕ) : ∀ x y : ℤ, state t y x = state t x y := by
  induction t with
  | zero => intro x y; simp [state, and_comm]
  | succ t ih =>
    intro x y; unfold state step
    rw [ih, ih (y - 1), ih (y + 1), ih y (x - 1), ih y (x + 1)]
    congr 1; omega

private lemma toNat_dec (p : Prop) [Decidable p] :
    (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

private lemma state_cone (t : ℕ) : ∀ x y : ℤ, t ≤ x.natAbs + y.natAbs →
    state t x y = decide (x.natAbs + y.natAbs = t) := by
  induction t with
  | zero =>
    intro x y _
    simp only [state, decide_eq_decide]
    omega
  | succ t ih =>
    intro x y h
    unfold state step
    rw [ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    simp only [toNat_dec]
    rw [if_neg (by omega)]
    by_cases he : x.natAbs + y.natAbs = t + 1
    · rw [decide_eq_true he]
      split_ifs <;> first | decide | omega
    · rw [decide_eq_false he, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      decide

private lemma state_diag (t : ℕ) (x : ℤ) : state t x x = decide (2 * x.natAbs ≤ t) := by
  induction t with
  | zero => simpa [two_mul] using state_cone 0 x x (Nat.zero_le _)
  | succ t ih =>
    by_cases h : 2 * x.natAbs ≤ t
    · have ht : state t x x = true := by rw [ih, decide_eq_true h]
      unfold state step
      rw [ht, state_swap t x (x - 1), state_swap t x (x + 1), decide_eq_true (by omega)]
      cases state t x (x - 1) <;> cases state t x (x + 1) <;> decide
    · rw [state_cone (t + 1) x x (by omega)]
      simp only [decide_eq_decide]
      omega

private lemma a_sum (n : ℕ) : a n = ∑ k ∈ Finset.range (n / 2 + 1), 10 ^ k := by
  unfold a
  have h1 : ∀ i ∈ Finset.range (n + 1),
      (state n ((i : ℤ) - n) ((i : ℤ) - n)).toNat * 10 ^ (n - i) =
      if n - i < n / 2 + 1 then 10 ^ (n - i) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [state_diag, toNat_dec]
    split_ifs <;> simp <;> omega
  rw [Finset.sum_congr rfl h1]
  have hr := Finset.sum_range_reflect (fun k => if k < n / 2 + 1 then 10 ^ k else 0) (n + 1)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at hr
  rw [hr, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  congr 1; ext k; simp; omega

private lemma a_rec2 (n : ℕ) : a (n + 2) = 10 * a n + 1 := by
  rw [a_sum, a_sum, show (n + 2) / 2 + 1 = (n / 2 + 1) + 1 by omega,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a289404.main := by
  have a0 : a 0 = 1 := by decide
  have a1 : a 1 = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - 10 * X ^ 2) =
        PowerSeries.mk (fun _ => 1) := by
      rw [mul_sub, mul_one, show (10 : PowerSeries ℤ) = C 10 by rfl, mul_left_comm]
      ext n
      simp only [map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
      match n with
      | 0 => simp [a0]
      | 1 => simp [a1]
      | n + 2 => simp [a_rec2]
    rw [mul_comm (1 - X), ← mul_assoc, h1]
    ext n
    cases n with
    | zero => simp [mul_sub]
    | succ n => simp [mul_sub, coeff_succ_mul_X]
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    change (a (k + 1 + 2) : ℤ) = a (k + 2) + 10 * a (k + 1) - 10 * a k
    rw [a_rec2 (k + 1), a_rec2 k]
    push_cast
    ring
  · intro n
    induction n using Nat.twoStepInduction with
    | zero => simp [a0]; norm_num
    | one => simp [a1]; norm_num
    | more n ih _ =>
      have hdiv : ((n + 2 : ℕ) : ℚ) / 2 = (n : ℚ) / 2 + 1 := by push_cast; ring
      rw [a_rec2, hdiv, Int.floor_add_one, ← add_assoc, zpow_add_one₀ (by norm_num)]
      push_cast
      linarith
  · intro n
    have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
    induction n using Nat.twoStepInduction with
    | zero => simp [a0]; linear_combination -hsq / 9
    | one => simp [a1]; ring
    | more n ih _ =>
      rw [a_rec2]
      push_cast
      rw [ih, show n + 2 + 1 = (n + 1) + 2 by omega,
        pow_add (Real.sqrt 10) (n + 1) 2, pow_add (-1 : ℝ) n 2, hsq]
      ring
