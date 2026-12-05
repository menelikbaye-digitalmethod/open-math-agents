import OMAStatements.S_oeis_a267804

open OMA.S_oeis_a267804 Finset PowerSeries

theorem row (t : ℕ) (i : ℤ) : cell 214 t i = true ↔ -(t : ℤ) ≤ i ∧ i ≤ t ∧
    (t % 2 = 0 ∧ (i + t) % 4 ≠ 1 ∨ t % 2 = 1 ∧ ((i + t) % 4 < 2 ∨ i = t)) := by
  induction t generalizing i with
  | zero => simp [cell]; omega
  | succ t ih =>
    have R (l c r : Bool) : ruleOut 214 l c r = true ↔ l = true ∧ c = true ∨ ((l = true ↔ c = true) ↔ r = true) := by
      cases l <;> cases c <;> cases r <;> decide
    rw [cell, R, ih, ih, ih]
    push_cast
    omega

theorem L (n x : ℕ) (hx : x < 2 * n) : (if cell 214 (n + 2) (x - (n + 2 : ℕ)) then (10 : ℤ) ^ (2 * (n + 2) - x) else 0) =
    10000 * if cell 214 n (x - n) then 10 ^ (2 * n - x) else 0 := by
  rw [show 2 * (n + 2) - x = 2 * n - x + 4 by omega, pow_add]
  simp only [row]
  split_ifs <;> omega

theorem A (n : ℕ) : a (n + 2) = 10000 * a n + 111 - 10000 * (n % 2 : ℕ) := by
  simp only [a, show 2 * (n + 2) + 1 = 2 * n + 4 + 1 by ring, sum_range_succ]
  rw [mul_add (10000 : ℤ), mul_sum, sum_congr rfl fun x hx => L n x (mem_range.1 hx)]
  simp only [row]
  norm_num [mul_add, Nat.add_sub_add_left]
  split_ifs <;> omega

theorem OMA.solution : type_of% @OMA.S_oeis_a267804.main := by
  have r (n : ℕ) : a (n + 4) = 10001 * a (n + 2) - 10000 * a n := by
    have : a (n + 4) = _ := A (n + 2); have := A n; omega
  have e (c : ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧) : coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p := by
    rw [← map_ofNat C, coeff_C_mul]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa using congrArg (Int.cast : ℤ → ℚ) (r m)
  ext n
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = g - 10001 * (g * X ^ 2) + 10000 * (g * X ^ 4) by intro; ring]
  rcases lt_or_ge n 4 with h | h
  · have : a 0 = 1 ∧ a 1 = 111 ∧ a 2 = 10111 ∧ a 3 = 1100111 := by decide
    interval_cases n <;> norm_num [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, this]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, r]
