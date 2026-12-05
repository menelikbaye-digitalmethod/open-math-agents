import OMAStatements.S_oeis_a266668
open OMA.S_oeis_a266668 PowerSeries

lemma S (t : ℕ) : ∀ x, state 51 t x = decide ((x = 0) ↔ t % 2 = 0) := by
  have k : ∀ a b c : Bool, Nat.testBit 51 (4 * a.toNat + 2 * b.toNat + c.toNat) = !b := by decide
  induction t with
  | zero => simp [state]
  | succ t ih => intro x; simp only [state, step, k, ih]; by_cases x = 0 <;> rcases Nat.mod_two_eq_zero_or_one t with h | h <;> simp [*, Nat.add_mod]

lemma T (n : ℕ) : ∑ x ∈ Finset.range (2 * n + 1), ((decide (n = x)).toNat : ℚ) * 2 ^ x = 2 ^ n := by
  simp [Bool.toNat, Bool.cond_decide]; omega

lemma E (n : ℕ) (h : Even n) : (a n : ℚ) = 2 ^ n := by simp [a, rowValue, S, Nat.even_iff.1 h, sub_eq_zero, T]

lemma O (n : ℕ) (h : Odd n) : (a n : ℚ) = 2 * 4 ^ n - 2 ^ n - 1 := by
  simp [a, rowValue, S, Nat.odd_iff.1 h, sub_eq_zero]
  rw [Finset.sum_congr rfl fun x _ => show ((!decide (n = x)).toNat : ℚ) * 2 ^ x = 2 ^ x - (decide (n = x)).toNat * 2 ^ x by cases decide (n = x) <;> simp, Finset.sum_sub_distrib, T, geom_sum_eq (by norm_num), pow_succ, pow_mul]; ring

lemma F (n : ℕ) : (a n : ℚ) = -1 / 2 - (-4) ^ n + (-2) ^ n + (-1) ^ n / 2 + 4 ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [E n h, h.neg_pow, h.neg_pow, h.neg_one_pow]; ring
  · rw [O n h, h.neg_pow, h.neg_pow, h.neg_one_pow]; ring

lemma G : A = (1 + 7 * X - 3 * X ^ 2 + 8 * X ^ 3 + 32 * X ^ 4) * ((1 - X) * (1 + X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  ext n
  rw [show A * ((1 - X) * (1 + X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) = A + 2 • (A * X) - 17 • (A * X ^ 2) - 34 • (A * X ^ 3) + 16 • (A * X ^ 4) + 32 • (A * X ^ 5) by simp; ring,
    show (1 + 7 * X - 3 * X ^ 2 + 8 * X ^ 3 + 32 * X ^ 4 : ℚ⟦X⟧) = 1 + 7 • X - 3 • X ^ 2 + 8 • X ^ 3 + 32 • X ^ 4 by simp]
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_mk, A]
  rcases n with _|_|_|_|_|n <;> simp [F, coeff_X, pow_succ] <;> ring
theorem OMA.solution : type_of% @OMA.S_oeis_a266668.main := ⟨F, G, O, E⟩
