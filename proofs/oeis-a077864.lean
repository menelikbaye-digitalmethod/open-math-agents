import OMAStatements.S_oeis_a077864

/-! Diagonal sums of the trinomial triangle satisfy D(m+4)=D(m+2)+D(m+1)+D(m); odd diagonals give A077864. -/

open OMA.S_oeis_a077864 Finset Polynomial

noncomputable def W (m i : ℕ) : ℤ := if 2 * i ≤ m then T i (m - 2 * i) else 0

noncomputable def D (m : ℕ) : ℤ := ∑ i ∈ range (m / 2 + 1), W m i

lemma q (i m : ℕ) : ((X ^ 2 * (1 + X + X ^ 2) : ℤ[X]) ^ i).coeff m = W m i := by
  rw [mul_pow, ← pow_mul, coeff_X_pow_mul']
  rfl

lemma s (m i : ℕ) : W (m + 4) (i + 1) = W (m + 2) i + W (m + 1) i + W m i := by
  simp [← q, pow_succ, mul_add, ← mul_assoc]

lemma e (m N : ℕ) (h : m < 2 * N) : (∑ i ∈ range N, W m i) = D m :=
  (sum_subset (range_mono (by omega)) fun i _ hi =>
    if_neg (by simp at hi; omega)).symm

lemma r (m : ℕ) : D (m + 4) = D (m + 2) + D (m + 1) + D m := by
  rw [← e (m + 4) (m + 3) (by omega), sum_range_succ']
  simp (disch := omega) [s, sum_add_distrib, e]
  simp [W, T, coeff_one]

lemma A (n : ℕ) : a n = D (2 * n + 3) := by
  have b : D 0 = 1 ∧ D 1 = 0 ∧ D 2 = 1 ∧ D 3 = 1 := by
    simp [D, W, sum_range_succ, T, coeff_one, coeff_X]
  fun_induction a n <;> grind [r]

theorem OMA.solution : type_of% @OMA.S_oeis_a077864.main := by
  intro n
  rw [A, ← e (2 * n + 3) (n + 2) (by omega), ← sum_range_reflect]
  exact (sum_congr rfl fun j hj => by grind [W, T]).trans (sum_subset (range_mono (by omega)) fun j _ h =>
    coeff_eq_zero_of_natDegree_lt ((natDegree_pow_le_of_le (m := 2) _ (by compute_degree)).trans_lt
      (by simp at h; omega))).symm
