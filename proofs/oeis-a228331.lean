import OMAStatements.S_oeis_a228331

open OMA.S_oeis_a228331 Finset

def P (x d : ℚ) : ℚ := x ^ 4 * (x - 1) * (3 * x ^ 2 - 5 * x + 1)
  + d ^ 2 * x ^ 2 * (2 - 12 * x + 21 * x ^ 2 - 19 * x ^ 3 + 6 * x ^ 4)
  + d ^ 4 * (6 * x ^ 5 - 21 * x ^ 4 + 32 * x ^ 3 - 18 * x ^ 2 + 6 * x - 1)
  + d ^ 6 * (4 * x ^ 4 - 24 * x ^ 3 + 35 * x ^ 2 - 22 * x + 5)
  + 2 * d ^ 7 * (x - 1) * (2 * x - 1) * (d - 2 * x + 3)

lemma R (n : ℕ) : a n = (∑ m ∈ range (n + 1),
    (n + 1 - m : ℚ) ^ 7 * ((2 * (n + 1)).choose m : ℚ) ^ 2) / (n + 1 : ℚ) ^ 2 := by
  rw [a, h, ← sum_range_reflect, sum_div]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.1 hj
  have c := congrArg ((↑) : ℕ → ℚ) (Nat.choose_mul_succ_eq (2 * n + 1) j)
  push_cast [Nat.cast_sub (by omega : j ≤ 2 * n + 1 + 1)] at c
  rw [T, Nat.add_sub_cancel, Nat.sub_sub_self (by omega : j ≤ n),
    eq_div_of_mul_eq (by positivity) c, show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
  field_simp
  rw [Nat.cast_sub (by omega : j ≤ n)]
  ring

lemma G (N M : ℕ) (hM : M ≤ 2 * N) :
    4 * (2 * N - 1) * (N - 1) * (2 * N - 3) * ∑ m ∈ range M, (N - m : ℚ) ^ 7 * ((2 * N).choose m : ℚ) ^ 2 =
      P N (N - M) * ((2 * N).choose M : ℚ) ^ 2 := by
  induction' M with M ih
  · simp [P]; ring
  have c := congrArg ((↑) : ℕ → ℚ) (Nat.choose_succ_right_eq (2 * N) M)
  push_cast [Nat.cast_sub (by omega : M ≤ 2 * N)] at c
  rw [sum_range_succ, mul_add, ih (by omega), eq_div_of_mul_eq (by positivity) c, P, P]
  push_cast
  field_simp
  ring

lemma C (m : ℕ) : ((m + 1).centralBinom : ℚ) = m.centralBinom * (2 * (2 * m + 1)) / (m + 1) := by
  field_simp
  norm_cast
  linarith [Nat.succ_mul_centralBinom_succ m]

lemma K (n : ℕ) : a (n + 1) = ((n + 2).centralBinom : ℚ) ^ 2 * (n + 2) ^ 2 * (3 * n ^ 2 + 7 * n + 3) / (4 * (2 * n + 3) * (2 * n + 1)) := by
  have g := G (n + 1 + 1) (n + 1 + 1) (by omega)
  rw [← Nat.centralBinom_eq_two_mul_choose, P] at g
  rw [R]
  field_simp
  refine mul_left_cancel₀ n.cast_add_one_ne_zero ?_
  push_cast at g ⊢
  linear_combination g

theorem OMA.solution : type_of% @OMA.S_oeis_a228331.main := by
  intro n hn
  obtain ⟨_ | m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  · norm_num [a, h, T, sum_range_succ, Nat.choose]
  simp [K, C]
  field_simp
  ring
