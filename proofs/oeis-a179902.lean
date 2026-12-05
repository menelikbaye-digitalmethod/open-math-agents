import OMAStatements.S_oeis_a179902

-- Problem: A179902: Row sums of triangle A179901.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Peeling the first term of the convolution gives A(r, 0) = 1, A(r, 1) = r and
A(r, j + 2) = r (1 + r j) + r. Summing over the antidiagonal gives the closed form
12 a(n) = n^4 - 8 n^3 + 35 n^2 - 52 n + 36 for n >= 2 (Andrew Howroyd's formula in the entry).
Writing n = 12 q + r, this is 24 E(q, r) + P(r) for an integer polynomial E, so the parity of
a(n) depends only on n mod 12, and the twelve cases are checked. -/

namespace OMA.P_oeis_a179902

open OMA.S_oeis_a179902

theorem wsum (r j : ℕ) : ∑ i ∈ Finset.range (j + 2), w r i = 1 + r * j := by
  induction j with
  | zero => simp [Finset.sum_range_succ, w]
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, Finset.sum_range_succ, ih]
    have h : w r (j + 2) = r := by rw [w, if_neg (by omega), if_neg (by omega)]
    rw [h]
    ring

theorem arr_eq (r j : ℕ) : arr r j = r * (∑ i ∈ Finset.range j, w r i) + w r j := by
  unfold arr
  rw [Finset.sum_range_succ']
  have h1 : ∀ i ∈ Finset.range j, u r (i + 1) * w r (j - (i + 1)) = r * w r (j - 1 - i) := by
    intro i _
    rw [show j - (i + 1) = j - 1 - i by omega, u, if_neg (by omega)]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_range_reflect (w r) j, u, if_pos rfl,
    one_mul, Nat.sub_zero]

theorem arr0 (x : ℕ) : arr x 0 = 1 := by
  rw [arr_eq]; simp [w]

theorem arr1 (x : ℕ) : arr x 1 = x := by
  rw [arr_eq]; simp [w]

theorem arr2 (x s : ℕ) : arr x (s + 2) = x * (1 + x * s) + x := by
  rw [arr_eq, wsum]
  have h : w x (s + 2) = x := by rw [w, if_neg (by omega), if_neg (by omega)]
  rw [h]

/-- 12 * Sum_{s<t} ((T - s)(1 + (T - s) s) + (T - s)) as a polynomial in T and t. -/
theorem rsum (T : ℤ) (t : ℕ) :
    12 * ∑ s ∈ Finset.range t, ((T - s) * (1 + (T - s) * s) + (T - s)) =
      24 * T * t - 12 * t * (t - 1) + 6 * T ^ 2 * t * (t - 1) - 4 * T * t * (t - 1) * (2 * t - 1)
        + 3 * t ^ 2 * (t - 1) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem closed (t : ℕ) :
    12 * (a (t + 2) : ℤ) =
      ((t + 2 : ℕ) : ℤ) ^ 4 - 8 * ((t + 2 : ℕ) : ℤ) ^ 3 + 35 * ((t + 2 : ℕ) : ℤ) ^ 2
        - 52 * ((t + 2 : ℕ) : ℤ) + 36 := by
  have h2 : ∀ s ∈ Finset.range t, ((arr (t + 2 - (s + 1 + 1)) (s + 1 + 1) : ℕ) : ℤ) =
      ((t : ℤ) - s) * (1 + ((t : ℤ) - s) * s) + ((t : ℤ) - s) := by
    intro s hs
    have hst : s < t := Finset.mem_range.mp hs
    rw [show t + 2 - (s + 1 + 1) = t - s by omega, show s + 1 + 1 = s + 2 by ring, arr2]
    have hc : ((t - s : ℕ) : ℤ) = (t : ℤ) - s := Nat.cast_sub hst.le
    push_cast [hc]
    try ring
  unfold a
  rw [Finset.sum_range_succ', Finset.sum_range_succ', show t + 2 - (0 + 1) = t + 1 by omega,
    Nat.sub_zero, show (0 : ℕ) + 1 = 1 from rfl, arr1, arr0]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl h2]
  have hr := rsum (t : ℤ) t
  push_cast
  linear_combination hr

theorem key (n : ℕ) (hn : 2 ≤ n) : ∃ X : ℤ, 12 * (a n : ℤ) =
    24 * X + (((n % 12 : ℕ) : ℤ) ^ 4 - 8 * ((n % 12 : ℕ) : ℤ) ^ 3 + 35 * ((n % 12 : ℕ) : ℤ) ^ 2
      - 52 * ((n % 12 : ℕ) : ℤ) + 36) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 2 := ⟨n - 2, by omega⟩
  rw [closed t]
  have hd := Nat.div_add_mod (t + 2) 12
  generalize (t + 2) / 12 = q at hd
  generalize (t + 2) % 12 = r at hd ⊢
  rw [← hd]
  refine ⟨864 * q ^ 4 + 288 * q ^ 3 * r + 36 * q ^ 2 * r ^ 2 + 2 * q * r ^ 3 - 576 * q ^ 3
    - 144 * q ^ 2 * r - 12 * q * r ^ 2 + 35 * q * r + 210 * q ^ 2 - 26 * q, ?_⟩
  push_cast
  ring

end OMA.P_oeis_a179902

open OMA.S_oeis_a179902 OMA.P_oeis_a179902 in
theorem OMA.solution : type_of% @OMA.S_oeis_a179902.main := by
  intro n hn
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · obtain rfl : n = 1 := by omega
    decide
  obtain ⟨X, hX⟩ := key n h2
  have hr : n % 12 < 12 := Nat.mod_lt _ (by norm_num)
  have h4 : n % 4 = (n % 12) % 4 := by omega
  generalize n % 12 = r at hX hr h4
  interval_cases r <;> norm_num at hX <;> split_ifs <;> omega
