import OMAStatements.S_oeis_a301653

namespace P
open OMA.S_oeis_a301653 Finset PowerSeries

def g (m k : ℕ) : ℕ := (if k = 0 then 0 else m.choose (k - 1)) + m.choose (k + 1)

lemma T_add (m k : ℕ) : T m k + (if k = m + 1 then 1 else 0) = g m k := by
  induction m generalizing k with
  | zero => rcases k with _ | _ | j <;> simp [T, g, Nat.choose_eq_zero_of_lt]
  | succ m ih =>
    cases k with
    | zero => simp [T, g]
    | succ j =>
      by_cases h1 : j + 1 < m + 1
      · have e1 := ih (j + 1)
        have e2 := ih j
        rw [if_neg (by omega), add_zero] at e1 e2
        rw [T, if_pos h1, if_neg (by omega), add_zero, e1, e2]
        rcases j with _ | i <;> simp [g, Nat.choose_succ_succ] <;> ring
      · by_cases h2 : j = m
        · subst h2; simp [T, g]
        · rw [T, if_neg h1, if_neg (by omega)]
          simp only [g, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          by_cases h3 : j = m + 1
          · subst h3; simp [Nat.choose_eq_zero_of_lt]
          · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt (by omega),
              Nat.choose_eq_zero_of_lt (by omega)]

lemma sumA (m : ℕ) : ∑ k ∈ range (m + 1), (m - k).choose k = Nat.fib (m + 1) := by
  rw [Nat.fib_succ_eq_sum_choose, ← Nat.sum_antidiagonal_swap]
  exact (Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => j.choose i) m).symm

lemma sum1 (n : ℕ) :
    ∑ k ∈ range (n + 1), (if k = 0 then 0 else (n - k).choose (k - 1)) = Nat.fib n := by
  rw [sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, add_zero]
  rcases n with _ | m
  · simp
  · have := sumA m
    simpa [Nat.add_sub_add_right] using this

lemma sum2 (n : ℕ) :
    ∑ k ∈ range (n + 1), (n - k).choose (k + 1) + 1 = Nat.fib (n + 2) := by
  have := sumA (n + 1)
  rw [sum_range_succ'] at this
  simpa [Nat.add_sub_add_right] using this

lemma sumP (n : ℕ) :
    ∑ k ∈ range (n + 1), (if k = n - k + 1 then 1 else 0) = if n % 2 = 1 then 1 else 0 := by
  have h : ∀ k ∈ range (n + 1), (if k = n - k + 1 then 1 else 0) =
      (if n % 2 = 1 then (if k = (n + 1) / 2 then 1 else 0) else 0) := by
    intro k hk
    rw [mem_range] at hk
    by_cases ho : n % 2 = 1
    · rw [if_pos ho]
      by_cases hk2 : k = (n + 1) / 2
      · rw [if_pos hk2, if_pos (by omega)]
      · rw [if_neg hk2, if_neg (by omega)]
    · rw [if_neg ho, if_neg (by omega)]
  rw [sum_congr rfl h]
  by_cases ho : n % 2 = 1
  · simp only [if_pos ho]
    rw [sum_ite_eq', if_pos (by rw [mem_range]; omega)]
  · simp [ho]

lemma diag (n : ℕ) :
    ∑ k ∈ range (n + 1), T (n - k) k + (if n % 2 = 1 then 1 else 0) + 1 =
      Nat.fib n + Nat.fib (n + 2) := by
  have h1 : ∑ k ∈ range (n + 1), (T (n - k) k + (if k = n - k + 1 then 1 else 0)) =
      ∑ k ∈ range (n + 1), g (n - k) k := sum_congr rfl (fun k _ => T_add (n - k) k)
  rw [sum_add_distrib, sumP] at h1
  simp only [g, sum_add_distrib, sum1] at h1
  rw [h1, ← sum2 n]
  ring

noncomputable def c (n : ℕ) : ℚ :=
  Nat.fib n + Nat.fib (n + 2) - 1 - if n % 2 = 1 then 1 else 0

lemma mk_c_mul :
    mk c * ((1 - X) * (1 + X) * (1 - X - X ^ 2)) = (X * (1 + 2 * X) : ℚ⟦X⟧) := by
  ext n
  rw [show ((1 - X) * (1 + X) * (1 - X - X ^ 2) : ℚ⟦X⟧) =
      1 - X ^ 1 - (X ^ 2 + X ^ 2) + X ^ 3 + X ^ 4 by ring,
    show (X * (1 + 2 * X) : ℚ⟦X⟧) = X ^ 1 + X ^ 2 + X ^ 2 by ring]
  simp only [mul_sub, mul_add, mul_one, mul_comm (mk c) (X ^ _), map_sub, map_add,
    coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | _ | n <;> simp [c, Nat.fib_add_two] <;> norm_num
  have : (n + 4) % 2 = n % 2 ∧ (n + 3) % 2 = (n + 1) % 2 := by omega
  simp only [show n + 1 + 1 + 1 + 1 = n + 4 by ring, this.1, this.2]
  ring

end P

open P PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a301653.main := by
  intro n
  have h := congrArg (Nat.cast : ℕ → ℚ) (diag n)
  have hD : constantCoeff ((1 - X) * (1 + X) * (1 - X - X ^ 2) : ℚ⟦X⟧) ≠ 0 := by simp
  unfold OMA.S_oeis_a301653.a
  rw [← mk_c_mul, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one, coeff_mk, c]
  push_cast at h
  split_ifs at h ⊢ <;> linarith
