import OMAStatements.S_oeis_a260040

-- Proof of OEIS A260040 conjectures: closed forms for T(n, n - 2) and T(n, n - 3).

namespace OMA.P_oeis_a260040

open OMA.S_oeis_a260040

private lemma b_zero (k : ℕ) : b k 0 = 1 := by
  unfold b
  simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
    mul_one]
  rw [Nat.factorial_succ k]
  push_cast
  have h1 : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have h2 : ((k + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 2)
  have h3 : ((k : ℚ) + 1) ≠ 0 := by positivity
  field_simp

private lemma b_one (k : ℕ) : b k 1 = ((k : ℚ) + 1) * ((k : ℚ) + 4) / 2 := by
  unfold b
  rw [show 2 * 1 + k + 2 = k + 4 by ring, show 2 * 1 + k = k + 2 by ring,
    show 1 + k + 2 = k + 3 by ring, show 1 + k + 1 = k + 2 by ring,
    show 1 + 1 = 2 by ring, Nat.factorial_one]
  rw [Nat.factorial_succ (k + 3)]
  have h2 : ((k + 2).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 2)
  have h3 : ((k + 3).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 3)
  have h2f : (Nat.factorial 2 : ℚ) = 2 := by norm_num
  push_cast
  rw [h2f]
  field_simp [h2, h3]
  ring

private lemma b_two (k : ℕ) :
    b k 2 = ((k : ℚ) + 1) * ((k : ℚ) + 4) * ((k : ℚ) + 5) * ((k : ℚ) + 6) / 12 := by
  unfold b
  rw [show 2 * 2 + k + 2 = k + 6 by ring, show 2 * 2 + k = k + 4 by ring,
    show 2 + k + 2 = k + 4 by ring, show 2 + k + 1 = k + 3 by ring,
    show 2 + 1 = 3 by ring]
  rw [Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3)]
  have h3 : ((k + 3).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 3)
  have h4 : ((k + 4).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + 4)
  have h2f : (Nat.factorial 2 : ℚ) = 2 := by norm_num
  have h3f : (Nat.factorial 3 : ℚ) = 6 := by norm_num
  push_cast
  field_simp [h3, h4]
  ring

private lemma T_sub_two (n : ℕ) (hn : 2 ≤ n) : T n (n - 2) = (n : ℚ) * ((n : ℚ) + 2) := by
  unfold T A260039
  rw [show n - (n - 2) = 2 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [show 2 - 1 - 0 = 1 by omega, show 2 - 1 - 1 = 0 by omega]
  rw [b_zero, b_one]
  have hsub : ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by rw [Nat.cast_sub hn]; norm_num
  have hnq : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [hsub]
  have hden : (n : ℚ) - 2 + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma T_sub_three (n : ℕ) (hn : 3 ≤ n) :
    T n (n - 3) = ((n : ℚ) + 1) * (n : ℚ) * (5 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 6) / 12 := by
  unfold T A260039
  rw [show n - (n - 3) = 3 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [show 3 - 1 - 0 = 2 by omega, show 3 - 1 - 1 = 1 by omega, show 3 - 1 - 2 = 0 by omega]
  rw [b_zero, b_one, b_two]
  have hsub : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by rw [Nat.cast_sub hn]; norm_num
  have hnq : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  rw [hsub]
  have hden : (n : ℚ) - 3 + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma solution_main :
    (∀ n : ℕ, 2 ≤ n → T n (n - 2) = (n : ℚ) * ((n : ℚ) + 2)) ∧
    (∀ n : ℕ, 3 ≤ n →
      T n (n - 3) = ((n : ℚ) + 1) * (n : ℚ) * (5 * (n : ℚ) ^ 2 + 7 * (n : ℚ) + 6) / 12) :=
  ⟨T_sub_two, T_sub_three⟩

end OMA.P_oeis_a260040

theorem OMA.solution : type_of% @OMA.S_oeis_a260040.main := OMA.P_oeis_a260040.solution_main
