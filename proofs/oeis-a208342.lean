import OMAStatements.S_oeis_a208342
import Mathlib

/-! Closed form for the coefficients of u: a two-step recurrence for u, Fibonacci on the diagonal,
and a Pascal-type identity for the binomial sums elsewhere. -/

open OMA.S_oeis_a208342 Polynomial Finset

noncomputable def P (m : ℕ) : ℤ[X] := (uv m).1

def g (i E : ℕ) : ℤ := ∑ j ∈ range (i + 1), ((i - j).choose j : ℤ) * (E + j).choose j

def f (m i : ℕ) : ℤ := if i ≤ m then g i (m - i) else 0

lemma z (I : ℕ) : g I 0 = Nat.fib (I + 1) := by
  rw [Nat.fib_succ_eq_sum_choose, ← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [g]

lemma e (I E : ℕ) : g (I + 1) E =
    ∑ j ∈ range (I + 1), ((I - j).choose (j + 1) : ℤ) * (E + j + 1).choose (j + 1) + 1 := by
  simp [g, sum_range_succ' _ (I + 1), add_assoc]

lemma L (I E : ℕ) : g (I + 1) (E + 1) - g (I + 1) E =
    ∑ j ∈ range (I + 1), ((I - j).choose (j + 1) : ℤ) * (E + 1 + j).choose j := by
  rw [e, e, add_sub_add_right_eq_sub, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.add_right_comm E 1, Nat.choose_succ_succ' (E + j + 1)]
  push_cast; ring

lemma G (i D : ℕ) : g (i + 1 + 1) (D + 1) - g (i + 1 + 1) D - (g (i + 1) (D + 1) - g (i + 1) D) = g i (D + 1) := by
  rw [L, L, sum_range_succ]
  simp [g, ← sum_sub_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.sub_add_comm (mem_range_succ_iff.1 hj), Nat.choose_succ_succ']
  push_cast; ring

lemma c (m : ℕ) : (∀ i, (P m).coeff i = f m i) ∧ ∀ i, (P (m + 1)).coeff i = f (m + 1) i := by
  induction m with
  | zero => constructor <;> rintro (_ | _ | i) <;> simp [P, uv, f, g, coeff_one, coeff_X, sum_range_succ]
  | succ m ih =>
    refine ⟨ih.2, fun i => ?_⟩
    rw [show P (m + 1 + 1) = P (m + 1) + X * P (m + 1) + X * (X * P m) - X * P m by simp [P, uv]; ring]
    rcases i with _ | _ | i
    · simp [ih.2, f, g]
    · simp [ih.1, ih.2, f, g, sum_range_succ]
    · simp only [coeff_sub, coeff_add, coeff_X_mul, ih.1, ih.2, f]
      obtain h | rfl | h := lt_trichotomy m i
      · split_ifs <;> omega
      · simp [z, Nat.fib_add_two]
        ring
      · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt h
        simp [add_assoc, Nat.add_sub_add_left]
        linear_combination -G i D

theorem OMA.solution : type_of% @OMA.S_oeis_a208342.main := by
  intro n k hk hkn
  rw [T, u, ← P, (c (n - 1)).1, f, if_pos (by omega), g, show n - 1 - (k - 1) = n - k by omega]
  exact (sum_subset (by intro x; simp; omega) fun x hx h => by
    simp at hx h
    simp [Nat.choose_eq_zero_of_lt (show k - 1 - x < x by omega)]).symm
