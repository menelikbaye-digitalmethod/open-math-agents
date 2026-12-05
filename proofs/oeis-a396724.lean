import OMAStatements.S_oeis_a396724
import Mathlib

open OMA.S_oeis_a396724 Polynomial Finset

theorem pe (n : ℕ) : p n = 1 - C ((n.factorial : ℚ)⁻¹) * ∏ k ∈ range n, (C ((k : ℚ) + 2) - X) := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq
  · intro x _ y _ h; simpa using h
  · rw [Nat.card_Icc, add_tsub_cancel_right]
    refine (degree_sub_le _ _).trans_lt (max_lt (degree_one_le.trans_lt (by exact_mod_cast n.succ_pos)) ((degree_mul_le _ _).trans_lt ?_))
    have h (a : ℚ) : (C a - X).degree = 1 := by rw [← degree_neg, neg_sub, degree_X_sub_C]
    rw [degree_prod, sum_congr rfl fun k _ => h _, degree_C (by positivity)]
    simp
    exact_mod_cast n.lt_succ_self
  · intro i hi
    simp only [mem_Icc] at hi
    rcases eq_or_lt_of_le hi.1 with rfl | h
    · rw [Nat.factorial_eq_prod_range_add_one]
      norm_num [eval_prod, add_sub_assoc, -prod_range_add_one_eq_factorial]
      rw [inv_mul_cancel₀ (by positivity), sub_self]
    · simp [eval_prod, show i ≠ 1 by omega]
      exact .inr (prod_eq_zero (mem_range.2 (show i - 2 < n by omega)) (by push_cast [Nat.cast_sub (show 2 ≤ i by omega)]; ring))

theorem OMA.solution : type_of% @OMA.S_oeis_a396724.main := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [a, pe, eval_prod, prod_range_succ, Nat.factorial_succ]
  field_simp
  ring
