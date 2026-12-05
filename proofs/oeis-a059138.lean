import OMAStatements.S_oeis_a059138
import Mathlib

open OMA.S_oeis_a059138 PowerSeries

theorem cl (n : ℕ) : (a n : ℤ) = 18 * (-5 + 3 * 2 ^ (1 + n) - 2 * n) := by
  have s (N) : ∑ k ∈ Finset.range N, collapsed2 (k + 1) = 36 * padicValNat 2 N.factorial + 18 * N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero N)]
      simp [collapsed2, element, ruler]
      ring
  have d (m) : (Nat.digits 2 (2 ^ m - 1)).sum = m := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := Nat.one_le_two_pow (n := m)
      rw [pow_succ, Nat.digits_def' (by norm_num) (by omega), List.sum_cons, show (2 ^ m * 2 - 1) / 2 = 2 ^ m - 1 by omega, ih]
      omega
  have h := sub_one_mul_padicValNat_factorial (p := 2) (2 ^ (n + 1) - 1)
  have := Nat.lt_two_pow_self (n := n + 1)
  rw [d] at h
  rw [show (2 : ℤ) ^ (1 + n) = ((2 ^ (n + 1) : ℕ) : ℤ) by push_cast; ring, a, s]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a059138.main := by
  have q (n : ℕ) : (a n : ℚ) = 18 * (-5 + 3 * 2 ^ (1 + n) - 2 * n) := by exact_mod_cast cl n
  refine ⟨cl, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    simp [cl, pow_succ, pow_add]
    ring
  rw [show ((X - 1) ^ 2 * (2 * X - 1) : ℚ⟦X⟧) = X ^ 0 * C (-1) + X ^ 1 * C 4 + X ^ 2 * C (-5) + X ^ 3 * C 2 by simp only [map_neg, map_one, map_ofNat]; ring,
    show (-18 * (X + 1) : ℚ⟦X⟧) = X ^ 0 * C (-18) + X ^ 1 * C (-18) by simp only [map_neg, map_ofNat]; ring]
  ext n
  simp only [mul_add, ← mul_assoc, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases n with _ | _ | _ | n <;> simp [q, pow_succ] <;> ring
