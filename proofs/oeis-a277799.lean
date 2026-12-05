import OMAStatements.S_oeis_a277799

open OMA.S_oeis_a277799 PowerSeries

namespace OMA.P_a277799

lemma step (a b c d e : Bool) : Nat.testBit 1 (a.toNat + 2 * (b.toNat + c.toNat + d.toNat + e.toNat)) =
    !(a || b || c || d || e) := by
  revert a b c d e
  decide

lemma pattern (t : ℕ) : ∀ i j : ℤ, cell 1 t i j = if Even t then decide (i = 0 ∧ j = 0) else
    decide (¬ ((i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = -1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = -1))) := by
  induction t with
  | zero => simp [cell]
  | succ t ih =>
    intro i j
    simp only [cell, step]
    by_cases h : Even t <;> simp only [ih, h, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
      if_true, if_false] <;> rw [Bool.eq_iff_iff] <;> simp only [Bool.not_eq_true', Bool.or_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq, not_not] <;> omega

lemma geom : ∀ N : ℕ, ∑ k ∈ Finset.range N, (2 : ℤ) ^ (N + 1 - k) = 2 ^ (N + 2) - 4
  | 0 => by simp
  | N + 1 => by
    simp only [Finset.sum_range_succ', Nat.add_sub_add_right, geom N, Nat.sub_zero]
    ring

lemma closed (n : ℕ) : (a n : ℚ) = -3 / 2 - (-2 : ℚ) ^ n + 5 * (-1 : ℚ) ^ n / 2 + (2 : ℚ) ^ n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [a, Finset.sum_eq_single (2 * m)]
    · norm_num [pattern, pow_mul]
      ring
    · intro k hk hne
      simp [pattern] at * <;> omega
    · simp
  · rw [a, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_ite_of_true, geom]
    · norm_num [pattern, pow_succ, pow_mul, Nat.even_add_one]
      ring
    · intro k hk
      simp [pattern, Nat.even_add_one] at * <;> omega

end OMA.P_a277799

open OMA.P_a277799

theorem OMA.solution : type_of% @OMA.S_oeis_a277799.main := by
  refine ⟨?_, fun n hn => ?_, closed⟩
  · have e : PowerSeries.mk (fun n => (a n : ℚ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
        PowerSeries.mk (fun n => (a n : ℚ)) - C (5 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
          + C (4 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4) := by
      simp only [map_ofNat]
      ring
    rw [e, show (1 - 4 * X ^ 2 + 12 * X ^ 3 : PowerSeries ℚ) = 1 - C (4 : ℚ) * X ^ 2 + C (12 : ℚ) * X ^ 3 by
      simp only [map_ofNat]]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_one]
    rcases n with _ | _ | _ | _ | n
    iterate 4 norm_num [closed]
    simp [closed, coeff_C]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    rw [closed, closed, closed, show k + 4 - 2 = k + 2 by omega, Nat.add_sub_cancel]
    ring
