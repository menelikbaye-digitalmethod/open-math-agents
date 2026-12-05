import OMAStatements.S_oeis_a267035
import Mathlib

open OMA.S_oeis_a267035 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = -t) ∨ (t % 2 = 1 ∧ i ≠ -t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 85 l c r = !r := by decide
    rw [Bool.eq_iff_iff, state, e, ih]
    simp
    omega

lemma G (m : ℕ) : (∑ k ∈ range m, (10 : ℤ) ^ (m - 1 - k)) * 9 = 10 ^ m - 1 := by
  rw [sum_range_reflect (fun k => (10 : ℤ) ^ k) m]
  linarith [geom_sum_mul (10 : ℤ) m]

lemma K (n : ℕ) : 18 * (a n : ℤ) = 10 * 100 ^ n - 1 + (-1) ^ n * (8 * 100 ^ n + 1) := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rw [show (100 : ℤ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_eq_single 0 (fun k _ hk => if_neg (by omega)) (by simp), if_pos (by omega),
      h.neg_one_pow, Nat.sub_zero]
    ring
  · have h2 := Nat.odd_iff.mp h
    rw [sum_range_succ', if_neg (by omega), h.neg_one_pow,
      sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - (k + 1)) else 0) = (10 : ℤ) ^ (2 * n - 1 - k) by
        rw [if_pos (by omega)]; congr 1; omega]
    linarith [G (2 * n)]

lemma R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 10001 * a (n - 2) - 10000 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := K (m + 4); have := K (m + 2); have := K m
  simp only [pow_add, show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267035.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 11 ∧ a 2 = 10000 ∧ a 3 = 111111 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X)) = F - (10001 : ℤ) • (F * X ^ 2) +
      (10000 : ℤ) • (F * X ^ 4) by simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 11 * X - X ^ 2 + 1100 * X ^ 3 : ℤ⟦X⟧) = X ^ 0 + (11 : ℤ) • X ^ 1 - X ^ 2 + (1100 : ℤ) • X ^ 3 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
