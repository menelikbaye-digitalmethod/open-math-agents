import OMAStatements.S_oeis_a266850
import Mathlib

open OMA.S_oeis_a266850 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = 0) ∨ (t % 2 = 1 ∧ i ≠ 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 71 l c r = (c && !r || !l && !c) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma G (m : ℕ) : ∑ k ∈ range (m + 1), (2 : ℤ) ^ (m - k) = 2 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

lemma K (n : ℕ) : 4 * (a n : ℤ) = (1 + (-1) ^ n) * 2 * 2 ^ n + (1 - (-1) ^ n) * (4 * 4 ^ n - 2 - 2 ^ n) := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_eq_single n (fun k _ hk => if_neg (by omega)) (by simp; omega), if_pos (by omega), h.neg_one_pow,
      show 2 * n - n = n by omega]
    ring
  · have h2 := Nat.odd_iff.mp h
    have e : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [sum_congr rfl fun k _ => show (if _ then (2 : ℤ) ^ (2 * n - k) else 0) = (2 : ℤ) ^ (2 * n - k) -
        (if k = n + 1 then 2 ^ (n - 1) else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n - 1 by omega]; ring) | ring,
      sum_sub_distrib, G, sum_ite_eq', if_pos (by rw [mem_range]; omega), h.neg_one_pow, pow_succ, pow_mul, e]
    ring

lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have e : 4 * (a (m + 6) : ℤ) = 4 * (21 * a (m + 4) - 84 * a (m + 2) + 64 * a m) := by
    linear_combination K (m + 6) - 21 * K (m + 4) + 84 * K (m + 2) - 64 * K m
  simp only [show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 6 = m by omega]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266850.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 6 ∧ a 2 = 4 ∧ a 3 = 123 ∧ a 4 = 16 ∧ a 5 = 2031 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      F - (21 : ℤ) • (F * X ^ 2) + (84 : ℤ) • (F * X ^ 4) - (64 : ℤ) • (F * X ^ 6) by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 6 * X - 17 * X ^ 2 - 3 * X ^ 3 + 16 * X ^ 4 - 48 * X ^ 5 : ℤ⟦X⟧) =
      X ^ 0 + (6 : ℤ) • X ^ 1 - (17 : ℤ) • X ^ 2 - (3 : ℤ) • X ^ 3 + (16 : ℤ) • X ^ 4 - (48 : ℤ) • X ^ 5 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
