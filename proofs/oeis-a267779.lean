import OMAStatements.S_oeis_a267779
import Mathlib

open OMA.S_oeis_a267779 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ i ≠ t - 2 ∧ i ≠ t - 1) ∨
    (t % 2 = 1 ∧ i ≠ t - 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 211 l c r = (l && !(!c && r) || !l && !c) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma G (m : ℕ) : 9 * ∑ k ∈ range (m + 1), (10 : ℤ) ^ (m - k) = 10 ^ (m + 1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', mul_add]
    simp only [Nat.add_sub_add_right, ih, Nat.sub_zero]
    ring

lemma K (n : ℕ) (hn : 0 < n) : 9 * (a n : ℤ) = 10 * 100 ^ n - 541 - 450 * (-1) ^ n := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  have hp : ((-1 : ℤ) ^ n = 1 ∧ n % 2 = 0) ∨ ((-1 : ℤ) ^ n = -1 ∧ n % 2 = 1) := by
    rcases Nat.even_or_odd n with h | h
    · exact .inl ⟨h.neg_one_pow, Nat.even_iff.mp h⟩
    · exact .inr ⟨h.neg_one_pow, Nat.odd_iff.mp h⟩
  rw [sum_congr rfl fun k hk => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = 10 ^ (2 * n - k) -
      (if k = 2 * n - 1 then 10 else 0) - (if k = 2 * n - 2 then 50 + 50 * (-1) ^ n else 0) by
      rw [mem_range] at hk
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;>
        first | omega | (rw [show 2 * n - k = 1 by omega]; norm_num) | (rw [show 2 * n - k = 2 by omega]; norm_num) | ring,
    sum_sub_distrib, sum_sub_distrib, mul_sub, mul_sub, G, sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_range]; omega),
    if_pos (by rw [mem_range]; omega), pow_succ, pow_mul]
  norm_num <;> ring

lemma R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 100 * a (n - 1) + a (n - 2) - 100 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have := K (m + 4) (by omega); have := K (m + 3) (by omega); have := K (m + 2) (by omega)
  have := K (m + 1) (by omega)
  simp only [pow_add, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267779.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 101 ∧ a 2 = 11001 ∧ a 3 = 1111101 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 100 * X)) = F - (100 : ℤ) • (F * X ^ 1) - F * X ^ 2 +
      (100 : ℤ) • (F * X ^ 3) by simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + X + 900 * X ^ 2 + 11000 * X ^ 3 : ℤ⟦X⟧) = X ^ 0 + X ^ 1 + (900 : ℤ) • X ^ 2 + (11000 : ℤ) • X ^ 3 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
