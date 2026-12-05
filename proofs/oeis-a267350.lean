import OMAStatements.S_oeis_a267350
import Mathlib

open OMA.S_oeis_a267350 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ (i = -1 ∨ i = 0 ∨ i = 1)) ∨
    (t % 2 = 1 ∧ i ≠ 0)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 123 l c r = (!c || l && !r || !l && r) := by decide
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

lemma K (n : ℕ) (hn : 0 < n) :
    180 * (a n : ℤ) = (1 + (-1) ^ n) * 999 * 10 ^ n + (1 - (-1) ^ n) * (100 * 100 ^ n - 10 - 90 * 10 ^ n) := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = (if k = n - 1 then (10 : ℤ) * 10 ^ n else 0) +
        (if k = n then 10 ^ n else 0) + (if k = n + 1 then 10 ^ (n - 1) else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n + 1 by omega]; ring) |
          (rw [show 2 * n - k = n by omega]; ring) | (rw [show 2 * n - k = n - 1 by omega]; ring) | ring,
      sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_range]; omega),
      if_pos (by rw [mem_range]; omega), if_pos (by rw [mem_range]; omega), h.neg_one_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  · have h2 := Nat.odd_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = (10 : ℤ) ^ (2 * n - k) -
        (if k = n then 10 ^ n else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n by omega]; ring) | ring,
      sum_sub_distrib, sum_ite_eq', if_pos (by rw [mem_range]; omega), h.neg_one_pow,
      show (100 : ℤ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
    have := G (2 * n)
    rw [pow_succ] at this
    linarith

lemma R (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h7 := K (m + 7) (by omega); have h5 := K (m + 5) (by omega); have h3 := K (m + 3) (by omega)
  have h1 := K (m + 1) (by omega)
  have e : 180 * (a (m + 7) : ℤ) = 180 * (10101 * a (m + 5) - 1010100 * a (m + 3) + 1000000 * a (m + 1)) := by
    linear_combination h7 - 10101 * h5 + 1010100 * h3 - 1000000 * h1
  simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267350.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 101 ∧ a 2 = 1110 ∧ a 3 = 1110111 ∧ a 4 = 111000 ∧ a 5 = 11111011111 ∧
      a 6 = 11100000 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
      F - (10101 : ℤ) • (F * X ^ 2) + (1010100 : ℤ) • (F * X ^ 4) - (1000000 : ℤ) • (F * X ^ 6) by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 101 * X - 8991 * X ^ 2 + 89910 * X ^ 3 - 10091010 * X ^ 4 - 200000 * X ^ 5 + 10100000 * X ^ 6 : ℤ⟦X⟧) =
      X ^ 0 + (101 : ℤ) • X ^ 1 - (8991 : ℤ) • X ^ 2 + (89910 : ℤ) • X ^ 3 - (10091010 : ℤ) • X ^ 4 -
        (200000 : ℤ) • X ^ 5 + (10100000 : ℤ) • X ^ 6 by simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
