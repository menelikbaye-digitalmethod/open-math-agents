import OMAStatements.S_oeis_a267680
import Mathlib

open OMA.S_oeis_a267680 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (t % 2 = 1 ∧ i ≠ -1 ∧ i ≠ 0 ∧ i ≠ 1)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 201 l c r = (c && (l || r) || !l && !c && !r) := by decide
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
    180 * (a n : ℤ) = 200 * 100 ^ n - 20 - 1818 * 10 ^ n - 90 * (1 - (-1) ^ n) * 10 ^ n := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  have e : (10 : ℤ) ^ n = 10 * 10 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have := G (2 * n)
  rw [pow_succ] at this
  rw [show (100 : ℤ) ^ n = 10 ^ (2 * n) by rw [pow_mul]; norm_num]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = (10 : ℤ) ^ (2 * n - k) -
        (if k = n + 1 then 10 ^ (n - 1) else 0) - (if k = n - 1 then 10 * 10 ^ n else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n - 1 by omega]; ring) |
          (rw [show 2 * n - k = n + 1 by omega]; ring) | ring,
      sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_range]; omega),
      if_pos (by rw [mem_range]; omega), h.neg_one_pow]
    linarith
  · have h2 := Nat.odd_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (10 : ℤ) ^ (2 * n - k) else 0) = (10 : ℤ) ^ (2 * n - k) -
        (if k = n + 1 then 10 ^ (n - 1) else 0) - (if k = n - 1 then 10 * 10 ^ n else 0) -
        (if k = n then 10 ^ n else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n - 1 by omega]; ring) |
          (rw [show 2 * n - k = n + 1 by omega]; ring) | (rw [show 2 * n - k = n by omega]; ring) | ring,
      sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq',
      if_pos (by rw [mem_range]; omega), if_pos (by rw [mem_range]; omega), if_pos (by rw [mem_range]; omega),
      h.neg_one_pow]
    linarith

lemma R (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 101 * a (n - 1) - 10100 * a (n - 3) + 10000 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h5 := K (m + 5) (by omega); have h4 := K (m + 4) (by omega); have h2 := K (m + 2) (by omega)
  have h1 := K (m + 1) (by omega)
  have e : 180 * (a (m + 5) : ℤ) = 180 * (101 * a (m + 4) - 10100 * a (m + 2) + 10000 * a (m + 1)) := by
    linear_combination h5 - 101 * h4 + 10100 * h2 - 10000 * h1
  simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267680.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 0 ∧ a 2 = 10101 ∧ a 3 = 1100011 ∧ a 4 = 111010111 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X)) = F - (101 : ℤ) • (F * X ^ 1) +
      (10100 : ℤ) • (F * X ^ 3) - (10000 : ℤ) • (F * X ^ 4) by simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 - 101 * X + 10101 * X ^ 2 + 89910 * X ^ 3 - 101000 * X ^ 4 : ℤ⟦X⟧) =
      X ^ 0 - (101 : ℤ) • X ^ 1 + (10101 : ℤ) • X ^ 2 + (89910 : ℤ) • X ^ 3 - (101000 : ℤ) • X ^ 4 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
