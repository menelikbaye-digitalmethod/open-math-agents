import OMAStatements.S_oeis_a267351
import Mathlib

open OMA.S_oeis_a267351 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (0 < t ∧ t % 2 = 0 ∧ (i = -1 ∨ i = 0 ∨ i = 1)) ∨
    (t % 2 = 1 ∧ i ≠ 0)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 123 l c r = (!c || l && !r || !l && r) := by decide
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

lemma K (n : ℕ) (hn : 0 < n) :
    4 * (a n : ℤ) = (1 + (-1) ^ n) * 7 * 2 ^ n + (1 - (-1) ^ n) * (4 * 4 ^ n - 2 - 2 * 2 ^ n) := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (2 : ℤ) ^ (2 * n - k) else 0) = (if k = n - 1 then (2 : ℤ) * 2 ^ n else 0) +
        (if k = n then 2 ^ n else 0) + (if k = n + 1 then 2 ^ (n - 1) else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n + 1 by omega]; ring) |
          (rw [show 2 * n - k = n by omega]; ring) | (rw [show 2 * n - k = n - 1 by omega]; ring) | ring,
      sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_ite_eq', if_pos (by rw [mem_range]; omega),
      if_pos (by rw [mem_range]; omega), if_pos (by rw [mem_range]; omega), h.neg_one_pow]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  · have h2 := Nat.odd_iff.mp h
    rw [sum_congr rfl fun k _ => show (if _ then (2 : ℤ) ^ (2 * n - k) else 0) = (2 : ℤ) ^ (2 * n - k) -
        (if k = n then 2 ^ n else 0) by
        split_ifs <;> first | omega | (rw [show 2 * n - k = n by omega]; ring) | ring,
      sum_sub_distrib, G, sum_ite_eq', if_pos (by rw [mem_range]; omega), h.neg_one_pow, pow_succ, pow_mul]
    ring

lemma R (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have h7 := K (m + 7) (by omega); have h5 := K (m + 5) (by omega); have h3 := K (m + 3) (by omega)
  have h1 := K (m + 1) (by omega)
  have e : 4 * (a (m + 7) : ℤ) = 4 * (21 * a (m + 5) - 84 * a (m + 3) + 64 * a (m + 1)) := by
    linear_combination h7 - 21 * h5 + 84 * h3 - 64 * h1
  simp only [show m + 7 - 2 = m + 5 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega]
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267351.main := by
  refine ⟨R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 14 ∧ a 3 = 119 ∧ a 4 = 56 ∧ a 5 = 2015 ∧ a 6 = 224 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      F - (21 : ℤ) • (F * X ^ 2) + (84 : ℤ) • (F * X ^ 4) - (64 : ℤ) • (F * X ^ 6) by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 5 * X - 7 * X ^ 2 + 14 * X ^ 3 - 154 * X ^ 4 - 64 * X ^ 5 + 160 * X ^ 6 : ℤ⟦X⟧) =
      X ^ 0 + (5 : ℤ) • X ^ 1 - (7 : ℤ) • X ^ 2 + (14 : ℤ) • X ^ 3 - (154 : ℤ) • X ^ 4 - (64 : ℤ) • X ^ 5 +
        (160 : ℤ) • X ^ 6 by simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 7 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
