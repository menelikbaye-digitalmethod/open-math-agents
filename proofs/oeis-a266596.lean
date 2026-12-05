import OMAStatements.S_oeis_a266596
import Mathlib

open OMA.S_oeis_a266596 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ t % 2 = 0 ∧ -1 ≤ i ∧ i ≤ 1) ∨ (3 ≤ t ∧ t % 2 = 1 ∧ (i ≤ -3 ∨ 3 ≤ i))) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 37 l c r = (!l && !r || l && !c && r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 1 < t) : (white t : ℤ) = if t % 2 = 0 then 2 * (t : ℤ) - 2 else 5 := by
  unfold white
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) \ Ico (t - 1) (t + 2) by
      ext k; simp; omega, card_sdiff_of_subset (by intro k; simp; omega)]
    simp [h2]
    omega
  · rw [show (range (2 * t + 1)).filter _ = Ico (t - 2) (t + 3) by ext k; simp; omega]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 0 < n) :
    2 * (a n : ℤ) = n ^ 2 + 4 * n + (-1) ^ n * (n - 3) - 3 := by
  induction n, hn using Nat.le_induction with
  | base => simp [a, sum_range_succ, show white 0 = 0 by decide, show white 1 = 2 by decide] <;> norm_num
  | succ n hn ih =>
    have e : a (n + 1) = a n + white (n + 1) := sum_range_succ _ _
    rw [e]
    push_cast
    rw [B _ (by omega), pow_succ (-1 : ℤ)]
    rcases Nat.even_or_odd n with h | h
    · rw [if_neg (by rw [Nat.even_iff] at h; omega), h.neg_one_pow]
      rw [h.neg_one_pow] at ih
      push_cast [Nat.succ_eq_add_one]
      linear_combination ih
    · rw [if_pos (by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]
      rw [h.neg_one_pow] at ih
      push_cast [Nat.succ_eq_add_one]
      linear_combination ih

lemma R (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := K (m + 6) (by omega); have := K (m + 5) (by omega); have := K (m + 4) (by omega)
  have := K (m + 3) (by omega); have := K (m + 2) (by omega); have := K (m + 1) (by omega)
  simp only [pow_add, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
    show m + 6 - 3 = m + 3 by omega, show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266596.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 4 ∧ a 3 = 9 ∧ a 4 = 15 ∧ a 5 = 20 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) ^ 3 * (1 + X) ^ 2) = F - F * X ^ 1 - (2 : ℤ) • (F * X ^ 2) +
      (2 : ℤ) • (F * X ^ 3) + F * X ^ 4 - F * X ^ 5 by simp only [zsmul_eq_mul]; push_cast; ring,
    show (X * (2 + 2 * X + X ^ 2 + 2 * X ^ 3 - 3 * X ^ 4) : ℤ⟦X⟧) =
      (2 : ℤ) • X ^ 1 + (2 : ℤ) • X ^ 2 + X ^ 3 + (2 : ℤ) • X ^ 4 - (3 : ℤ) • X ^ 5 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
