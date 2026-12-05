import OMAStatements.S_oeis_a266593
import Mathlib

open OMA.S_oeis_a266593 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ (t = 1 ∧ i ≠ -1 ∧ i ≠ 1) ∨
    (2 ≤ t ∧ t % 2 = 0 ∧ -1 ≤ i ∧ i ≤ 1) ∨ (3 ≤ t ∧ t % 2 = 1 ∧ (i ≤ -3 ∨ 3 ≤ i))) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 37 l c r = (!l && !r || l && !c && r) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 1 < t) : (black t : ℤ) = if t % 2 = 0 then 3 else 2 * (t : ℤ) - 4 := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = Ico (t - 1) (t + 2) by ext k; simp; omega]
    simp [h2]
    omega
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) \ Ico (t - 2) (t + 3) by
      ext k; simp; omega, card_sdiff_of_subset (by intro k; simp; omega)]
    simp [h2]
    omega

lemma K (n : ℕ) (hn : 1 < n) : 2 * (a n : ℤ) = -2 * (-1) ^ n * n + 2 * n + 7 * (-1) ^ n - 1 := by
  rw [a, B n hn]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; ring
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]; ring

lemma R (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have h0 := K (m + 6) (by omega)
  have h2 := K (m + 4) (by omega)
  have h4 := K (m + 2) (by omega)
  simp only [pow_add, show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266593.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 2 ∧ a 4 = 3 ∧ a 5 = 6 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) ^ 2 * (1 + X) ^ 2) = F - (2 : ℤ) • (F * X ^ 2) + F * X ^ 4 by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + X + X ^ 2 - 2 * X ^ 4 + 3 * X ^ 5 : ℤ⟦X⟧) =
      X ^ 0 + X ^ 1 + X ^ 2 - (2 : ℤ) • X ^ 4 + (3 : ℤ) • X ^ 5 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
