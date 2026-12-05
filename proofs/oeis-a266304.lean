import OMAStatements.S_oeis_a266304
import Mathlib

open OMA.S_oeis_a266304 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = t) ∨ (t % 2 = 1 ∧ i ≠ t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 15 l c r = !l := by decide
    rw [Bool.eq_iff_iff, state, e, ih]
    simp
    omega

lemma B (t : ℕ) : (white t : ℤ) = if t % 2 = 0 then 2 * (t : ℤ) else 1 := by
  unfold white
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t) by ext k; simp; omega]
    simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = {2 * t} by ext k; simp; omega]
    simp [h2]

lemma K (n : ℕ) : 2 * (a n : ℤ) = n * (n + (-1) ^ n + 2) := by
  induction n with
  | zero => simp [a, show white 0 = 0 by decide]
  | succ n ih =>
    rw [show a (n + 1) = a n + white (n + 1) from sum_range_succ _ _]
    push_cast
    rw [B, pow_succ]
    rcases Nat.even_or_odd n with h | h <;> rw [h.neg_one_pow] at ih ⊢ <;>
      first | have := Nat.even_iff.mp h | have := Nat.odd_iff.mp h
    all_goals split_ifs <;> first | omega | (push_cast; linear_combination ih)

lemma R (n : ℕ) (hn : 4 < n) :
    (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have := K (m + 5); have := K (m + 4); have := K (m + 3); have := K (m + 2); have := K (m + 1)
  have := K m
  simp only [pow_add, show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266304.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 6 ∧ a 4 = 14 ∧ a 5 = 15 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) ^ 3 * (1 + X) ^ 2) = F - F * X ^ 1 - (2 : ℤ) • (F * X ^ 2) +
      (2 : ℤ) • (F * X ^ 3) + F * X ^ 4 - F * X ^ 5 by simp only [zsmul_eq_mul]; push_cast; ring,
    show (X * (1 + 4 * X - X ^ 2) : ℤ⟦X⟧) = X ^ 1 + (4 : ℤ) • X ^ 2 - X ^ 3 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
