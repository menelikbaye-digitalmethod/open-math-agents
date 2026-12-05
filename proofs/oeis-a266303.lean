import OMAStatements.S_oeis_a266303
import Mathlib

open OMA.S_oeis_a266303 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = t) ∨ (t % 2 = 1 ∧ i ≠ t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 15 l c r = !l := by decide
    rw [Bool.eq_iff_iff, state, e, ih]
    simp
    omega

lemma B (t : ℕ) : (black t : ℤ) = if t % 2 = 0 then 1 else 2 * (t : ℤ) := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = {2 * t} by ext k; simp; omega]
    simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t) by ext k; simp; omega]
    simp [h2]

lemma K (n : ℕ) : 2 * (a n : ℤ) = 1 + (-1) ^ n - 2 * (-1 + (-1) ^ n) * n := by
  rw [a, B]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (Nat.even_iff.mp h)]; ring
  · rw [h.neg_one_pow, if_neg (by rw [Nat.odd_iff] at h; omega)]; ring

lemma R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h0 := K (m + 4)
  have h2 := K (m + 2)
  have h4 := K m
  simp only [pow_add, show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266303.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 1 ∧ a 3 = 6 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) ^ 2 * (1 + X) ^ 2) = F - (2 : ℤ) • (F * X ^ 2) + F * X ^ 4 by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 2 * X - X ^ 2 + 2 * X ^ 3 : ℤ⟦X⟧) = X ^ 0 + (2 : ℤ) • X ^ 1 - X ^ 2 + (2 : ℤ) • X ^ 3 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
