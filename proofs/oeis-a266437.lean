import OMAStatements.S_oeis_a266437
import Mathlib

open OMA.S_oeis_a266437 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t = 0 ∧ i = 0) ∨ t % 2 = 1) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 23 l c r = (!c && !r || !l && !r || !l && !c) := by decide
    rw [Bool.eq_iff_iff, state, e, ih, ih, ih]
    simp
    omega

lemma B (t : ℕ) (h : 0 < t) : (black t : ℤ) = if t % 2 = 1 then 2 * (t : ℤ) + 1 else 0 := by
  unfold black
  simp only [S]
  rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
  · rw [show (range (2 * t + 1)).filter _ = ∅ by ext k; simp; omega]
    simp [h2]
  · rw [show (range (2 * t + 1)).filter _ = range (2 * t + 1) by ext k; simp; omega]
    simp [h2]

lemma K (n : ℕ) (hn : 0 < n) : 2 * (a n : ℤ) = (1 - (-1) ^ n) * (2 * n + 1) := by
  rw [a, B n hn]
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]; ring
  · rw [h.neg_one_pow, if_pos (Nat.odd_iff.mp h)]; ring

lemma R (n : ℕ) (hn : 4 < n) : (a n : ℤ) = 2 * a (n - 2) - a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h0 := K (m + 5) (by omega)
  have h2 := K (m + 3) (by omega)
  have h4 := K (m + 1) (by omega)
  simp only [pow_add, show m + 5 - 2 = m + 3 by omega, show m + 5 - 4 = m + 1 by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a266437.main := by
  refine ⟨?_, K, R⟩
  have v : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 0 ∧ a 3 = 7 ∧ a 4 = 0 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((-1 + X ^ 2) ^ 2) = F - (2 : ℤ) • (F * X ^ 2) + F * X ^ 4 by
      simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 + 3 * X - 2 * X ^ 2 + X ^ 3 + X ^ 4 : ℤ⟦X⟧) =
      X ^ 0 + (3 : ℤ) • X ^ 1 - (2 : ℤ) • X ^ 2 + X ^ 3 + X ^ 4 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
