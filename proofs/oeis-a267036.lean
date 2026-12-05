import OMAStatements.S_oeis_a267036
import Mathlib

open OMA.S_oeis_a267036 PowerSeries Finset

lemma S (t : ℕ) (i : ℤ) : state t i = decide ((t % 2 = 0 ∧ i = -t) ∨ (t % 2 = 1 ∧ i ≠ -t)) := by
  induction t generalizing i with
  | zero => simp [state]
  | succ t ih =>
    have e : ∀ l c r, eca 85 l c r = !r := by decide
    rw [Bool.eq_iff_iff, state, e, ih]
    simp
    omega

lemma G (m : ℕ) : ∑ k ∈ range m, (2 : ℤ) ^ (m - 1 - k) = 2 ^ m - 1 := by
  rw [sum_range_reflect (fun k => (2 : ℤ) ^ k) m]
  have := geom_sum_mul (2 : ℤ) m
  norm_num at this
  exact this

lemma K (n : ℕ) : 2 * (a n : ℤ) = (-1) ^ n - 1 + 2 * 4 ^ n := by
  unfold a
  push_cast
  simp only [S, decide_eq_true_eq]
  rcases Nat.even_or_odd n with h | h
  · have h2 := Nat.even_iff.mp h
    rw [sum_eq_single 0 (fun k _ hk => if_neg (by omega)) (by simp), if_pos (by omega),
      h.neg_one_pow]
    norm_num [pow_mul]
  · have h2 := Nat.odd_iff.mp h
    rw [sum_range_succ', if_neg (by omega), h.neg_one_pow,
      sum_congr rfl fun k _ => show (if _ then (2 : ℤ) ^ (2 * n - (k + 1)) else 0) = (2 : ℤ) ^ (2 * n - 1 - k) by
        rw [if_pos (by omega)]; congr 1; omega, G, pow_mul]
    norm_num <;> ring

lemma R (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 4 * a (n - 1) + a (n - 2) - 4 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have := K (m + 3); have := K (m + 2); have := K (m + 1); have := K m
  simp only [pow_add, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega] at *
  push_cast at *
  linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a267036.main := by
  refine ⟨K, R, ?_⟩
  have v : a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 16 := by decide
  set F := mk fun n => (a n : ℤ)
  rw [show F * ((1 - X) * (1 + X) * (1 - 4 * X)) = F - (4 : ℤ) • (F * X ^ 1) - F * X ^ 2 +
      (4 : ℤ) • (F * X ^ 3) by simp only [zsmul_eq_mul]; push_cast; ring,
    show (1 - X + 3 * X ^ 2 : ℤ⟦X⟧) = X ^ 0 - X ^ 1 + (3 : ℤ) • X ^ 2 by
      simp only [zsmul_eq_mul]; push_cast; ring]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n <;> simp [v.1, v.2.1, v.2.2]
  · have := R n (by omega)
    split_ifs <;> first | omega | linarith
