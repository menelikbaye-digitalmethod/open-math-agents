import OMAStatements.S_oeis_a266446

namespace OMA.S_oeis_a266446

lemma R (l c r : Bool) : rule l c r = true ↔ (c = true ↔ r = true) ∧ ¬(l = true ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma st {t : ℕ} {P Q : ℤ → Prop} (h : ∀ i, state t i = true ↔ P i)
    (hs : ∀ i, (P i ↔ P (i + 1)) ∧ ¬(P (i - 1) ∧ P i) ↔ Q i) (i : ℤ) :
    state (t + 1) i = true ↔ Q i := by
  rw [← hs, ← h, ← h, ← h]; exact R ..

lemma pat (s : ℕ) (hs : 2 ≤ s) :
    (∀ i, state (2 * s) i = true ↔ i - s = -4 ∨ i - s = -3 ∨ i - s = -2 ∨ i = s) ∧
    ∀ i, state (2 * s + 1) i = true ↔ ¬(i - s = -5 ∨ i - s = -3 ∨ i - s = -2 ∨ i - s = -1 ∨ i = s) := by
  induction s, hs using Nat.le_induction with
  | base =>
    have h1 : ∀ i, state 1 i = true ↔ i ≠ -1 ∧ i ≠ 0 := st (fun _ => decide_eq_true_iff) (by omega)
    have h2 : ∀ i, state 2 i = true ↔ i = -1 ∨ i = 1 := st h1 (by omega)
    have h3 : ∀ i, state 3 i = true ↔ i < -2 ∨ 1 < i := st h2 (by omega)
    exact (fun h => ⟨h, st h (by omega)⟩) (st h3 (by omega))
  | succ s _ ih => exact (fun h => ⟨h, st h (by omega)⟩) (st ih.2 (by push_cast; omega))

lemma M (n : ℕ) : mid n = if 12 ≤ n then n % 2 else if n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 9 then 1 else 0 := by
  rcases lt_or_ge n 4 with h | h
  · interval_cases n <;> decide
  obtain ⟨s, rfl | rfl⟩ := Nat.even_or_odd' n <;>
    simp only [mid, (pat s (by omega)).1, (pat s (by omega)).2, ite_not] <;> split_ifs <;> simp_all <;> omega

lemma V : ∀ n < 14, a n = 6661 * 2 ^ n / 6144 := by
  simp only [a, M]; decide

lemma a_succ (n : ℕ) : a (n + 1) = 2 * a n + mid (n + 1) := by
  rw [a, a, Finset.sum_range_succ, Finset.mul_sum]
  simp
  exact Finset.sum_congr rfl fun k hk => by rw [Nat.sub_add_comm (Finset.mem_range_succ_iff.1 hk), pow_succ]; ring

lemma K (n : ℕ) (h : 11 ≤ n) : 6144 * a n + 4096 = 6661 * 2 ^ n + 2048 * (n % 2) := by
  induction n, h using Nat.le_induction with
  | base => norm_num [V 11 (by norm_num)]
  | succ n h ih => rw [a_succ, pow_succ, M, if_pos (by omega : 12 ≤ n + 1)]; omega

end OMA.S_oeis_a266446

open OMA.S_oeis_a266446 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266446.main := by
  have C (n : ℕ) (hn : 10 < n) : (a n : ℚ) = (-(-1) ^ n + 6661 * 2 ^ (n - 10) - 3) / 6 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have := K _ hn
    rw [neg_one_pow_eq_pow_mod_two, show m + 11 - 10 = m + 1 by omega]
    rcases Nat.mod_two_eq_zero_or_one (m + 11) with h | h <;> rw [h] at this ⊢ <;> simp [pow_add] at this ⊢ <;> qify at this <;> linarith
  refine ⟨C, ?_, fun n => ?_⟩
  · rw [eq_mul_inv_iff_mul_eq (by simp)]
    ext n
    rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 2 * X)) = g - (g * X ^ 1 + g * X ^ 1) - g * X ^ 2 + (g * X ^ 3 + g * X ^ 3) by intro; ring]
    simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk]
    rcases lt_or_ge n 14 with h | h
    · interval_cases n <;> norm_num [V, coeff_X_pow]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
      simp [coeff_X_pow, C (m + 14) (by omega), C (m + 13) (by omega), C (m + 12) (by omega), C (m + 11) (by omega)]
      ring
  · rcases lt_or_ge n 11 with h | h
    · exact V n (by omega)
    · have := K n h; omega
