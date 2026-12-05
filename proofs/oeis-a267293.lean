import OMAStatements.S_oeis_a267293

/-! # OEIS A267293: rows of Rule 121 in base 10 -/

namespace OMA.S_oeis_a267293

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 121 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    ¬((l = false ∧ (c = false ∧ r = true ∨ c = true ∧ r = false)) ∨
      (l = true ∧ c = true ∧ r = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma r1 (x : ℤ) : state 121 1 x = true ↔ x ≠ -1 ∧ x ≠ 0 := by
  simp only [state, step, bit_iff, Bool.eq_false_iff, ne_eq, decide_eq_true_eq]; omega
lemma r2 (x : ℤ) : state 121 2 x = true ↔ x = -2 ∨ x = -1 ∨ x = 1 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r1]; omega
lemma r3 (x : ℤ) : state 121 3 x = true ↔ x ≠ -3 ∧ x ≠ 1 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r2]; omega
lemma r4 (x : ℤ) : state 121 4 x = true ↔ -4 ≤ x ∧ x ≤ -2 ∨ 0 ≤ x ∧ x ≤ 2 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r3]; omega
lemma r5 (x : ℤ) : state 121 5 x = true ↔ x ≠ -5 ∧ x ≠ -3 ∧ x ≠ 1 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r4]; omega
lemma r6 (x : ℤ) : state 121 6 x = true ↔ x = -6 ∨ x = -5 ∨ x = -3 ∨ x = -2 ∨ 0 ≤ x ∧ x ≤ 2 := by
  rw [state, step, bit_iff]; simp only [Bool.eq_false_iff, ne_eq, r5]; omega

lemma state_iff (m : ℕ) : ∀ x : ℤ, state 121 (m + 7) x = true ↔
    m % 4 = 0 ∧ x + ((m : ℤ) + 7) ≠ 0 ∧ x + ((m : ℤ) + 7) ≠ 8 ∨
    m % 4 = 1 ∧ (0 ≤ x + ((m : ℤ) + 7) ∧ x + ((m : ℤ) + 7) ≤ 2 ∨ 8 ≤ x + ((m : ℤ) + 7) ∧ x + ((m : ℤ) + 7) ≤ 10) ∨
    m % 4 = 2 ∧ x + ((m : ℤ) + 7) ≠ 0 ∧ x + ((m : ℤ) + 7) ≠ 2 ∧ x + ((m : ℤ) + 7) ≠ 8 ∧ x + ((m : ℤ) + 7) ≠ 10 ∨
    m % 4 = 3 ∧ (x + ((m : ℤ) + 7) = 0 ∨ x + ((m : ℤ) + 7) = 1 ∨ x + ((m : ℤ) + 7) = 3 ∨ x + ((m : ℤ) + 7) = 4 ∨
      x + ((m : ℤ) + 7) = 8 ∨ x + ((m : ℤ) + 7) = 9 ∨ x + ((m : ℤ) + 7) = 11 ∨ x + ((m : ℤ) + 7) = 12) := by
  induction m with
  | zero =>
    intro x; show state 121 7 x = true ↔ _
    rw [state, step, bit_iff]; simp [Bool.eq_false_iff, r6]; omega
  | succ m ih =>
    intro x; show state 121 ((m + 7) + 1) x = true ↔ _
    rw [state, step, bit_iff]
    rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with hm | hm | hm | hm
    · have h1 : (m + 1) % 4 = 1 := by omega
      simp [Bool.eq_false_iff, ih, hm, h1]; omega
    · have h1 : (m + 1) % 4 = 2 := by omega
      simp [Bool.eq_false_iff, ih, hm, h1]; omega
    · have h1 : (m + 1) % 4 = 3 := by omega
      simp [Bool.eq_false_iff, ih, hm, h1]; omega
    · have h1 : (m + 1) % 4 = 0 := by omega
      simp [Bool.eq_false_iff, ih, hm, h1]; omega

lemma a_step4 (m : ℕ) : a (m + 11) = 100000000 * a (m + 7) + (if m % 2 = 0 then 11111111 else 0) := by
  nth_rw 1 [a]; unfold rowDigits
  rw [show 2 * (m + 11) + 1 = 8 + (2 * (m + 7) + 1) by omega, Finset.sum_range_add]
  have hbot : (∑ x ∈ Finset.range 8, (state 121 (m + 11) ((m + 11 : ℕ) - x)).toNat * 10 ^ x) =
      if m % 2 = 0 then 11111111 else 0 := by
    have hr : ∀ x < 8, state 121 (m + 11) ((m + 11 : ℕ) - (x : ℕ)) = decide (m % 2 = 0) := fun x hx =>
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 4), decide_eq_true_eq]; push_cast; omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
      hr 4 (by omega), hr 5 (by omega), hr 6 (by omega), hr 7 (by omega)]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]
  have htop : (∑ x ∈ Finset.range (2 * (m + 7) + 1),
      (state 121 (m + 11) ((m + 11 : ℕ) - ↑(8 + x))).toNat * 10 ^ (8 + x)) = 100000000 * a (m + 7) := by
    unfold a rowDigits; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show state 121 (m + 11) ((m + 11 : ℕ) - ↑(8 + k)) = state 121 (m + 7) ((m + 7 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 4), state_iff m]; push_cast; omega)]
    ring
  rw [hbot, htop]; omega

end OMA.S_oeis_a267293

open OMA.S_oeis_a267293 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267293.main := by
  have P : ∀ n, 12 < n → (a n : ℤ) = a (n - 2) + 100000000 * a (n - 4) - 100000000 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n - 13, by omega⟩
    have s0 := a_step4 m; have s2 := a_step4 (m + 2)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 11 = m + 13 by ring, show m + 2 + 7 = m + 9 by ring] at s2
    show (a (m + 13) : ℤ) = a (m + 11) + 100000000 * a (m + 9) - 100000000 * a (m + 7)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 <;> omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 + 10000 * X ^ 2)) =
      B - B * X ^ 2 - C 100000000 * (B * X ^ 4) + C 100000000 * (B * X ^ 6) :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 + 10000 * X ^ 2)) =
      1 + X + 11009 * X ^ 2 + 111010 * X ^ 3 + 11000090 * X ^ 4 + 910990100 * X ^ 5 + 90098900 * X ^ 6 +
        9099010000 * X ^ 7 - 1109990110000 * X ^ 8 + 979901000000 * X ^ 9 - 108789011000000 * X ^ 10 -
        989900000000 * X ^ 11 + 109898900000000 * X ^ 12 := by
    rw [e, show (1 + X + 11009 * X ^ 2 + 111010 * X ^ 3 + 11000090 * X ^ 4 + 910990100 * X ^ 5 + 90098900 * X ^ 6 +
        9099010000 * X ^ 7 - 1109990110000 * X ^ 8 + 979901000000 * X ^ 9 - 108789011000000 * X ^ 10 -
        989900000000 * X ^ 11 + 109898900000000 * X ^ 12 : ℚ⟦X⟧) =
      1 + C 1 * X ^ 1 + C 11009 * X ^ 2 + C 111010 * X ^ 3 + C 11000090 * X ^ 4 + C 910990100 * X ^ 5 +
        C 90098900 * X ^ 6 + C 9099010000 * X ^ 7 - C 1109990110000 * X ^ 8 + C 979901000000 * X ^ 9 -
        C 108789011000000 * X ^ 10 - C 989900000000 * X ^ 11 + C 109898900000000 * X ^ 12 by
      simp only [map_ofNat, map_one]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 12 n with h | h
    · have q : (a n : ℚ) = a (n - 2) + 100000000 * a (n - 4) - 100000000 * a (n - 6) := by exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have s3 : ∀ x, state 121 3 x = decide (x ≠ -3 ∧ x ≠ 1) := fun x => Bool.eq_iff_iff.2 (by rw [r3, decide_eq_true_eq])
      have s4 : ∀ x, state 121 4 x = decide (-4 ≤ x ∧ x ≤ -2 ∨ 0 ≤ x ∧ x ≤ 2) := fun x => Bool.eq_iff_iff.2 (by rw [r4, decide_eq_true_eq])
      have s5 : ∀ x, state 121 5 x = decide (x ≠ -5 ∧ x ≠ -3 ∧ x ≠ 1) := fun x => Bool.eq_iff_iff.2 (by rw [r5, decide_eq_true_eq])
      have s6 : ∀ x, state 121 6 x = decide (x = -6 ∨ x = -5 ∨ x = -3 ∨ x = -2 ∨ 0 ≤ x ∧ x ≤ 2) := fun x => Bool.eq_iff_iff.2 (by rw [r6, decide_eq_true_eq])
      have s7 : ∀ x, state 121 7 x = decide (x ≠ -7 ∧ x ≠ 1) := fun x =>
        Bool.eq_iff_iff.2 (by rw [state_iff 0, decide_eq_true_eq]; simp; omega)
      have s8 : ∀ x, state 121 8 x = decide (-8 ≤ x ∧ x ≤ -6 ∨ 0 ≤ x ∧ x ≤ 2) := fun x =>
        Bool.eq_iff_iff.2 (by rw [state_iff 1, decide_eq_true_eq]; simp; omega)
      have s9 : ∀ x, state 121 9 x = decide (x ≠ -9 ∧ x ≠ -7 ∧ x ≠ -1 ∧ x ≠ 1) := fun x =>
        Bool.eq_iff_iff.2 (by rw [state_iff 2, decide_eq_true_eq]; simp; omega)
      have s10 : ∀ x, state 121 10 x = decide (x = -10 ∨ x = -9 ∨ x = -7 ∨ x = -6 ∨ x = -2 ∨ x = -1 ∨ x = 1 ∨ x = 2) := fun x =>
        Bool.eq_iff_iff.2 (by rw [state_iff 3, decide_eq_true_eq]; simp; omega)
      have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 1 := by decide
      have a2 : a 2 = 11010 := by decide
      have a3 : a 3 = 111011 := by norm_num [a, rowDigits, Finset.sum_range_succ, s3]
      have a4 : a 4 = 111011100 := by norm_num [a, rowDigits, Finset.sum_range_succ, s4]
      have a5 : a 5 = 1011101111 := by norm_num [a, rowDigits, Finset.sum_range_succ, s5]
      have a6 : a 6 = 1101101110000 := by norm_num [a, rowDigits, Finset.sum_range_succ, s6]
      have a7 : a 7 = 11111110111111 := by norm_num [a, rowDigits, Finset.sum_range_succ, s7]
      have a8 : a 8 = 11100000111000000 := by norm_num [a, rowDigits, Finset.sum_range_succ, s8]
      have a9 : a 9 = 101111101011111111 := by norm_num [a, rowDigits, Finset.sum_range_succ, s9]
      have a10 : a 10 = 110110001101100000000 := by norm_num [a, rowDigits, Finset.sum_range_succ, s10]
      have a11 : a 11 = 1111111011111111111111 := by have h := a_step4 0; simp [a7] at h; exact h
      have a12 : a 12 = 1110000011100000000000000 := by have h := a_step4 1; simp [a8] at h; exact h
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
