import OMAStatements.S_oeis_a267042

/-!
# OEIS A267042: rows of Rule 91 in base 2

From stage 3 on, peeling the two leftmost and two rightmost cells of row `n + 2` leaves row `n`
shifted by two bit positions, giving a unified two-step recurrence for odd and even stages.
-/

namespace OMA.S_oeis_a267042

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 91 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    ¬(l = true ↔ r = true) ∨ ¬(l = true ∨ c = true ∨ r = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_iff (t : ℕ) : ∀ x : ℤ, state 91 (t + 3) x = true ↔
    t % 2 = 0 ∧ (x < -1 ∨ 1 < x) ∨ t % 2 = 1 ∧ -2 ≤ x ∧ x ≤ 2 := by
  have r2 : ∀ x : ℤ, state 91 2 x = true ↔ x = -1 ∨ x = 1 := fun x => by
    simp only [state, step, bit_iff, decide_eq_true_eq]; omega
  induction t with
  | zero => intro x; show state 91 3 x = true ↔ _; rw [state, step, bit_iff, r2, r2, r2]; omega
  | succ t ih => intro x; rw [state, step, bit_iff]; simp only [ih]; omega

lemma far_eq (m : ℕ) (x : ℤ) (hx : x < -2 ∨ 2 < x) :
    state 91 (m + 3) x = decide (m % 2 = 0) :=
  Bool.eq_iff_iff.2 (by rw [state_iff m, decide_eq_true_eq]; omega)

lemma a_step2 (m : ℕ) :
    a (m + 5) = 4 * a (m + 3) + (decide (m % 2 = 0)).toNat * (3 * 2 ^ (2 * m + 9) + 3) := by
  unfold a rowValue
  rw [show 2 * (m + 5) + 1 = 2 * (m + 3) + 1 + 1 + 1 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ',
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega),
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega)]
  have hmid : (∑ k ∈ Finset.range (2 * (m + 3) + 1),
      (state 91 (m + 5) ((m + 5 : ℕ) - (k + 1 + 1 : ℕ))).toNat * 2 ^ (k + 1 + 1)) =
      4 * ∑ k ∈ Finset.range (2 * (m + 3) + 1),
        (state 91 (m + 3) ((m + 3 : ℕ) - k)).toNat * 2 ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show state 91 (m + 5) ((m + 5 : ℕ) - (k + 1 + 1 : ℕ)) = state 91 (m + 3) ((m + 3 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; omega)]
    ring
  rw [hmid, show (m + 2) % 2 = m % 2 by omega]; ring_nf

end OMA.S_oeis_a267042

open OMA.S_oeis_a267042 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267042.main := by
  have P : ∀ n, 8 < n → (a n : ℤ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2); have s4 := a_step2 (m + 4)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 5 = m + 7 by ring, show m + 2 + 3 = m + 5 by ring] at s2
    rw [show (m + 4) % 2 = m % 2 by omega, show m + 4 + 5 = m + 9 by ring, show m + 4 + 3 = m + 7 by ring] at s4
    have p2 : 2 ^ (2 * (m + 2) + 9) = 16 * 2 ^ (2 * m + 9) := by ring_nf
    have p4 : 2 ^ (2 * (m + 4) + 9) = 256 * 2 ^ (2 * m + 9) := by ring_nf
    rw [p2] at s2; rw [p4] at s4
    show (a (m + 9) : ℤ) = 21 * a (m + 7) - 84 * a (m + 5) + 64 * a (m + 3)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 s4 <;> omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      B - C 21 * (B * X ^ 2) + C 84 * (B * X ^ 4) - C 64 * (B * X ^ 6) :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      1 + 5 * X - 11 * X ^ 2 - 6 * X ^ 3 - 2 * X ^ 4 + 276 * X ^ 5 - 1332 * X ^ 6 - 320 * X ^ 7 + 1344 * X ^ 8 := by
    rw [e, show (1 + 5 * X - 11 * X ^ 2 - 6 * X ^ 3 - 2 * X ^ 4 + 276 * X ^ 5 - 1332 * X ^ 6 - 320 * X ^ 7 + 1344 * X ^ 8 : ℚ⟦X⟧) =
      1 + C 5 * X ^ 1 - C 11 * X ^ 2 - C 6 * X ^ 3 - C 2 * X ^ 4 + C 276 * X ^ 5 - C 1332 * X ^ 6 - C 320 * X ^ 7 + C 1344 * X ^ 8 by
      simp only [map_ofNat]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 8 n with h | h
    · have q : (a n : ℚ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := by exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 5 := by decide
      have a2 : a 2 = 10 := by decide
      have a3 : a 3 = 99 := by decide
      have a4 : a 4 = 124 := by decide
      have a5 : a 5 = 1935 := by have h := a_step2 0; simp [a3] at h; norm_num at h; exact h
      have a6 : a 6 = 496 := by have h := a_step2 1; simp [a4] at h; norm_num at h; exact h
      have a7 : a 7 = 32319 := by have h := a_step2 2; simp [a5] at h; norm_num at h; exact h
      have a8 : a 8 = 1984 := by have h := a_step2 3; simp [a6] at h; norm_num at h; exact h
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7, a8]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
