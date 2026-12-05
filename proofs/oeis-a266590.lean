import OMAStatements.S_oeis_a266590

/-!
# OEIS A266590: rows of Rule 37 in base 2

From stage 2 on, peeling the two leftmost and two rightmost cells of row `n + 2` leaves row `n`
shifted by two bit positions, giving a unified two-step recurrence for even and odd stages.
-/

namespace OMA.S_oeis_a266590

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 37 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    (l = true ↔ r = true) ∧ ¬(l = true ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_iff (t : ℕ) : ∀ x : ℤ, state 37 (t + 2) x = true ↔
    t % 2 = 0 ∧ -1 ≤ x ∧ x ≤ 1 ∨ t % 2 = 1 ∧ (x < -2 ∨ 2 < x) := by
  have r1 : ∀ x : ℤ, state 37 1 x = true ↔ x ≠ -1 ∧ x ≠ 1 := fun x => by
    simp only [state, step, bit_iff, decide_eq_true_eq]; omega
  induction t with
  | zero => intro x; show state 37 2 x = true ↔ _; rw [state, step, bit_iff, r1, r1, r1]; omega
  | succ t ih => intro x; rw [state, step, bit_iff]; simp only [ih]; omega

lemma far_eq (m : ℕ) (x : ℤ) (hx : x < -2 ∨ 2 < x) :
    state 37 (m + 2) x = decide (m % 2 = 1) :=
  Bool.eq_iff_iff.2 (by rw [state_iff m, decide_eq_true_eq]; omega)

lemma a_step2 (m : ℕ) :
    a (m + 4) = 4 * a (m + 2) + (decide (m % 2 = 1)).toNat * (3 * 2 ^ (2 * m + 7) + 3) := by
  unfold a rowValue
  rw [show 2 * (m + 4) + 1 = 2 * (m + 2) + 1 + 1 + 1 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ',
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega),
    far_eq (m + 2) _ (by omega), far_eq (m + 2) _ (by omega)]
  have hmid : (∑ k ∈ Finset.range (2 * (m + 2) + 1),
      (state 37 (m + 4) ((m + 4 : ℕ) - (k + 1 + 1 : ℕ))).toNat * 2 ^ (k + 1 + 1)) =
      4 * ∑ k ∈ Finset.range (2 * (m + 2) + 1),
        (state 37 (m + 2) ((m + 2 : ℕ) - k)).toNat * 2 ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show state 37 (m + 4) ((m + 4 : ℕ) - (k + 1 + 1 : ℕ)) = state 37 (m + 2) ((m + 2 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; omega)]
    ring
  rw [hmid, show (m + 2) % 2 = m % 2 by omega]; ring_nf

lemma a_even (k : ℕ) : a (2 * k + 2) = 7 * 2 ^ (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := a_step2 (2 * k)
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show (2 * k) % 2 = 0 by omega] at h
    simp [ih] at h; rw [h]; ring_nf

lemma a_odd (k : ℕ) : (a (2 * k + 3) : ℚ) = 2 * 4 ^ (2 * k + 3) - 31 * 2 ^ (2 * k + 1) - 1 := by
  induction k with
  | zero => norm_num [show a 3 = 65 by decide]
  | succ k ih =>
    have h := a_step2 (2 * k + 1)
    rw [show 2 * k + 1 + 4 = 2 * (k + 1) + 3 by ring, show (2 * k + 1) % 2 = 1 by omega] at h
    simp at h
    have hq : (a (2 * (k + 1) + 3) : ℚ) = 4 * a (2 * k + 3) + 3 * 2 ^ (2 * (2 * k + 1) + 7) + 3 := by
      exact_mod_cast h
    rw [hq, ih, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf

end OMA.S_oeis_a266590

open OMA.S_oeis_a266590 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266590.main := by
  have P : ∀ n, 7 < n → (a n : ℤ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2); have s4 := a_step2 (m + 4)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 4 = m + 6 by ring, show m + 2 + 2 = m + 4 by ring] at s2
    rw [show (m + 4) % 2 = m % 2 by omega, show m + 4 + 4 = m + 8 by ring, show m + 4 + 2 = m + 6 by ring] at s4
    have p2 : 2 ^ (2 * (m + 2) + 7) = 16 * 2 ^ (2 * m + 7) := by ring_nf
    have p4 : 2 ^ (2 * (m + 4) + 7) = 256 * 2 ^ (2 * m + 7) := by ring_nf
    rw [p2] at s2; rw [p4] at s4
    show (a (m + 8) : ℤ) = 21 * a (m + 6) - 84 * a (m + 4) + 64 * a (m + 2)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 s4 <;> omega
  refine ⟨P, ?_, fun n hn ho => ?_, fun n hn he => ?_⟩
  · have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
        B - C 21 * (B * X ^ 2) + C 84 * (B * X ^ 4) - C 64 * (B * X ^ 6) :=
      fun B => by simp only [map_ofNat]; ring
    have key : A * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
        1 + 2 * X - 7 * X ^ 2 + 23 * X ^ 3 - 154 * X ^ 4 + 602 * X ^ 5 + 160 * X ^ 6 - 672 * X ^ 7 := by
      rw [e, show (1 + 2 * X - 7 * X ^ 2 + 23 * X ^ 3 - 154 * X ^ 4 + 602 * X ^ 5 + 160 * X ^ 6 - 672 * X ^ 7 : ℚ⟦X⟧) =
        1 + C 2 * X ^ 1 - C 7 * X ^ 2 + C 23 * X ^ 3 - C 154 * X ^ 4 + C 602 * X ^ 5 + C 160 * X ^ 6 - C 672 * X ^ 7 by
        simp only [map_ofNat]; ring, A]
      ext n
      simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
      rcases Nat.lt_or_ge 7 n with h | h
      · have q : (a n : ℚ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := by exact_mod_cast P n h
        simp (disch := omega) only [if_neg, if_pos]; linarith
      · have a0 : a 0 = 1 := by decide
        have a1 : a 1 = 2 := by decide
        have a2 : a 2 = 14 := by decide
        have a3 : a 3 = 65 := by decide
        have a4 : a 4 = 56 := by have h := a_step2 0; simp [a2] at h; norm_num at h; exact h
        have a5 : a 5 = 1799 := by have h := a_step2 1; simp [a3] at h; norm_num at h; exact h
        have a6 : a 6 = 224 := by have h := a_step2 2; simp [a4] at h; norm_num at h; exact h
        have a7 : a 7 = 31775 := by have h := a_step2 3; simp [a5] at h; norm_num at h; exact h
        interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7]
    rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  · obtain ⟨k, rfl⟩ := ho
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, show 2 * j + 3 - 2 = 2 * j + 1 by omega] using a_odd j
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + (j + 1) = 2 * j + 2 by ring, a_even j, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    push_cast; rfl
