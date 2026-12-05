import OMAStatements.S_oeis_a266589

/-!
# OEIS A266589: rows of Rule 37 in base 10

From stage 2 on, peeling the two leftmost and two rightmost cells of row `n + 2` leaves row `n`
shifted by two digit positions, giving a unified two-step recurrence for even and odd stages.
-/

namespace OMA.S_oeis_a266589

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
    a (m + 4) = 100 * a (m + 2) + (decide (m % 2 = 1)).toNat * (11 * 10 ^ (2 * m + 7) + 11) := by
  unfold a rowDigits
  rw [show 2 * (m + 4) + 1 = 2 * (m + 2) + 1 + 1 + 1 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ']
  simp (disch := omega) only [far_eq (m + 2), show (m + 2) % 2 = m % 2 by omega]
  have period (k : ℕ) :
      state 37 (m + 4) ((m + 4 : ℕ) - (k + 1 + 1 : ℕ)) =
        state 37 (m + 2) ((m + 2 : ℕ) - k) :=
    Bool.eq_iff_iff.2 (by rw [state_iff (m + 2), state_iff m]; omega)
  simp_rw [period, show ∀ k : ℕ, (10 : ℕ) ^ (k + 1 + 1) = 10 ^ k * 100 by intro; ring,
    ← mul_assoc, ← Finset.sum_mul]
  ring_nf

lemma a_even (k : ℕ) : a (2 * k + 2) = 111 * 10 ^ (2 * k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := a_step2 (2 * k)
    rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, show (2 * k) % 2 = 0 by omega] at h
    simp [ih] at h; rw [h]; ring_nf

lemma a_odd (k : ℕ) : (a (2 * k + 3) : ℚ) = (10 * 100 ^ (2 * k + 3) - 99999 * 10 ^ (2 * k + 1) - 1) / 9 := by
  induction k with
  | zero => norm_num [show a 3 = 1000001 by decide]
  | succ k ih =>
    have h := a_step2 (2 * k + 1)
    rw [show 2 * k + 1 + 4 = 2 * (k + 1) + 3 by ring, show (2 * k + 1) % 2 = 1 by omega] at h
    simp at h
    have hq : (a (2 * (k + 1) + 3) : ℚ) = 100 * a (2 * k + 3) + 11 * 10 ^ (2 * (2 * k + 1) + 7) + 11 := by
      exact_mod_cast h
    rw [hq, ih, show (100 : ℚ) = 10 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; ring_nf

end OMA.S_oeis_a266589

open OMA.S_oeis_a266589 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266589.main := by
  have P : ∀ n, 7 < n → (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2); have s4 := a_step2 (m + 4)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 4 = m + 6 from rfl, show m + 2 + 2 = m + 4 from rfl] at s2
    rw [show (m + 4) % 2 = m % 2 by omega, show m + 4 + 4 = m + 8 from rfl, show m + 4 + 2 = m + 6 from rfl] at s4
    have p2 : 10 ^ (2 * (m + 2) + 7) = 10000 * 10 ^ (2 * m + 7) := by ring_nf
    have p4 : 10 ^ (2 * (m + 4) + 7) = 100000000 * 10 ^ (2 * m + 7) := by ring_nf
    rw [p2] at s2; rw [p4] at s4
    show (a (m + 8) : ℤ) = 10101 * a (m + 6) - 1010100 * a (m + 4) + 1000000 * a (m + 2)
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 s4 <;> omega
  refine ⟨P, ?_, fun n hn ho => ?_, fun n hn he => ?_⟩
  · have clearDenom {f g : ℚ⟦X⟧} (hg : constantCoeff g ≠ 0) (h : A * g = f) : A = f * g⁻¹ := by
      rw [← h, mul_assoc, PowerSeries.mul_inv_cancel _ hg, mul_one]
    refine clearDenom (by simp) ?_
    trans A - C 10101 * (A * X ^ 2) + C 1010100 * (A * X ^ 4) - C 1000000 * (A * X ^ 6)
    · simp only [map_ofNat]; ring
    simp only [← map_ofNat (C : ℚ →+* ℚ⟦X⟧)]
    ext n
    simp only [A, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_mk, coeff_X, coeff_C]
    rcases Nat.lt_or_ge 7 n with h | h
    · have q : (a n : ℚ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by
        exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 10 := by decide
      have a2 : a 2 = 1110 := by decide
      have a3 : a 3 = 1000001 := by decide
      have a4 := a_step2 0
      have a5 := a_step2 1
      have a6 := a_step2 2
      have a7 := a_step2 3
      norm_num [a2, a3] at a4 a5
      norm_num [a4, a5] at a6 a7
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5, a6, a7]
  · obtain ⟨k, rfl⟩ := ho
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simpa [show 2 * (j + 1) + 1 = 2 * j + 3 by ring, show 2 * j + 3 - 2 = 2 * j + 1 by omega] using a_odd j
  · obtain ⟨k, rfl⟩ := he
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [show j + 1 + (j + 1) = 2 * j + 2 by ring, a_even j, show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    push_cast; rfl
