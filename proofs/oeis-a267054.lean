import OMAStatements.S_oeis_a267054

/-! # OEIS A267054: rows of Rule 93 in base 10 -/

namespace OMA.S_oeis_a267054

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 93 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    ¬(r = true ∧ (c = false ∨ l = true)) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_iff (t : ℕ) : ∀ x : ℤ, state 93 t x = true ↔
    t % 2 = 0 ∧ -(t : ℤ) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0 ∨
    t % 2 = 1 ∧ ¬(-(t : ℤ) ≤ x ∧ x ≤ -1 ∧ x % 2 ≠ 0) := by
  induction t with
  | zero => intro x; simp [state]; omega
  | succ t ih =>
    intro x; rw [state, step, bit_iff]
    simp only [Bool.eq_false_iff, ne_eq, ih]; push_cast; omega

lemma a_step2 (m : ℕ) :
    a (m + 2) = 100 * a m + (if m % 2 = 1 then 10 ^ (2 * m + 3) + 11 else 10 ^ (2 * m + 4)) := by
  rcases m with _ | m
  · decide
  · nth_rw 1 [a]; unfold rowDigits
    rw [show 2 * (m + 1 + 2) + 1 = 2 * (m + 1) + 1 + 1 + 1 + 1 + 1 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hmid : (∑ k ∈ Finset.range (2 * (m + 1) + 1),
        (state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (k + 1 + 1 : ℕ))).toNat * 10 ^ (k + 1 + 1)) =
        100 * a (m + 1) := by
      unfold a rowDigits; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [show state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (k + 1 + 1 : ℕ)) = state 93 (m + 1) ((m + 1 : ℕ) - k) from
        Bool.eq_iff_iff.2 (by rw [state_iff (m + 1 + 2), state_iff (m + 1)]; push_cast; omega)]
      ring
    have e0 : state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (0 : ℕ)) = decide ((m + 1) % 2 = 1) :=
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 1 + 2), decide_eq_true_eq]; push_cast; omega)
    have e1 : state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (1 : ℕ)) = decide ((m + 1) % 2 = 1) :=
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 1 + 2), decide_eq_true_eq]; push_cast; omega)
    have e2 : state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (2 * (m + 1) + 1 + 1 + 1 : ℕ)) = decide ((m + 1) % 2 = 1) :=
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 1 + 2), decide_eq_true_eq]; push_cast; omega)
    have e3 : state 93 (m + 1 + 2) ((m + 1 + 2 : ℕ) - (2 * (m + 1) + 1 + 1 + 1 + 1 : ℕ)) = decide ((m + 1) % 2 = 0) :=
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 1 + 2), decide_eq_true_eq]; push_cast; omega)
    rw [hmid, e0, e1, e2, e3,
      show 2 * (m + 1) + 1 + 1 + 1 = 2 * (m + 1) + 3 by ring,
      show 2 * (m + 1) + 3 + 1 = 2 * (m + 1) + 4 by ring]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm | hm
    · simp [hm]
    · simp [hm]; ring

end OMA.S_oeis_a267054

open OMA.S_oeis_a267054 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267054.main := by
  have P : ∀ n, 5 < n → (a n : ℤ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have s0 := a_step2 m; have s2 := a_step2 (m + 2); have s4 := a_step2 (m + 4)
    rw [show (m + 2) % 2 = m % 2 by omega, show m + 2 + 2 = m + 4 by ring] at s2
    rw [show (m + 4) % 2 = m % 2 by omega, show m + 4 + 2 = m + 6 by ring] at s4
    have p2 : 10 ^ (2 * (m + 2) + 3) = 10000 * 10 ^ (2 * m + 3) := by ring_nf
    have p3 : 10 ^ (2 * (m + 2) + 4) = 10000 * 10 ^ (2 * m + 4) := by ring_nf
    have p4 : 10 ^ (2 * (m + 4) + 3) = 100000000 * 10 ^ (2 * m + 3) := by ring_nf
    have p5 : 10 ^ (2 * (m + 4) + 4) = 100000000 * 10 ^ (2 * m + 4) := by ring_nf
    rw [p2, p3] at s2; rw [p4, p5] at s4
    show (a (m + 6) : ℤ) = 10101 * a (m + 4) - 1010100 * a (m + 2) + 1000000 * a m
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at s0 s2 s4 <;> omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
      B - C 10101 * (B * X ^ 2) + C 1010100 * (B * X ^ 4) - C 1000000 * (B * X ^ 6) :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X) * (1 - 100 * X) * (1 + 100 * X)) =
      1 + 11 * X - X ^ 2 - 10000 * X ^ 3 - 100000 * X ^ 5 := by
    rw [e, show (1 + 11 * X - X ^ 2 - 10000 * X ^ 3 - 100000 * X ^ 5 : ℚ⟦X⟧) =
      1 + C 11 * X ^ 1 - C 1 * X ^ 2 - C 10000 * X ^ 3 - C 100000 * X ^ 5 by simp only [map_ofNat, map_one]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 5 n with h | h
    · have q : (a n : ℚ) = 10101 * a (n - 2) - 1010100 * a (n - 4) + 1000000 * a (n - 6) := by exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 11 := by decide
      have a2 : a 2 = 10100 := by have h := a_step2 0; simp [a0] at h; exact h
      have a3 : a 3 = 101111 := by have h := a_step2 1; simp [a1] at h; exact h
      have a4 : a 4 = 101010000 := by have h := a_step2 2; simp [a2] at h; exact h
      have a5 : a 5 = 1010111111 := by have h := a_step2 3; simp [a3] at h; exact h
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
