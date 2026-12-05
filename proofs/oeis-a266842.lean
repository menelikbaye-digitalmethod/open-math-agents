import OMAStatements.S_oeis_a266842

/-! # OEIS A266842: rows of Rule 69 in base 2 -/

namespace OMA.S_oeis_a266842

open PowerSeries

lemma bit_iff (l c r : Bool) : Nat.testBit 69 (4 * l.toNat + 2 * c.toNat + r.toNat) = true ↔
    r = false ∧ (l = false ∨ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

lemma state_iff (t : ℕ) : ∀ x : ℤ, state 69 t x = true ↔
    t % 2 = 0 ∧ -(t : ℤ) ≤ x ∧ x ≤ 0 ∧ x % 2 = 0 ∨
    t % 2 = 1 ∧ ¬(-(t : ℤ) ≤ x ∧ x ≤ 1 ∧ x % 2 ≠ 0) := by
  induction t with
  | zero => intro x; simp [state]; omega
  | succ t ih =>
    intro x; rw [state, step, bit_iff]
    simp only [Bool.eq_false_iff, ne_eq, ih]; push_cast; omega

lemma a_step2 (m : ℕ) :
    a (m + 3) = 4 * a (m + 1) + (if m % 2 = 0 then 2 ^ (2 * m + 5) + 3 else 2 ^ (2 * m + 6)) := by
  nth_rw 1 [a]; unfold rowValue
  rw [show 2 * (m + 3) + 1 = 2 * (m + 1) + 1 + 1 + 1 + 1 + 1 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hmid : (∑ k ∈ Finset.range (2 * (m + 1) + 1),
      (state 69 (m + 3) ((m + 3 : ℕ) - (k + 1 + 1 : ℕ))).toNat * 2 ^ (k + 1 + 1)) =
      4 * a (m + 1) := by
    unfold a rowValue; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show state 69 (m + 3) ((m + 3 : ℕ) - (k + 1 + 1 : ℕ)) = state 69 (m + 1) ((m + 1 : ℕ) - k) from
      Bool.eq_iff_iff.2 (by rw [state_iff (m + 3), state_iff (m + 1)]; push_cast; omega)]
    ring
  have e0 : state 69 (m + 3) ((m + 3 : ℕ) - (0 : ℕ)) = decide (m % 2 = 0) :=
    Bool.eq_iff_iff.2 (by rw [state_iff (m + 3), decide_eq_true_eq]; push_cast; omega)
  have e1 : state 69 (m + 3) ((m + 3 : ℕ) - (1 : ℕ)) = decide (m % 2 = 0) :=
    Bool.eq_iff_iff.2 (by rw [state_iff (m + 3), decide_eq_true_eq]; push_cast; omega)
  have e2 : state 69 (m + 3) ((m + 3 : ℕ) - (2 * (m + 1) + 1 + 1 + 1 : ℕ)) = decide (m % 2 = 0) :=
    Bool.eq_iff_iff.2 (by rw [state_iff (m + 3), decide_eq_true_eq]; push_cast; omega)
  have e3 : state 69 (m + 3) ((m + 3 : ℕ) - (2 * (m + 1) + 1 + 1 + 1 + 1 : ℕ)) = decide (m % 2 = 1) :=
    Bool.eq_iff_iff.2 (by rw [state_iff (m + 3), decide_eq_true_eq]; push_cast; omega)
  rw [hmid, e0, e1, e2, e3,
    show 2 * (m + 1) + 1 + 1 + 1 = 2 * m + 5 by ring,
    show 2 * m + 5 + 1 = 2 * m + 6 by ring]
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · simp [hm]; ring
  · simp [hm]; ring

end OMA.S_oeis_a266842

open OMA.S_oeis_a266842 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266842.main := by
  have P : ∀ n, 5 < n → (a n : ℤ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    have p0 := a_step2 (m + 1); have p2 := a_step2 (m + 3)
    rw [show (m + 1) % 2 = 1 - m % 2 by omega,
      show m + 1 + 3 = m + 4 by ring, show m + 1 + 1 = m + 2 by ring] at p0
    rw [show (m + 3) % 2 = 1 - m % 2 by omega, show m + 3 + 3 = m + 6 by ring, show m + 3 + 1 = m + 4 by ring] at p2
    have t1 : 2 ^ (2 * (m + 3) + 5) = 16 * 2 ^ (2 * (m + 1) + 5) := by ring_nf
    have t2 : 2 ^ (2 * (m + 3) + 6) = 16 * 2 ^ (2 * (m + 1) + 6) := by ring_nf
    have u0 : a (m + 2) = 4 * a m + (if m % 2 = 1 then 2 ^ (2 * m + 3) + 3 else 2 ^ (2 * m + 4)) := by
      rcases m with _ | k
      · decide
      · have h := a_step2 k
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;>
          simp [hk, show (k + 1) % 2 = 1 - k % 2 by omega, show k + 1 + 2 = k + 3 by ring,
            show 2 * (k + 1) + 3 = 2 * k + 5 by ring, show 2 * (k + 1) + 4 = 2 * k + 6 by ring] at h ⊢ <;> exact h
    have v1 : 2 ^ (2 * (m + 1) + 5) = 16 * 2 ^ (2 * m + 3) := by ring_nf
    have v2 : 2 ^ (2 * (m + 1) + 6) = 16 * 2 ^ (2 * m + 4) := by ring_nf
    rw [t1, t2] at p2; rw [v1, v2] at p0 p2
    show (a (m + 6) : ℤ) = 21 * a (m + 4) - 84 * a (m + 2) + 64 * a m
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm] at u0 p0 p2 <;> omega
  refine ⟨P, ?_⟩
  have e : ∀ B : ℚ⟦X⟧, B * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      B - C 21 * (B * X ^ 2) + C 84 * (B * X ^ 4) - C 64 * (B * X ^ 6) :=
    fun B => by simp only [map_ofNat]; ring
  have key : A * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 4 * X) * (1 + 4 * X)) =
      1 + 2 * X - X ^ 2 + X ^ 3 - 48 * X ^ 5 := by
    rw [e, show (1 + 2 * X - X ^ 2 + X ^ 3 - 48 * X ^ 5 : ℚ⟦X⟧) =
      1 + C 2 * X ^ 1 - C 1 * X ^ 2 + C 1 * X ^ 3 - C 48 * X ^ 5 by simp only [map_ofNat, map_one]; ring, A]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_C, coeff_one, coeff_mk]
    rcases Nat.lt_or_ge 5 n with h | h
    · have q : (a n : ℚ) = 21 * a (n - 2) - 84 * a (n - 4) + 64 * a (n - 6) := by exact_mod_cast P n h
      simp (disch := omega) only [if_neg, if_pos]; linarith
    · have a0 : a 0 = 1 := by decide
      have a1 : a 1 = 2 := by decide
      have a2 : a 2 = 20 := by decide
      have a3 : a 3 = 43 := by have h := a_step2 0; simp [a1] at h; exact h
      have a4 : a 4 = 336 := by have h := a_step2 1; simp [a2] at h; exact h
      have a5 : a 5 = 687 := by have h := a_step2 2; simp [a3] at h; exact h
      interval_cases n <;> norm_num [a0, a1, a2, a3, a4, a5]
  rw [← key, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
